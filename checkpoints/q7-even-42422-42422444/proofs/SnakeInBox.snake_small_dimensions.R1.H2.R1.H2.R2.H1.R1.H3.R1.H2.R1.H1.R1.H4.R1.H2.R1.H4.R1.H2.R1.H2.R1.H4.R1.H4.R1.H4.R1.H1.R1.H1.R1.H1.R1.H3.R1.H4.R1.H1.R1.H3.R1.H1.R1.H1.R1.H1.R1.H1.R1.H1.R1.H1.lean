import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36586 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819740902544556060) (lf 155653) (lf 155653)) (node (lf 58827831894059) (lf 963882476215304244) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311307415701) (lf 1117018066946818148) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 1103503967650562116) (lf 3178761) (lf 3178761))) (node (node (lf 1207006483456303108) (lf 94561892663336) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 3691405347) (lf 123158725574710) (lf 3691405347) (lf 3691405347)) (node (lf 14832853205) (lf 1103489670241091596) (lf 14832853205) (lf 14832853205)) (node (lf 3391797) (lf 8781415872393642328084) (lf 3391797) (lf 3391797))) (node (node (lf 12282159251) (lf 136354475212840) (lf 12282159251) (lf 12282159251)) (node (lf 12886466718) (lf 1117010363385823290) (lf 12886466718) (lf 12886466718)) (node (lf 1108016365720846502) (lf 1103473178505953306) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342703) (lf 1071950177185087530) (lf 3342703) (lf 3342703))) (node (node (lf 158333969637404) (lf 9150566939844758159404) (lf 158333969637404) (lf 158333969637404)) (node (lf 58829040083011) (lf 1080969471202246720) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056439) (lf 1130511269750145062) (lf 2056439) (lf 2056439)) (lf 9329000506))) (node (node (node (lf 1204363) (lf 7822284264148849655836) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 1035945568885194804) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151126) (lf 1130484879457419272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 1103512765085892696) (lf 3293455) (lf 3293455))) (node (node (lf 1187975) (lf 112155286732840) (lf 1187975) (lf 1187975)) (node (lf 105015777091735) (lf 1026943872557416502) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195727) (lf 1130494775867523092) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227975) (lf 7231916392896497319958) (lf 3227975) (lf 3227975))) (node (node (lf 14564139145) (lf 954857684640104492) (lf 14564139145) (lf 14564139145)) (node (lf 5033746499) (lf 1080989262411497530) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 134701180551200) (lf 61030076604459) (lf 61030076604459)) (lf 3187075)) (node (node (lf 11476983971) (lf 1116987274044571692) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 126457259999334) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 1130511270018580522) (lf 8121147495) (lf 8121147495)) (lf 774704900767809564))) (node (node (node (lf 4630683653) (lf 8043699236229295472668) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 125351439925300) (lf 7449485359) (lf 7449485359)) (node (lf 123709622509781) (lf 138001058430984) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277083) (lf 6124985642184786214924) (lf 3277083) (lf 3277083))) (node (node (lf 1812127763) (lf 13422247976) (lf 1812127763) (lf 1812127763)) (node (lf 4228341803) (lf 1026926274868150330) (lf 4228341803) (lf 4228341803)) (node (lf 15101296856) (lf 1103512760522489876) (lf 15101296856) (lf 15101296856)) (node (lf 3473749) (lf 765702099425329184) (lf 3473749) (lf 3473749))) (node (node (lf 120407060603027) (lf 954857684640153644) (lf 120407060603027) (lf 120407060603027)) (node (lf 112713432342723) (lf 1026930679088971840) (lf 112713432342723) (lf 112713432342723)) (node (lf 69826572574767) (lf 138003205521440) (lf 69826572574767) (lf 69826572574767)) (lf 94567328481320)) (node (node (lf 125905692565637) (lf 116553870164020) (lf 125905692565637) (lf 125905692565637)) (node (lf 2752588) (lf 1035944469642133588) (lf 2752588) (lf 2752588)) (node (lf 206716307161176) (lf 1130514568956166192) (lf 206716307161176) (lf 206716307161176)) (lf 7084324429206577840156))) (node (node (node (lf 1122313) (lf 9150566931048665137180) (lf 1122313) (lf 1122313)) (node (lf 11216124826914795126824) (lf 918834384642457654) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9150593986187843240136) (lf 1130484879725854732) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3326247) (lf 828755799320117260) (lf 3326247) (lf 3326247))) (node (node (lf 10182836931262867980292) (lf 123158993141800) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564735) (lf 981896874993221690) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 1130507970141470742) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391845) (lf 8191327236412815376420) (lf 3391845) (lf 3391845))) (node (node (lf 86322065875085) (lf 918844286689706028) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670170696942895236) (lf 8412679173491640680512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 202317723713584) (lf 1103492970386636836) (lf 202317723713584) (lf 202317723713584)) (lf 9329000500)) (node (node (lf 127005875298467) (lf 1026926274868150324) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134467) (lf 8855464093750886432854) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640382) (lf 138003608961118) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 981870486713958428)))) (node (node (node (node (lf 548883) (lf 954848888547131420) (lf 548883) (lf 548883)) (node (lf 10994736881380318609451) (lf 1117004865827602484) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 9003002017000365523092) (lf 126458870612070) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293449) (lf 138002265882694) (lf 3293449) (lf 3293449))) (node (node (lf 95118293082253) (lf 963864884028997672) (lf 95118293082253) (lf 95118293082253)) (node (lf 100067571941522) (lf 8486421108292781178934) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101305037) (lf 1103500665357533196) (lf 15101305037) (lf 15101305037)) (node (lf 3522871) (lf 882786895523250196) (lf 3522871) (lf 3522871))) (node (node (lf 14429905047) (lf 126450951569448) (lf 14429905047) (lf 14429905047)) (node (lf 4362592289) (lf 1035947767908483130) (lf 4362592289) (lf 4362592289)) (node (lf 16712081639) (lf 1130500273828397082) (lf 16712081639) (lf 16712081639)) (node (lf 3482023) (lf 1071953475719970864) (lf 3482023) (lf 3482023))) (node (node (lf 1335331) (lf 123156846067756) (lf 1335331) (lf 1335331)) (node (lf 1486246156249423938) (lf 112163608838220) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 2056419) (lf 1130514568285077542) (lf 2056419) (lf 2056419)) (lf 1117004867103031372))) (node (node (node (lf 1597587) (lf 8486367050803601473564) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 123159932780596) (lf 130303739125925) (lf 130303739125925)) (node (lf 122609976631447) (lf 1130488177992351752) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227925) (lf 5460866824533992112136) (lf 3227925) (lf 3227925))) (node (node (lf 1695883) (lf 15032811560) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 1026920779055136822) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245099727) (lf 1130500273425743892) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162443) (lf 101165136658454) (lf 3162443) (lf 3162443))) (node (node (lf 118759605059720) (lf 1026915279751774252) (lf 118759605059720) (lf 118759605059720)) (node (lf 15235326147) (lf 1117019159478976570) (lf 15235326147) (lf 15235326147)) (node (lf 1630361895557480490) (lf 138000118136864) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3383707)) (node (node (lf 15235113123) (lf 918834384642424884) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849485) (lf 1008926176989364300) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800663) (lf 1130522265135022122) (lf 8523800663) (lf 8523800663)) (lf 109961632088092))) (node (node (node (lf 11074084997) (lf 918820094346887196) (lf 11074084997) (lf 11074084997)) (node (lf 4228243495) (lf 126450951569460) (lf 4228243495) (lf 4228243495)) (node (lf 15101272279) (lf 1130511267736879112) (lf 15101272279) (lf 15101272279)) (node (lf 3244321) (lf 7010429357724455305228) (lf 3244321) (lf 3244321))) (node (node (lf 5570256915) (lf 126450682773544) (lf 5570256915) (lf 5570256915)) (node (lf 34638576115755) (lf 1116998268757737530) (lf 34638576115755) (lf 34638576115755)) (node (lf 6778806339) (lf 134700240994326) (lf 6778806339) (lf 6778806339)) (node (lf 3277145) (lf 1071953475719790624) (lf 3277145) (lf 3277145))) (node (node (lf 981870491076804746) (lf 94565114003500) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377182403) (lf 1008918479602548800) (lf 125908377182403) (lf 125908377182403)) (node (lf 13503521126143666995246) (lf 1130494776941264932) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 819749699241558060)) (node (node (lf 125355399856260) (lf 125351036928052) (lf 125355399856260) (lf 125355399856260)) (node (lf 22549495884) (lf 116556689129556) (lf 22549495884) (lf 22549495884)) (node (lf 16712130777) (lf 1130525564072607792) (lf 16712130777) (lf 16712130777)) (lf 8043555121041219354652))) (node (node (node (lf 145138219294724) (lf 123155772162076) (lf 145138219294724) (lf 145138219294724)) (node (lf 106114751766673) (lf 123157516599350) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558297154224275530) (lf 137998104789004) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195179) (lf 8781442889593360089100) (lf 3195179) (lf 3195179))) (node (node (lf 117108525670547) (lf 1026937269984591912) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356211759) (lf 112158642372666) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892455) (lf 137998776188950) (lf 1892455) (lf 1892455)) (node (lf 3359079) (lf 855785095410728998) (lf 3359079) (lf 3359079))) (node (node (lf 86321998758028) (lf 109962706534444) (lf 86321998758028) (lf 86321998758028)) (node (lf 179226167271490) (lf 981890278997311552) (lf 179226167271490) (lf 179226167271490)) (node (lf 16175177905) (lf 1130525563267301412) (lf 16175177905) (lf 16175177905)) (lf 1026920779659116598)) (node (node (lf 1035927981061849222) (lf 1116998268757737524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043744303020015894674) (lf 1026943874973335642) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195139) (lf 1130511271360757822) (lf 3195139) (lf 3195139)) (lf 85769020932124)))) (node (node (node (node (lf 1138821) (lf 1026906483658801180) (lf 1138821) (lf 1138821)) (node (lf 11476942986) (lf 1026937269984591924) (lf 11476942986) (lf 11476942986)) (node (lf 52232775720983) (lf 131956428750960) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 138003608223814) (lf 3244301) (lf 3244301))) (node (node (lf 112710479093893) (lf 1035922479140667432) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 8043744286519220420662) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 1103464382010146836) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 792716001010778134) (lf 3350935) (lf 3350935))) (node (node (lf 12416376981) (lf 136347495776296) (lf 12416376981) (lf 12416376981)) (node (lf 106115624272048) (lf 119855223881786) (lf 106115624272048) (lf 106115624272048)) (node (lf 16175112393) (lf 1130507970409906202) (lf 16175112393) (lf 16175112393)) (node (lf 3252619) (lf 972885284000301124) (lf 3252619) (lf 3252619))) (node (node (lf 6644080675) (lf 1026915281496997932) (lf 6644080675) (lf 6644080675)) (node (lf 8043708269824413548682) (lf 119860190068826) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 1130525563401519142) (lf 1859763) (lf 1859763)) (lf 1035947770123173978))) (node (node (node (lf 872488965) (lf 864776898818342940) (lf 872488965) (lf 872488965)) (node (lf 792728653582860428) (lf 1117012562409111604) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061571222) (lf 1130493675550572552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211543) (lf 828759097586614280) (lf 3211543) (lf 3211543))) (node (node (lf 927828394321723526) (lf 131948911951912) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 9076626847213796245654) (lf 100064014712886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708908190) (lf 1130507970007253012) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178833) (lf 8781532967083465801750) (lf 3178833) (lf 3178833))) (node (node (lf 50029725442067) (lf 1116987273641361452) (lf 50029725442067) (lf 50029725442067)) (node (lf 1613893) (lf 8456585274) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 134702925594656) (lf 15906676941) (lf 15906676941)) (lf 3539327)) (node (node (lf 29140078370853) (lf 1026920777309929524) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062970472097464516) (lf 1035940072937799756) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986667575) (lf 134702523875376) (lf 7986667575) (lf 7986667575)) (lf 123155771621404))) (node (node (node (lf 13221601413) (lf 954848890023739420) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622121) (lf 131948912394292) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709622493385) (lf 1130514566271811592) (lf 123709622493385) (lf 123709622493385)) (node (lf 3359011) (lf 7969660049559096819724) (lf 3359011) (lf 3359011))) (node (node (lf 10403111059) (lf 954868679756480552) (lf 10403111059) (lf 10403111059)) (node (lf 483373) (lf 117661166649402) (lf 483373) (lf 483373)) (node (lf 15504023779) (lf 1103473178237517846) (lf 15504023779) (lf 15504023779)) (node (lf 3473755) (lf 828753601907441700) (lf 3473755) (lf 3473755))) (node (node (lf 18143888236557) (lf 7527136367765052981292) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853765) (lf 7896161332227578953792) (lf 117111478853765) (lf 117111478853765)) (node (lf 131957436235982) (lf 1130500274499485732) (lf 131957436235982) (lf 131957436235982)) (lf 100064618266676)) (node (node (lf 30239321546787) (lf 136347495383092) (lf 30239321546787) (lf 30239321546787)) (node (lf 5704933443) (lf 8855419057754612645974) (lf 5704933443) (lf 5704933443)) (node (lf 2056429) (lf 138001461477438) (lf 2056429) (lf 2056429)) (lf 774704906270769180))) (node (node (node (lf 900799099506311300) (lf 8855464061865049227292) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105564995944592) (lf 1116992771199549494) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610379350171) (lf 1130494775330652172) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326251) (lf 7969876222341210996748) (lf 3326251) (lf 3326251))) (node (node (lf 117108525670533) (lf 981902372551442472) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216705583) (lf 1080980466318344250) (lf 69823216705583) (lf 69823216705583)) (node (lf 65427854647335) (lf 1103503964563554326) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359083) (lf 972878685722574886) (lf 3359083) (lf 3359083))) (node (node (lf 120956816359564) (lf 9150539918246993887276) (lf 120956816359564) (lf 120956816359564)) (node (lf 1468229559387742274) (lf 1035951072483262528) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 811091) (lf 1130496976098770982) (lf 811091) (lf 811091)) (lf 1116992772206690358)) (node (node (lf 26940786647049) (lf 117661166649396) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933972254741) (lf 1117015867520909402) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260675) (lf 1103500668712976446) (lf 3260675) (lf 3260675)) (lf 819740897981153308)))) (node (node (node (node (lf 1138823) (lf 1116978477548388380) (lf 1138823) (lf 1138823)) (node (lf 26941055131661) (lf 1117009263874179124) (lf 26941055131661) (lf 26941055131661)) (node (lf 65427317907527) (lf 1117019159881777254) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162383) (lf 1130525565817438282) (lf 3162383) (lf 3162383))) (node (node (lf 7527046280383705464964) (lf 94566456066088) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578646) (lf 8412697182392592056374) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 192422991355994) (lf 137998641659924) (lf 192422991355994) (lf 192422991355994)) (node (lf 3227973) (lf 7010501420816051503126) (lf 3227973) (lf 3227973))) (node (node (lf 14564139159) (lf 94561892728876) (lf 14564139159) (lf 14564139159)) (node (lf 12953518256) (lf 131956428636218) (lf 12953518256) (lf 12953518256)) (node (lf 131956832239816) (lf 1103500666297057306) (lf 131956832239816) (lf 131956832239816)) (node (lf 3449251) (lf 8781650096957661364312) (lf 3449251) (lf 3449251))) (node (node (lf 11208532131) (lf 1116987273641803820) (lf 11208532131) (lf 11208532131)) (node (lf 981897982089117834) (lf 131956429357168) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007269) (lf 1130500274902138922) (lf 2007269) (lf 2007269)) (lf 1117012563684425818))) (node (node (node (lf 1409392645) (lf 123158725361692) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693858444) (lf 15033253940) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1777753) (lf 1130496974085505032) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 5534689831825006821388) (lf 3326231) (lf 3326231))) (node (node (lf 96766755176584) (lf 963870381587218472) (lf 96766755176584) (lf 96766755176584)) (node (lf 16711622839) (lf 954868679756480570) (lf 16711622839) (lf 16711622839)) (node (lf 123709958095064) (lf 1103492969312894996) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293521) (lf 6272631660065350516762) (lf 3293521) (lf 3293521))) (node (node (lf 1270064574820999186) (lf 819749698637578284) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 55531042021381) (lf 918844288031883328) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129856929895) (lf 16844898336) (lf 62129856929895) (lf 62129856929895)) (lf 85771235573788)) (node (node (lf 88253503491431971867082756) (lf 100064014286900) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14966972619) (lf 1026943874570682452) (lf 14966972619) (lf 14966972619)) (node (lf 16577781975) (lf 1103489672657010736) (lf 16577781975) (lf 16577781975)) (lf 85770363011100))) (node (node (node (lf 7231862348606289805445) (lf 9150548916650155622428) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 62125695672361) (lf 131949851967540) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711885013) (lf 1130525561388253192) (lf 16711885013) (lf 16711885013)) (node (lf 3211559) (lf 8781325796003048243212) (lf 3211559) (lf 3211559))) (node (node (lf 7748434236364146507923) (lf 105561572507688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532509) (lf 13422641210) (lf 532509) (lf 532509)) (node (lf 1876069) (lf 1130500273559961622) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 7010528450110397169700) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 8412580083304722071596) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 954868681233039424) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957436235982) (lf 1130507971080994852) (lf 131957436235982) (lf 131957436235982)) (lf 13422878772)) (node (node (lf 10847144907794660253730) (lf 954868679756480564) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14698586323) (lf 1080987070233444438) (lf 14698586323) (lf 14698586323)) (node (lf 1941725) (lf 134703731900490) (lf 1941725) (lf 1941725)) (lf 109961632186396))) (node (node (node (lf 1663115) (lf 1080949679992946716) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 8412580088802280210486) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 1130500272888872972) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260721) (lf 6272631656766815633428) (lf 3260721) (lf 3260721))) (node (node (lf 152837887811602) (lf 123159932780584) (lf 152837887811602) (lf 152837887811602)) (node (lf 11732696719620923899950) (lf 123159664312378) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 15504007335) (lf 134700509429786) (lf 15504007335) (lf 15504007335)) (node (lf 3162479) (lf 828759099868315690) (lf 3162479) (lf 3162479))) (node (node (lf 12819095703) (lf 8412679162496524402732) (lf 12819095703) (lf 12819095703)) (node (lf 14564270217) (lf 1026926276613275712) (lf 14564270217) (lf 14564270217)) (node (lf 2056437) (lf 138001058676774) (lf 2056437) (lf 2056437)) (lf 15033524282)) (node (node (lf 1400875) (lf 13422641204) (lf 1400875) (lf 1400875)) (node (lf 1531272257522401300) (lf 1035947769519194202) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3449251) (lf 134703328313412) (lf 3449251) (lf 3449251)) (lf 8043600157037493141532))))) (node (node (node (node (node (lf 286725) (lf 864776894657544220) (lf 286725) (lf 286725)) (node (lf 58827831861283) (lf 123158993141812) (lf 58827831861283) (lf 58827831861283)) (node (lf 9003002018649834406084) (lf 125359358984292) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211529) (lf 1130525565414785092) (lf 3211529) (lf 3211529))) (node (node (lf 1207006484530044932) (lf 864785690750451752) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 3691405331) (lf 7896125297933001785398) (lf 3691405331) (lf 3691405331)) (node (lf 14832853197) (lf 134699570216972) (lf 14832853197) (lf 14832853197)) (node (lf 3473717) (lf 792714902975676436) (lf 3473717) (lf 3473717))) (node (node (lf 14429642899) (lf 125351439925288) (lf 14429642899) (lf 14429642899)) (node (lf 12819284126) (lf 117656200593466) (lf 12819284126) (lf 12819284126)) (node (lf 16175128805) (lf 1130494776270176282) (lf 16175128805) (lf 16175128805)) (node (lf 3408241) (lf 8781623050071129653290) (lf 3408241) (lf 3408241))) (node (node (lf 19327623196) (lf 981879285223211052) (lf 19327623196) (lf 19327623196)) (node (lf 58829979623499) (lf 105561572851776) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 134701315047462) (lf 2023651) (lf 2023651)) (lf 136348502523962))) (node (node (node (lf 1335435) (lf 8043645193033766928412) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 117654858416180) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511405016791359471638) (lf 1103464381204840456) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326223) (lf 1130534362850115672) (lf 3326223) (lf 3326223))) (node (node (lf 1302673) (lf 116553870114856) (lf 1302673) (lf 1302673)) (node (lf 101717107859607) (lf 123157516992566) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195679) (lf 1103475377126588436) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260743) (lf 792716002487304214) (lf 3260743) (lf 3260743))) (node (node (lf 101165137297544) (lf 963864884029063212) (lf 101165137297544) (lf 101165137297544)) (node (lf 6644359235) (lf 125352782102586) (lf 6644359235) (lf 6644359235)) (node (lf 58830516477995) (lf 137999715434528) (lf 58830516477995) (lf 58830516477995)) (lf 3219847)) (node (node (lf 12013854883) (lf 100059450884148) (lf 12013854883) (lf 12013854883)) (node (lf 5167947789) (lf 13422805098) (lf 5167947789) (lf 5167947789)) (node (lf 8121147479) (lf 138000118366250) (lf 8121147479) (lf 8121147479)) (lf 85765396955164))) (node (node (node (lf 4630814725) (lf 1008918477186629660) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 1080989262411497524) (lf 3154468903) (lf 3154468903)) (node (lf 14564384981) (lf 1103486371437723656) (lf 14564384981) (lf 14564384981)) (node (lf 3326235) (lf 6272559594774731063308) (lf 3326235) (lf 3326235))) (node (node (lf 3422740499) (lf 117653516009512) (lf 3422740499) (lf 3422740499)) (node (lf 4228341787) (lf 1035933474257109050) (lf 4228341787) (lf 4228341787)) (node (lf 1859683) (lf 1130534358286712852) (lf 1859683) (lf 1859683)) (node (lf 3490133) (lf 101166210138144) (lf 3490133) (lf 3490133))) (node (node (lf 711654513434574986) (lf 981879282807029804) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111478853827) (lf 1080973874617516096) (lf 117111478853827) (lf 117111478853827)) (node (lf 69826438324327) (lf 138003608223776) (lf 69826438324327) (lf 69826438324327)) (lf 9060122664)) (node (node (lf 94569074278532) (lf 117653516009524) (lf 94569074278532) (lf 94569074278532)) (node (lf 22549495884) (lf 8855473099850629562452) (lf 22549495884) (lf 22549495884)) (node (lf 25233924214) (lf 1103500667773452336) (lf 25233924214) (lf 25233924214)) (lf 900814493943431196))) (node (node (node (lf 145138219294724) (lf 981870489130188828) (lf 145138219294724) (lf 145138219294724)) (node (lf 11216124835161333678124) (lf 954863182198292534) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1794139) (lf 1103464381473275916) (lf 1794139) (lf 1794139)) (node (lf 3408169) (lf 7453250294686092181516) (lf 3408169) (lf 3408169))) (node (node (lf 10182981046450943836164) (lf 1117004865827602472) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356244535) (lf 123158993141818) (lf 35738356244535) (lf 35738356244535)) (node (lf 195719848296484) (lf 1103489670912180246) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424613) (lf 8781623046772594769956) (lf 3424613) (lf 3424613))) (node (node (lf 121506572230805) (lf 954873083708735532) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670172895966150788) (lf 963875880487796800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175194349) (lf 1130514568150859812) (lf 16175194349) (lf 16175194349)) (lf 136348502523956)) (node (node (lf 100066766635142) (lf 1035933474257109044) (lf 100066766635142) (lf 100066766635142)) (node (lf 14430134419) (lf 1035945569153761366) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563509310) (lf 134706147819630) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 123155771719708)))) (node (node (node (node (lf 548899) (lf 963856087936090140) (lf 548899) (lf 548899)) (node (lf 10994736881380318601250) (lf 112158642372660) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 9003002018649834291348) (lf 131956428636266) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326217) (lf 134704670638150) (lf 3326217) (lf 3326217))) (node (node (lf 112710479126669) (lf 981879282806915112) (lf 112710479126669) (lf 112710479126669)) (node (lf 3557187621) (lf 918834386655871030) (lf 3557187621) (lf 3557187621)) (node (lf 15101304989) (lf 1130525561656688652) (lf 15101304989) (lf 15101304989)) (node (lf 3244351) (lf 7969876226739257507860) (lf 3244351) (lf 3244351))) (node (node (lf 100615985488019) (lf 1080990361923141672) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356162593) (lf 119853881704506) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175128777) (lf 134702523695130) (lf 16175128777) (lf 16175128777)) (node (lf 3359091) (lf 8781623053369664536624) (lf 3359091) (lf 3359091))) (node (node (lf 2617548835) (lf 1026915280154820652) (lf 2617548835) (lf 2617548835)) (node (lf 1486246157188956235) (lf 123159531028564) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 2056403) (lf 1103500667102363686) (lf 2056403) (lf 2056403)) (lf 1117009265149542484))) (node (node (node (lf 1597603) (lf 864776897476165660) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 1026940568519524404) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653068439) (lf 134699301470216) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277077) (lf 972852292208558088) (lf 3277077) (lf 3277077))) (node (node (lf 1302663) (lf 125351036878888) (lf 1302663) (lf 1302663)) (node (lf 135801968320663) (lf 1035927976967716918) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708973774) (lf 134702523645972) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195211) (lf 972878684648833046) (lf 3195211) (lf 3195211))) (node (node (lf 118759605043336) (lf 1035922479140732972) (lf 118759605043336) (lf 118759605043336)) (node (lf 14161633475) (lf 126452293746746) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 138000520839200) (lf 16175177957) (lf 16175177957)) (lf 3408255)) (node (node (lf 8338730055520019054755) (lf 954863182198259764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886871693) (lf 981896876067078220) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523800631) (lf 1130525563669954602) (lf 8523800631) (lf 8523800631)) (lf 918820090991149084))) (node (node (node (lf 13221568645) (lf 7896161312436369653788) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 1080990361923141684) (lf 7449468967) (lf 7449468967)) (node (lf 136903762043081) (lf 134699301781512) (lf 136903762043081) (lf 136903762043081)) (node (lf 3277089) (lf 7231790286609372577804) (lf 3277089) (lf 3277089))) (node (node (lf 10134659219) (lf 7114014760) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 105561572507706) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 137998775877654) (lf 7181492323) (lf 7181492323)) (node (lf 3342681) (lf 118759604551712) (lf 3342681) (lf 3342681))) (node (node (lf 981871590588432522) (lf 1080958476085575724) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747322053) (lf 918839884214009920) (lf 117111747322053) (lf 117111747322053)) (node (lf 13503584177088541573166) (lf 1103475378200330276) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 94567328596012)) (node (node (lf 1026915284114751620) (lf 126450682773556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728595) (lf 1080980467258097748) (lf 1728595) (lf 1728595)) (node (lf 16711884985) (lf 1103512762401538096) (lf 16711884985) (lf 16711884985)) (lf 1008900885000323100))) (node (node (node (lf 17717067785) (lf 1117015863360159772) (lf 17717067785) (lf 17717067785)) (node (lf 132504104607917) (lf 1026920777309962294) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558297154224275482) (lf 1103472078054785036) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244331) (lf 882806691430170636) (lf 3244331) (lf 3244331))) (node (node (lf 10537312389) (lf 1035944469373550632) (lf 10537312389) (lf 10537312389)) (node (lf 69823350956087) (lf 123159530078266) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808365639) (lf 1130514567211335702) (lf 61029808365639) (lf 61029808365639)) (node (lf 3408231) (lf 882806693175001126) (lf 3408231) (lf 3408231))) (node (node (lf 120956816408724) (lf 918828890439909420) (lf 120956816408724) (lf 120956816408724)) (node (lf 179227241013314) (lf 8855419045659984740416) (lf 179227241013314) (lf 179227241013314)) (node (lf 132507124990128) (lf 1103512761596231716) (lf 132507124990128) (lf 132507124990128)) (lf 1035927978913873974)) (node (node (lf 26940786663461) (lf 105561572507700) (lf 26940786663461) (lf 26940786663461)) (node (lf 1744981) (lf 1035951074228093018) (lf 1744981) (lf 1744981)) (node (lf 3219847) (lf 134702925660222) (lf 3219847) (lf 3219847)) (lf 1080949679992504348)))) (node (node (node (node (lf 1204357) (lf 1035913683047759900) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1035944469373550644) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 136354475262072) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 134706147213382) (lf 3260685) (lf 3260685))) (node (node (lf 112711552966797) (lf 94565113888808) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307680279) (lf 1008923976489680950) (lf 34638307680279) (lf 34638307680279)) (node (lf 1826911) (lf 1130485979774369812) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 82468069965846) (lf 3547567) (lf 3547567))) (node (node (lf 14563860629) (lf 8456585256) (lf 14563860629) (lf 14563860629)) (node (lf 106115624272048) (lf 125359358771258) (lf 106115624272048) (lf 106115624272048)) (node (lf 16711983305) (lf 1130511268944838682) (lf 16711983305) (lf 16711983305)) (node (lf 3375481) (lf 118759604551750) (lf 3375481) (lf 3375481))) (node (node (lf 2886000675) (lf 8855473077860397006892) (lf 2886000675) (lf 2886000675)) (node (lf 927853687049044106) (lf 1117012567778066522) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 1103512761730449446) (lf 1728691) (lf 1728691)) (lf 1035947770391609434))) (node (node (node (lf 1409359877) (lf 918844285615964188) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907620) (lf 119855223881780) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1108004270019068054) (lf 1103473177297993736) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227927) (lf 972878683709308936) (lf 3227927) (lf 3227927))) (node (node (lf 9731940489) (lf 136347495333928) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 1116992771602710582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926440472734) (lf 1103489670777962516) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211601) (lf 972859988790263830) (lf 3211601) (lf 3211601))) (node (node (lf 50031738724379) (lf 94566456131628) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505150531) (lf 1117024657037197370) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906676909) (lf 138001460477984) (lf 15906676909) (lf 15906676909)) (lf 85771235524636)) (node (node (lf 55528357437477) (lf 1035927976698888244) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062970472097464460) (lf 1008923978502946900) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712130791) (lf 138001058758704) (lf 16712130791) (lf 16712130791)) (lf 1026906483658653724))) (node (node (node (lf 11074183301) (lf 8855392004271011168284) (lf 11074183301) (lf 11074183301)) (node (lf 62125695688745) (lf 136347495776308) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101272277) (lf 1103500665089097736) (lf 15101272277) (lf 15101272277)) (node (lf 3195173) (lf 8191020978444014092300) (lf 3195173) (lf 3195173))) (node (node (lf 12013723795) (lf 963875879145439272) (lf 12013723795) (lf 12013723795)) (node (lf 483357) (lf 119860189937722) (lf 483357) (lf 483357)) (node (lf 15369789635) (lf 1130494776001740822) (lf 15369789635) (lf 15369789635)) (node (lf 3162463) (lf 7010510435711887654948) (lf 3162463) (lf 3162463))) (node (node (lf 2214830107) (lf 7896071249239915102252) (lf 2214830107) (lf 2214830107)) (node (lf 125907571875973) (lf 1008922877649125440) (lf 125907571875973) (lf 125907571875973)) (node (lf 16108085478) (lf 134702523777060) (lf 16108085478) (lf 16108085478)) (lf 9060171828)) (node (node (lf 30239724216359) (lf 8456192052) (lf 30239724216359) (lf 30239724216359)) (node (lf 5704933395) (lf 981902374967394390) (lf 5704933395) (lf 5704933395)) (node (lf 2056413) (lf 134703329247300) (lf 2056413) (lf 2056413)) (lf 819740897712701468))) (node (node (node (lf 1155211) (lf 1026906485403975708) (lf 1155211) (lf 1155211)) (node (lf 131954281685164) (lf 100064014319670) (lf 131954281685164) (lf 131954281685164)) (node (lf 122610245066955) (lf 1103475376589717516) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178801) (lf 972854491232124940) (lf 3178801) (lf 3178801))) (node (node (lf 954848892909928580) (lf 123159664312360) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216672815) (lf 1117009263874179130) (lf 69823216672815) (lf 69823216672815)) (node (lf 13208400242012121219142) (lf 1130525562327777302) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391851) (lf 999900283486847014) (lf 3391851) (lf 3391851))) (node (node (lf 10671579287) (lf 954857687458938924) (lf 10671579287) (lf 10671579287)) (node (lf 14564270277) (lf 123158188081216) (lf 14564270277) (lf 14564270277)) (node (lf 811059) (lf 1103478676869480486) (lf 811059) (lf 811059)) (lf 105562176487482)) (node (node (lf 1333091880732508196) (lf 119860189937716) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1531272257522516036) (lf 123159933075546) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3318163) (lf 1130522266477199422) (lf 3318163) (lf 3318163)) (lf 900819991501651996)))) (node (node (node (node (lf 1204359) (lf 85770363158556) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 116556688949300) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 1103458883646619656) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 1103512764146368586) (lf 3211535) (lf 3211535))) (node (node (lf 7527046286980976582794) (lf 3892740136) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11437512780695877238806) (lf 8486484158687564480566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 192422991355990) (lf 1103472078591655956) (lf 192422991355990) (lf 192422991355990)) (node (lf 3342661) (lf 828753600967917590) (lf 3342661) (lf 3342661))) (node (node (lf 12416360585) (lf 864785690750517292) (lf 12416360585) (lf 12416360585)) (node (lf 1597507) (lf 136354475212858) (lf 1597507) (lf 1597507)) (node (lf 136354878750920) (lf 1130522264061280282) (lf 136354878750920) (lf 136354878750920)) (lf 3473785)) (node (node (lf 11476967587) (lf 94566456573996) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 136354475868280) (lf 1679437) (lf 1679437)) (node (lf 2007253) (lf 134702523826218) (lf 2007253) (lf 2007253)) (lf 119855828156506))) (node (node (node (lf 2483134469) (lf 1035937875927810076) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 131956428636212) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 1103478674856214536) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162395) (lf 5682263784414951669772) (lf 3162395) (lf 3162395))) (node (node (lf 1204243) (lf 981884780365135912) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 963875879145439290) (lf 16711688377) (lf 16711688377)) (node (lf 123709958095064) (lf 1130514567077117972) (lf 123709958095064) (lf 123709958095064)) (node (lf 3342673) (lf 7010501423015074758682) (lf 3342673) (lf 3342673))) (node (node (lf 1270064576834273307) (lf 864785690750566444) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 11953868503918561476612) (lf 954873085050912832) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 69826572574827) (lf 134703730999328) (lf 69826572574827) (lf 69826572574827)) (lf 1116978478555529244)) (node (node (lf 88255274378863047984037892) (lf 105557411708980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714443) (lf 1080987070099226708) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 134701986136112) (lf 16577781943) (lf 16577781943)) (lf 774704901304713244))) (node (node (node (lf 1122439) (lf 1008926173768138780) (lf 1122439) (lf 1122439)) (node (lf 62126769446957) (lf 136347898544180) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101272265) (lf 1103512759717183496) (lf 15101272265) (lf 15101272265)) (node (lf 3227943) (lf 6272586616372495335436) (lf 3227943) (lf 3227943))) (node (node (lf 1220629) (lf 119860189937704) (lf 1220629) (lf 1220629)) (node (lf 434221) (lf 131954818023482) (lf 434221) (lf 434221)) (node (lf 55531981545509) (lf 134702523662358) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342687) (lf 828759099465662500) (lf 3342687) (lf 3342687))) (node (node (lf 2214830101) (lf 864785693569187884) (lf 2214830101) (lf 2214830101)) (node (lf 8412670172896167502018) (lf 8855392024062220468288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040902862) (lf 1103489671851704356) (lf 16040902862) (lf 16040902862)) (lf 15033491508)) (node (node (lf 10847144912192706764834) (lf 963875879145439284) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 14295916739) (lf 1117015867252473942) (lf 14295916739) (lf 14295916739)) (node (lf 137455329968348) (lf 138002266783818) (lf 137455329968348) (lf 137455329968348)) (lf 918820090991247388))) (node (node (node (lf 1155085) (lf 85770363551772) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 8486367065097252634678) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029675162) (lf 134702523580428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309873) (lf 7010501419716539875348) (lf 3309873) (lf 3309873))) (node (node (lf 152837888065559) (lf 119855223881768) (lf 152837888065559) (lf 152837888065559)) (node (lf 11732696719070832541742) (lf 1026938369496236090) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 16577847527) (lf 137999044313114) (lf 16577847527) (lf 16577847527)) (node (lf 3244399) (lf 7010555475006696325162) (lf 3244399) (lf 3244399))) (node (node (lf 14966579351) (lf 963864886713696300) (lf 14966579351) (lf 14966579351)) (node (lf 118760746287240) (lf 1035933474525855808) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007267) (lf 1103486373450989606) (lf 2007267) (lf 2007267)) (lf 126452897726522)) (node (node (lf 32438747504683) (lf 131954818023476) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311307530437) (lf 1080983764853407834) (lf 119311307530437) (lf 119311307530437)) (node (lf 3482023) (lf 138001863196740) (lf 3482023) (lf 3482023)) (lf 1008906382558543900))))) (node (node (node (node (node (lf 548869) (lf 109961632235548) (lf 548869) (lf 548869)) (node (lf 10994520702001000833058) (lf 1035940071326974004) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 9003002018649834406036) (lf 1080990369439416422) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227913) (lf 1103512763743715396) (lf 3227913) (lf 3227913))) (node (node (lf 1207006484530167821) (lf 918828887084204072) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12282388643) (lf 8043699250522946633782) (lf 12282388643) (lf 12282388643)) (node (lf 14832853149) (lf 137998105100300) (lf 14832853149) (lf 14832853149)) (node (lf 3359031) (lf 8781442893991406600212) (lf 3359031) (lf 3359031))) (node (node (lf 12282224791) (lf 1117018059967332392) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 123159932780602) (lf 1581121) (lf 1581121)) (node (lf 16711999717) (lf 1103475377529241626) (lf 16711999717) (lf 16711999717)) (node (lf 3441009) (lf 972878686393663536) (lf 3441009) (lf 3441009))) (node (node (lf 158333969637404) (lf 1026943871886327852) (lf 158333969637404) (lf 158333969637404)) (node (lf 58829979607107) (lf 1080969472141819968) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023635) (lf 137999849930790) (lf 2023635) (lf 2023635)) (lf 136348770959418))) (node (node (node (lf 1597579) (lf 1008911880116764700) (lf 1597579) (lf 1597579)) (node (lf 130304007577771) (lf 1080981565829988404) (lf 130304007577771) (lf 130304007577771)) (node (lf 135804653084887) (lf 1130485978969063432) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178773) (lf 1103512765488545886) (lf 3178773) (lf 3178773))) (node (node (lf 1695889) (lf 117653515960360) (lf 1695889) (lf 1695889)) (node (lf 105015642841239) (lf 1117015865104990262) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025162959) (lf 1130496974890811412) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293511) (lf 7969786155846221561878) (lf 3293511) (lf 3293511))) (node (node (lf 118757323341960) (lf 981879282806980652) (lf 118757323341960) (lf 118757323341960)) (node (lf 13624713411) (lf 126450951569466) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098570) (lf 137999849668640) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3416479)) (node (node (lf 15235080355) (lf 864791188308672564) (lf 15235080355) (lf 15235080355)) (node (lf 121509793849541) (lf 1008922878454431820) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147447) (lf 1130514568553513002) (lf 8121147447) (lf 8121147447)) (lf 85765799608348))) (node (node (node (lf 9463472261) (lf 8486421093999130017820) (lf 9463472261) (lf 9463472261)) (node (lf 4228243499) (lf 1117018059967332404) (lf 4228243499) (lf 4228243499)) (node (lf 123709622509769) (lf 1130507969201946632) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178785) (lf 6493920523659648335884) (lf 3178785) (lf 3178785))) (node (node (lf 5570224147) (lf 119852807700520) (lf 5570224147) (lf 5570224147)) (node (lf 3959840811) (lf 105560230330426) (lf 3959840811) (lf 3959840811)) (node (lf 6913040483) (lf 1103466581167652886) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 792726996127137824) (lf 3359063) (lf 3359063))) (node (node (lf 8043492070650799079562) (lf 123156845510700) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907571876035) (lf 109964048711744) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076833839) (lf 138004682096672) (lf 61030076833839) (lf 61030076833839)) (lf 9060171816)) (node (node (lf 125355869642914) (lf 119852807700532) (lf 125355869642914) (lf 125355869642914)) (node (lf 22549495884) (lf 1035944470984310868) (lf 22549495884) (lf 22549495884)) (node (lf 206716307161176) (lf 1130522265537675312) (lf 206716307161176) (lf 206716307161176)) (lf 7527046286976412385308))) (node (node (node (lf 17716813828) (lf 1026943870812586012) (lf 17716813828) (lf 17716813828)) (node (lf 11216124835161333678120) (lf 963870381587251254) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 52232909905995) (lf 1130485979237498892) (lf 52232909905995) (lf 52232909905995)) (node (lf 3457321) (lf 8781415867995595816972) (lf 3457321) (lf 3457321))) (node (node (lf 10537312403) (lf 963886874261880872) (lf 10537312403) (lf 10537312403)) (node (lf 35738356244527) (lf 1035940071326974010) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369543845) (lf 1130511268676403222) (lf 15369543845) (lf 15369543845)) (node (lf 3457381) (lf 828755801064947750) (lf 3457381) (lf 3457381))) (node (node (lf 121506572230797) (lf 123158725492780) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412670172896167501956) (lf 1008926176184057920) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 132507192107185) (lf 1103500666968145956) (lf 132507192107185) (lf 132507192107185)) (lf 136348770959412)) (node (node (lf 126455045701766) (lf 105560230330420) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698569923) (lf 1035945570495938646) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 138004682702958) (lf 3162371) (lf 3162371)) (lf 1026906483658752028)))) (node (node (node (node (lf 1161964990027153412) (lf 981870486714007580) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11544125578) (lf 963886874261880884) (lf 11544125578) (lf 11544125578)) (node (lf 1761367) (lf 15033417834) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 138003205521478) (lf 3178765) (lf 3178765))) (node (node (lf 112711552868493) (lf 123156845396008) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557072917) (lf 9150503894947532996662) (lf 3557072917) (lf 3557072917)) (node (lf 14832804045) (lf 1103512759985618956) (lf 14832804045) (lf 14832804045)) (node (lf 3277119) (lf 972858889278636052) (lf 3277119) (lf 3277119))) (node (node (lf 7896026205551422750854) (lf 126452293746728) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362477601) (lf 1080983764853276730) (lf 4362477601) (lf 4362477601)) (node (lf 16711999689) (lf 138001058578458) (lf 16711999689) (lf 16711999689)) (node (lf 3391859) (lf 972881985465417790) (lf 3391859) (lf 3391859))) (node (node (lf 2885984291) (lf 8855464070661142249516) (lf 2885984291) (lf 2885984291)) (node (lf 1486246157188948034) (lf 123159665246294) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 2056371) (lf 1130522264866586662) (lf 2056371) (lf 2056371)) (lf 981902375571374166))) (node (node (node (lf 7158066364012550996100) (lf 8855301932278463594524) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 119853881704500) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568621101266) (lf 137997836353544) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3326229) (lf 828752500516749320) (lf 3326229) (lf 3326229))) (node (node (lf 1695879) (lf 126450682724392) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925158) (lf 8855473083357955145782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8265145767599913156766) (lf 138001058529300) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260747) (lf 7969849206241004863510) (lf 3260747) (lf 3260747))) (node (node (lf 1269787) (lf 94565113954348) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 131948912394298) (lf 15235375299) (lf 15235375299)) (node (lf 16175177933) (lf 16443179040) (lf 16175177933) (lf 16175177933)) (lf 3441023)) (node (node (lf 1351717) (lf 981884780365135924) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 981896877409255500) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798679) (lf 1103512761998884906) (lf 7986798679) (lf 7986798679)) (lf 954848888546983964))) (node (node (node (lf 10000375941) (lf 1008922875233206300) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 1117019159478976564) (lf 7449600047) (lf 7449600047)) (node (lf 14564384969) (lf 137997836664840) (lf 14564384969) (lf 14564384969)) (node (lf 3293473) (lf 666609715362562060) (lf 3293473) (lf 3293473))) (node (node (lf 10403094675) (lf 131948912001064) (lf 10403094675) (lf 10403094675)) (node (lf 532539) (lf 112163608428602) (lf 532539) (lf 532539)) (node (lf 6913024035) (lf 1103472078725873686) (lf 6913024035) (lf 6913024035)) (node (lf 3359067) (lf 118753161953312) (lf 3359067) (lf 3359067))) (node (node (lf 1286173) (lf 1116987273641410604) (lf 1286173) (lf 1286173)) (node (lf 125907840344261) (lf 8855355995265201438784) (lf 125907840344261) (lf 125907840344261)) (node (lf 13503584177088541540398) (lf 1130496975964553252) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 981879286095626284)) (node (node (lf 125355869642884) (lf 7114014772) (lf 125355869642884) (lf 125355869642884)) (node (lf 5839167571) (lf 1008926177660452950) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521802424) (lf 1130534360165761072) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 8412490002516081475612))) (node (node (node (lf 13490004101) (lf 123155772325916) (lf 13490004101) (lf 13490004101)) (node (lf 132503030833297) (lf 1035927976698921014) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558295504352788506) (lf 1130493675819008012) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260715) (lf 101164465569804) (lf 3260715) (lf 3260715))) (node (node (lf 14295474325) (lf 1117009263874179112) (lf 14295474325) (lf 14295474325)) (node (lf 34638576148527) (lf 1035944469373550650) (lf 34638576148527) (lf 34638576148527)) (node (lf 56631493189671) (lf 1103500666028621846) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424615) (lf 101166210400294) (lf 3424615) (lf 3424615))) (node (node (lf 120956816408716) (lf 8412670155297269645356) (lf 120956816408716) (lf 120956816408716)) (node (lf 1468229559387742274) (lf 981890280339488832) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 974947) (lf 1130534359360454692) (lf 974947) (lf 974947)) (lf 100064618692662)) (node (node (lf 22542605918217) (lf 112163608428596) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972369429) (lf 123159932911706) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227907) (lf 138001460543550) (lf 3227907) (lf 3227907)) (lf 1116978477548339228)))) (node (node (node (node (lf 1335429) (lf 85769020981276) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 116555346772020) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641470535) (lf 9150666049822886068324) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293453) (lf 138004682096710) (lf 3293453) (lf 3293453))) (node (node (lf 6346382602072256233604) (lf 1080958476085461032) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 963870384271835190) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 1130488178797658132) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178821) (lf 972859988789952534) (lf 3178821) (lf 3178821))) (node (node (lf 12416376969) (lf 131949851967528) (lf 12416376969) (lf 12416376969)) (node (lf 12953567416) (lf 126458870415418) (lf 12953567416) (lf 12953567416)) (node (lf 16712081609) (lf 137999044624410) (lf 16712081609) (lf 16712081609)) (node (lf 3408249) (lf 130854232637510) (lf 3408249) (lf 3408249))) (node (node (lf 3422904355) (lf 9150620983040286703660) (lf 3422904355) (lf 3422904355)) (node (lf 981897982156300426) (lf 119860190232666) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9224480056518695862450) (lf 1130534359494672422) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 119856096428122))) (node (node (node (lf 2483101701) (lf 954873082634993692) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907596) (lf 125359358771252) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1108007568621101206) (lf 1130494775062216712) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3277079) (lf 8191327221019652587528) (lf 3277079) (lf 3277079))) (node (node (lf 11879456909) (lf 8456142888) (lf 11879456909) (lf 11879456909)) (node (lf 12953526455) (lf 109964048203834) (lf 12953526455) (lf 12953526455)) (node (lf 1004422578034032798) (lf 134700107087892) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244369) (lf 1071939182068809750) (lf 3244369) (lf 3244369))) (node (node (lf 50031738707987) (lf 819749694074175532) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042021443) (lf 131949851967546) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906480301) (lf 134703328296992) (lf 15906480301) (lf 15906480301)) (lf 819740903148535836)) (node (node (lf 55528894308389) (lf 100062672109620) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707854107422429315212) (lf 9150548947436481200212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130775) (lf 1103486374122078256) (lf 16712130775) (lf 16712130775)) (lf 85769020833820))) (node (node (node (lf 13221666949) (lf 1008923974744850460) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446959) (lf 8456585268) (lf 62126769446959) (lf 62126769446959)) (node (lf 136903762026697) (lf 1130522262853320712) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309861) (lf 8781316788803793485836) (lf 3309861) (lf 3309861))) (node (node (lf 12013756563) (lf 105560230330408) (lf 12013756563) (lf 12013756563)) (node (lf 532533) (lf 15034023994) (lf 532533) (lf 532533)) (node (lf 15369789603) (lf 1103475377260806166) (lf 15369789603) (lf 15369789603)) (node (lf 3244383) (lf 6494019616045590200356) (lf 3244383) (lf 3244383))) (node (node (lf 15944730714125) (lf 8043645201829859950636) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377247941) (lf 8412670166292385923136) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957436235982) (lf 138001058660388) (lf 131957436235982) (lf 131957436235982)) (lf 9328607284)) (node (node (lf 56628540153895) (lf 109964048203828) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107619411) (lf 1026943874704900182) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 16443179078) (lf 2007277) (lf 2007277)) (lf 85765799706652))) (node (node (node (lf 1269899) (lf 1035913683316555804) (lf 1269899) (lf 1269899)) (node (lf 131953275011216) (lf 7527136373262611120182) (lf 131953275011216) (lf 131953275011216)) (node (lf 122610245066907) (lf 1130496974353940492) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211569) (lf 1071933684510670860) (lf 3211569) (lf 3211569))) (node (node (lf 1237015) (lf 1026938369496236072) (lf 1237015) (lf 1237015)) (node (lf 11732417495893935570990) (lf 116556688949306) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 13208400242012121219110) (lf 1103512760656707606) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3441003) (lf 1071957877524906022) (lf 3441003) (lf 3441003))) (node (node (lf 12819095707) (lf 8043744281021662281772) (lf 12819095707) (lf 12819095707)) (node (lf 119310502109321) (lf 1080987068757049408) (lf 119310502109321) (lf 119310502109321)) (node (lf 1666396739890462770) (lf 1130500274633703462) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 13422878778)) (node (node (lf 1333091880732508168) (lf 15034023988) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1531272257522515988) (lf 1035947768177016922) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3350935) (lf 1130525565012131902) (lf 3350935) (lf 3350935)) (lf 7527091322972686172188)))) (node (node (node (node (lf 1335431) (lf 900825489059872796) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 123159664312372) (lf 26941055082509) (lf 26941055082509)) (node (lf 65426780905495) (lf 1130480481410842632) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244303) (lf 1130534361910591562) (lf 3244303) (lf 3244303))) (node (node (lf 2211886) (lf 105557411659816) (lf 2211886) (lf 2211886)) (node (lf 101717107957927) (lf 9150566945342316298294) (lf 101717107957927) (lf 101717107957927)) (node (lf 1576329145188302934) (lf 1130493676355878932) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3162439) (lf 6494019608349008805910) (lf 3162439) (lf 3162439))) (node (node (lf 14563844233) (lf 109962705928236) (lf 14563844233) (lf 14563844233)) (node (lf 4765294659) (lf 15033417786) (lf 4765294659) (lf 4765294659)) (node (lf 136355549855944) (lf 1130525562596212762) (lf 136355549855944) (lf 136355549855944)) (lf 3506553)) (node (node (lf 12013838499) (lf 9150666019036560490540) (lf 12013838499) (lf 12013838499)) (node (lf 5167996997) (lf 15034024062) (lf 5167996997) (lf 5167996997)) (node (lf 2023543) (lf 138001058709546) (lf 2023543) (lf 2023543)) (lf 136348770959466))) (node (node (node (lf 4630618117) (lf 109961632628764) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 136354475212852) (lf 3288719399) (lf 3288719399)) (node (lf 189121973370964) (lf 1130500272620437512) (lf 189121973370964) (lf 189121973370964)) (node (lf 3195163) (lf 666609712812425228) (lf 3195163) (lf 3195163))) (node (node (lf 1543675923) (lf 100064014286888) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 981890277923356730) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101313244) (lf 1103500665894404116) (lf 15101313244) (lf 15101313244)) (node (lf 3375445) (lf 828753601236353050) (lf 3375445) (lf 3375445))) (node (node (lf 1270064576834265106) (lf 109962705977388) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 11953940561512599404548) (lf 963880284305670208) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 69826572574823) (lf 138002265882656) (lf 69826572574823) (lf 69826572574823)) (lf 1116978478823964700)) (node (node (lf 88255274414894044026257412) (lf 13422247988) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16040845519) (lf 123159530422356) (lf 16040845519) (lf 16040845519)) (node (lf 16577650871) (lf 138000521019440) (lf 16577650871) (lf 16577650871)) (lf 6715389547731715719196))) (node (node (node (lf 1237127) (lf 8486484144393913319452) (lf 1237127) (lf 1237127)) (node (lf 62126769446953) (lf 864791188308705334) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711950553) (lf 1130534357481406472) (lf 16711950553) (lf 16711950553)) (node (lf 3260711) (lf 828753600296828940) (lf 3260711) (lf 3260711))) (node (node (lf 46732801187861) (lf 963882476215304232) (lf 46732801187861) (lf 46732801187861)) (node (lf 434205) (lf 136352864600122) (lf 434205) (lf 434205)) (node (lf 195719848542276) (lf 138001058545686) (lf 195719848542276) (lf 195719848542276)) (node (lf 3514795) (lf 7010555471708161441828) (lf 3514795) (lf 3514795))) (node (node (lf 2214830093) (lf 8855301941074556616748) (lf 2214830093) (lf 2214830093)) (node (lf 7822338331541218279556) (lf 954868682575216704) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1974385) (lf 134701180829732) (lf 1974385) (lf 1974385)) (lf 15033524276)) (node (node (lf 10847144912193109426215) (lf 981890277923356724) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14295916691) (lf 123159664640086) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 134704671424600) (lf 69826438225983) (lf 69826438225983)) (lf 954848888547082268))) (node (node (node (lf 42334217805837) (lf 1080949680932519964) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557187619) (lf 864791191127326774) (lf 3557187619) (lf 3557187619)) (node (lf 9224362949183415074970) (lf 138001058463756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326257) (lf 828753600833699860) (lf 3326257) (lf 3326257))) (node (node (lf 1252047979033059346) (lf 125359358771240) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 106115691372703) (lf 1035945568885194810) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911015) (lf 1103472078994309146) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 792726997603581994) (lf 3285391) (lf 3285391))) (node (node (lf 14966841503) (lf 1008926174841880620) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 8855473088855513284672) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 1130507971215212582) (lf 2007251) (lf 2007251)) (lf 126453166161978)) (node (node (lf 58827026571307) (lf 136352864600116) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510330785989) (lf 119855224012890) (lf 121510330785989) (lf 121510330785989)) (node (lf 3547567) (lf 1103492972534120516) (lf 3547567) (lf 3547567)) (lf 8486322014807327686684))))) (node (node (node (node (node (lf 286739) (lf 918820090991296540) (lf 286739) (lf 286739)) (node (lf 10994736874783114616866) (lf 1080976068271767604) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 9002984002601856041108) (lf 1117019166458445926) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260681) (lf 1130534361507938372) (lf 3260681) (lf 3260681))) (node (node (lf 9887797121271134789636) (lf 954857684640038952) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12282388627) (lf 8412634131997808754742) (lf 12282388627) (lf 12282388627)) (node (lf 15101305045) (lf 1130514566540247052) (lf 15101305045) (lf 15101305045)) (node (lf 3408183) (lf 882806691967041556) (lf 3408183) (lf 3408183))) (node (node (lf 14429708439) (lf 125352782102568) (lf 14429708439) (lf 14429708439)) (node (lf 4362592305) (lf 1026940568519524410) (lf 4362592305) (lf 4362592305)) (node (lf 15504023753) (lf 1130496975293464602) (lf 15504023753) (lf 15504023753)) (node (lf 3457393) (lf 882802288686039088) (lf 3457393) (lf 3457393))) (node (node (lf 19327877153) (lf 1117015864433901612) (lf 19327877153) (lf 19327877153)) (node (lf 1486237360156401730) (lf 1116998269160849472) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 2023603) (lf 1103492970520854566) (lf 2023603) (lf 2023603)) (lf 9060728890))) (node (node (node (lf 1335443) (lf 8412580074508629049372) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 1117010363385823284) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110881943) (lf 1103466580228128776) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195157) (lf 1130534363252768862) (lf 3195157) (lf 3195157))) (node (node (lf 1302667) (lf 119852807651368) (lf 1302667) (lf 1302667)) (node (lf 100617327796375) (lf 123157517156406) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025162911) (lf 1103478675661520916) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342663) (lf 8781442895090918227990) (lf 3342663) (lf 3342663))) (node (node (lf 118759605059732) (lf 123156845461548) (lf 118759605059732) (lf 118759605059732)) (node (lf 14161584323) (lf 1080990361923141690) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098538) (lf 134701583253536) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359103)) (node (node (lf 12013887651) (lf 109963377033268) (lf 12013887651) (lf 12013887651)) (node (lf 112713566560397) (lf 8043744298613848326220) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800679) (lf 1103500667370799146) (lf 8523800679) (lf 8523800679)) (lf 864776894657396764))) (node (node (node (lf 10000343173) (lf 918820093004709916) (lf 10000343173) (lf 10000343173)) (node (lf 7449468971) (lf 125352782102580) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930391) (lf 1103489669972656136) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211553) (lf 828743704692031500) (lf 3211553) (lf 3211553))) (node (node (lf 3422773267) (lf 15032860712) (lf 3422773267) (lf 3422773267)) (node (lf 3959775259) (lf 1080969471201902650) (lf 3959775259) (lf 3959775259)) (node (lf 7181475939) (lf 1130488178931875862) (lf 7181475939) (lf 7181475939)) (node (lf 3178841) (lf 1071950177184858144) (lf 3178841) (lf 3178841))) (node (node (lf 981871590655615114) (lf 1026915279751823404) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111747289283) (lf 7896125303430559924288) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438324271) (lf 1103473179177041956) (lf 69826438324271) (lf 69826438324271)) (lf 94567328546860)) (node (node (lf 1026915284114751620) (lf 15032860724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 2752624) (lf 1080980466318524500) (lf 2752624) (lf 2752624)) (node (lf 25233924184) (lf 1103503966308384816) (lf 25233924184) (lf 25233924184)) (lf 7822194192156302082076))) (node (node (node (lf 145138219294724) (lf 1035951070067343388) (lf 145138219294724) (lf 145138219294724)) (node (lf 11216124835161333661736) (lf 981884780365168694) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 52232909840411) (lf 1130488178260787212) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 792710504929165324) (lf 3162411) (lf 3162411))) (node (node (lf 14295408787) (lf 123159530078248) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956091) (lf 112157300195386) (lf 69823350956091) (lf 69823350956091)) (node (lf 9003074083391570215076) (lf 134700241305622) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506533) (lf 828759099599880230) (lf 3506533) (lf 3506533))) (node (node (lf 121506572181645) (lf 1117002670294368300) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687883331) (lf 8412697187890150195264) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175194289) (lf 1103503965503078436) (lf 16175194289) (lf 16175194289)) (lf 9060728884)) (node (node (lf 126456052375686) (lf 1080969471201902644) (lf 126456052375686) (lf 126456052375686)) (node (lf 14698569875) (lf 117656200757334) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 1103489673596534846) (lf 3187075) (lf 3187075)) (lf 1035913683047710748)))) (node (node (node (node (lf 1106053) (lf 123155771768860) (lf 1106053) (lf 1106053)) (node (lf 94569476931722) (lf 123159530078260) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232775721031) (lf 1117024664016584816) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 134705073340486) (lf 3195149) (lf 3195149))) (node (node (lf 95118293049477) (lf 1026915279751708712) (lf 95118293049477) (lf 95118293049477)) (node (lf 1387137825643986964) (lf 918834387998048310) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832803997) (lf 1130534357749841932) (lf 14832803997) (lf 14832803997)) (node (lf 3309887) (lf 1071938082557181972) (lf 3309887) (lf 3309887))) (node (node (lf 10134659209) (lf 131948912394280) (lf 10134659209) (lf 10134659209)) (node (lf 106115691389105) (lf 1117012562409111610) (lf 106115691389105) (lf 106115691389105)) (node (lf 16712081637) (lf 1103486372645683226) (lf 16712081637) (lf 16712081637)) (node (lf 3506547) (lf 107764488126532) (lf 3506547) (lf 3506547))) (node (node (lf 3422855203) (lf 9150611975841031946284) (lf 3422855203) (lf 3422855203)) (node (lf 981897982156300482) (lf 123159933681754) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1859795) (lf 1103503965637296166) (lf 1859795) (lf 1859795)) (lf 123159933182042))) (node (node (node (lf 1089541) (lf 9150449837458353291292) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 1080983764853276724) (lf 130303739076749) (lf 130303739076749)) (node (lf 999917878962176150) (lf 1103472077786349576) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3162391) (lf 828753600028393480) (lf 3162391) (lf 3162391))) (node (node (lf 1695903) (lf 7113965608) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925142) (lf 1035927978309894198) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708973726) (lf 1103486372243030036) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3342667) (lf 882787995034877974) (lf 3342667) (lf 3342667))) (node (node (lf 32437539397651) (lf 1080958476085526572) (lf 32437539397651) (lf 32437539397651)) (node (lf 1017928978064244931) (lf 136347495776314) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16175177901) (lf 16845832224) (lf 16175177901) (lf 16175177901)) (lf 3473791)) (node (node (lf 55528894275619) (lf 123157516566580) (lf 55528894275619) (lf 55528894275619)) (node (lf 130305886822541) (lf 123158993387596) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798647) (lf 1130534359763107882) (lf 7986798647) (lf 7986798647)) (lf 963856087935942684))) (node (node (node (lf 11074117765) (lf 8486457122796149047324) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 126452293746740) (lf 1450033) (lf 1450033)) (node (lf 16711885015) (lf 1103492968507588616) (lf 16711885015) (lf 16711885015)) (node (lf 3326241) (lf 7453151215494289850380) (lf 3326241) (lf 3326241))) (node (node (lf 12013707411) (lf 8456192040) (lf 12013707411) (lf 12013707411)) (node (lf 483381) (lf 116561655005242) (lf 483381) (lf 483381)) (node (lf 7181459491) (lf 1130493676490096662) (lf 7181459491) (lf 7181459491)) (node (lf 3391835) (lf 6272640672762163413028) (lf 3391835) (lf 3391835))) (node (node (lf 18143888236565) (lf 94566456180780) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377215173) (lf 918839885556187200) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507192058063) (lf 1103478676735262756) (lf 132507192058063) (lf 132507192058063)) (lf 1116987274916986924)) (node (node (lf 1368103) (lf 131948912001076) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 981902373625217110) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 134702926594110) (lf 2056411) (lf 2056411)) (lf 9150359765465805717532))) (node (node (node (lf 13490069641) (lf 1026906484061798428) (lf 13490069641) (lf 13490069641)) (node (lf 132504104607889) (lf 100062672142390) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610379350219) (lf 1103473177566429196) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309867) (lf 972878683977744396) (lf 3309867) (lf 3309867))) (node (node (lf 14295408773) (lf 116556688949288) (lf 14295408773) (lf 14295408773)) (node (lf 69823216705591) (lf 116555346772026) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029808136231) (lf 1130522263792844822) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457383) (lf 909828290939273254) (lf 3457383) (lf 3457383))) (node (node (lf 990878240020267148) (lf 8486457131592242069548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 179227241136199) (lf 1026943873228505152) (lf 179227241136199) (lf 179227241136199)) (node (lf 974899) (lf 1103475378334548006) (lf 974899) (lf 974899)) (lf 1080963975187660854)) (node (node (lf 26940786663433) (lf 116561655005236) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734814781461) (lf 1080987070501879898) (lf 46734814781461) (lf 46734814781461)) (node (lf 3252619) (lf 1130514569895690302) (lf 3252619) (lf 3252619)) (lf 85770363109404)))) (node (node (node (node (lf 1597573) (lf 1080949679992553500) (lf 1597573) (lf 1597573)) (node (lf 3288703019) (lf 1080980466318344244) (lf 3288703019) (lf 3288703019)) (node (lf 47834326425623) (lf 1080990361923174502) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326221) (lf 1130522267282505802) (lf 3326221) (lf 3326221))) (node (node (lf 7526974222789667537028) (lf 1116987273641295912) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437512784544503578662) (lf 1008926175512969270) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 192420910940246) (lf 134700106776596) (lf 192420910940246) (lf 192420910940246)) (node (lf 3195205) (lf 6272631657866327261206) (lf 3195205) (lf 3195205))) (node (node (lf 14563860617) (lf 819749693805723692) (lf 14563860617) (lf 14563860617)) (node (lf 12953567408) (lf 15033253946) (lf 12953567408) (lf 12953567408)) (node (lf 136355549855972) (lf 1130514567479771162) (lf 136355549855972) (lf 136355549855972)) (node (lf 3424633) (lf 1071975470918910040) (lf 3424633) (lf 3424633))) (node (node (lf 87650737709102135901454371) (lf 1035922480751755308) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 981896882577490058) (lf 15034024042) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2040053) (lf 1103478677137915946) (lf 2040053) (lf 2040053)) (lf 1080983766665396314))) (node (node (node (lf 4630585349) (lf 981894680399265820) (lf 4630585349) (lf 4630585349)) (node (lf 1062944631225090188) (lf 126458870415412) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1108007568553951382) (lf 1103475376321282056) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293463) (lf 8781623031379431981064) (lf 3293463) (lf 3293463))) (node (node (lf 11879456905) (lf 918834384642424872) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184567) (lf 918839882200645690) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025212121) (lf 137998641971220) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260753) (lf 8781623039076013375510) (lf 3260753) (lf 3260753))) (node (node (lf 1270046982634954770) (lf 8043600165833586163756) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 55531042086981) (lf 136347898544186) (lf 55531042086981) (lf 55531042086981)) (node (lf 1957999) (lf 16442245152) (lf 1957999) (lf 1957999)) (lf 85770967138332)) (node (node (lf 55528894341157) (lf 1080963973643681844) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062970472097415308) (lf 981901274113589332) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16712130743) (lf 1130507971886301232) (lf 16712130743) (lf 16712130743)) (lf 1116978477548240924))) (node (node (node (lf 13221798021) (lf 8412679153700431380508) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605737) (lf 1117024657037197364) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564368585) (lf 1103503963624030216) (lf 14564368585) (lf 14564368585)) (node (lf 3162407) (lf 6493929530858903093260) (lf 3162407) (lf 3162407))) (node (node (lf 14161240211) (lf 1080969471201902632) (lf 14161240211) (lf 14161240211)) (node (lf 532525) (lf 125357748158522) (lf 532525) (lf 532525)) (node (lf 15504007331) (lf 1130496975025029142) (lf 15504007331) (lf 15504007331)) (node (lf 3277151) (lf 828755800930730020) (lf 3277151) (lf 3277151))) (node (node (lf 1946378261) (lf 1008911881190506540) (lf 1946378261) (lf 1946378261)) (node (lf 117111747289221) (lf 8486457142587358347328) (lf 117111747289221) (lf 117111747289221)) (node (lf 16108085454) (lf 1103486373316771876) (lf 16108085454) (lf 16108085454)) (lf 105562176487476)) (node (node (lf 10846928735012546469922) (lf 918839882200645684) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14430150867) (lf 123159664476246) (lf 14430150867) (lf 14430150867)) (node (lf 2007261) (lf 16845832262) (lf 2007261) (lf 2007261)) (lf 864776894657495068))) (node (node (node (lf 1400971) (lf 1035913684658733084) (lf 1400971) (lf 1400971)) (node (lf 131954281685136) (lf 8043645207327418089526) (lf 131954281685136) (lf 131954281685136)) (node (lf 122610245001371) (lf 1103478675124649996) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244337) (lf 6493929535256949604372) (lf 3244337) (lf 3244337))) (node (node (lf 152835740327954) (lf 1117010363385823272) (lf 152835740327954) (lf 152835740327954)) (node (lf 11732696719620923932718) (lf 981902372551442490) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 16040911075) (lf 1130534358420930582) (lf 16040911075) (lf 16040911075)) (node (lf 3457387) (lf 8191327237512327004198) (lf 3457387) (lf 3457387))) (node (node (lf 14966579355) (lf 1008923975818592300) (lf 14966579355) (lf 14966579355)) (node (lf 13490495625) (lf 1117015865776078912) (lf 13490495625) (lf 13490495625)) (node (lf 2023669) (lf 134702523793446) (lf 2023669) (lf 2023669)) (lf 15033491514)) (node (node (lf 1333091880732491784) (lf 125357748158516) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1531270608053633044) (lf 8855473103149164445786) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3416479) (lf 1130534361105285182) (lf 3416479) (lf 3416479)) (lf 7822239228152575868956)))) (node (node (node (node (lf 1597575) (lf 7527136358968959959068) (lf 1597575) (lf 1597575)) (node (lf 3020201997) (lf 1026938369496236084) (lf 3020201997) (lf 3020201997)) (node (lf 103367511432038939215151174) (lf 1103463281693196296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260687) (lf 1103503968992739416) (lf 3260687) (lf 3260687))) (node (node (lf 1187979) (lf 13422198824) (lf 1187979) (lf 1187979)) (node (lf 105015777091751) (lf 981884782781349942) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195735) (lf 1103473178103300116) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211591) (lf 8781415873493153955862) (lf 3211591) (lf 3211591))) (node (node (lf 14564139157) (lf 918828887084269612) (lf 14564139157) (lf 14564139157)) (node (lf 5033730115) (lf 125351439925306) (lf 5033730115) (lf 5033730115)) (node (lf 136355549839560) (lf 1130534358689366042) (lf 136355549839560) (lf 136355549839560)) (lf 3539321)) (node (node (lf 15235063971) (lf 1080958477025542188) (lf 15235063971) (lf 15235063971)) (node (lf 5167996941) (lf 126457259835494) (lf 5167996941) (lf 5167996941)) (node (lf 8523817079) (lf 1130507971483648042) (lf 8523817079) (lf 8523817079)) (lf 9329164394))) (node (node (node (lf 2483200005) (lf 109961632792604) (lf 2483200005) (lf 2483200005)) (node (lf 4228259887) (lf 15033417780) (lf 4228259887) (lf 4228259887)) (node (lf 189124053770326) (lf 134702523547656) (lf 189124053770326) (lf 189124053770326)) (node (lf 3244315) (lf 6051198665889813790732) (lf 3244315) (lf 3244315))) (node (node (lf 1812111379) (lf 105557411708968) (lf 1812111379) (lf 1812111379)) (node (lf 4228341811) (lf 123158187737146) (lf 4228341811) (lf 4228341811)) (node (lf 15101313240) (lf 1130525562193559572) (lf 15101313240) (lf 15101313240)) (node (lf 3391829) (lf 972878684917268506) (lf 3391829) (lf 3391829))) (node (node (lf 87421711769747) (lf 918828887084318764) (lf 87421711769747) (lf 87421711769747)) (node (lf 11953940565910645915652) (lf 123158725656640) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856897071) (lf 134704670638112) (lf 62129856897071) (lf 62129856897071)) (lf 85770967695388)) (node (node (lf 125905692565667) (lf 112155286782004) (lf 125905692565667) (lf 125905692565667)) (node (lf 130856783569098) (lf 8855464092651374805076) (lf 130856783569098) (lf 130856783569098)) (node (lf 2039929) (lf 1103492971191943216) (lf 2039929) (lf 2039929)) (lf 774704901707366428))) (node (node (node (lf 1368199) (lf 8855419025868775440412) (lf 1368199) (lf 1368199)) (node (lf 11215908654132681343016) (lf 109963377066038) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711885001) (lf 1103463281961631756) (lf 16711885001) (lf 16711885001)) (node (lf 3309863) (lf 6494019602851450667020) (lf 3309863) (lf 3309863))) (node (node (lf 46732801122309) (lf 981896874993221672) (lf 46732801122309) (lf 46732801122309)) (node (lf 368669) (lf 13422805050) (lf 368669) (lf 368669)) (node (lf 195719848542244) (lf 1103486372377247766) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375461) (lf 972878685588357156) (lf 3375461) (lf 3375461))) (node (node (lf 1946329101) (lf 864785694911365164) (lf 1946329101) (lf 1946329101)) (node (lf 8412634141899923931268) (lf 1008923977160769600) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584210993) (lf 137999715713060) (lf 7584210993) (lf 7584210993)) (lf 9060565044)) (node (node (lf 10847144912193109418018) (lf 123158187737140) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14698602707) (lf 8486529212276024311894) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640414) (lf 134705074077790) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 963856087936040988))) (node (node (node (lf 1206988891270258692) (lf 94561490010152) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 3959873587) (lf 9150449851752004452406) (lf 3959873587) (lf 3959873587)) (node (lf 15101305051) (lf 1130507969470382092) (lf 15101305051) (lf 15101305051)) (node (lf 3375413) (lf 6494019607249497178132) (lf 3375413) (lf 3375413))) (node (node (lf 10671546515) (lf 15033253928) (lf 10671546515) (lf 10671546515)) (node (lf 12886466742) (lf 117654858416186) (lf 12886466742) (lf 12886466742)) (node (lf 16577781927) (lf 1130493676758532122) (lf 16577781927) (lf 16577781927)) (node (lf 3309935) (lf 7969786166841337839658) (lf 3309935) (lf 3309935))) (node (node (lf 999903581552459926) (lf 981879283881033772) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 50032947060803) (lf 1035933475868033088) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007219) (lf 1103489671985922086) (lf 2007219) (lf 2007219)) (lf 9060565050)) (node (node (lf 58827831877675) (lf 13422805044) (lf 58827831877675) (lf 58827831877675)) (node (lf 117112149942421) (lf 1080983765792981082) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 1103500669115629636) (lf 3383707) (lf 3383707)) (lf 819740901202378780))))))
set_option maxRecDepth 524288 in
private def p36586 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dfc6b68fdb1fa6174c2c585810af236547d081ed18ba379402d804500e20ddc1bc81150236381c70a84331c46100c67b8cc31e56104c1f88bb29f4336547f38fa11b993fb63888feb8c3a02727d0c2031fb6088c6d78243013a18742f7865b13320a447d082fe9fcf3dfc6b68d950316080c1098fe1847a02747c6861d060a17bc17f865b0522075a7bfcfdb0406084c113822b1b5e373411d8fe102ea347c6a2809d0c3a17bc32d8f7f1b2a3f9c7c689991fd30c1414882fe9fcf07bc62e8de51fce3eda3a0c7410cad3f9e08d8d45029e330a7bfc05f03323dfc0f14fe58a0e07227f1c7210cad3f867ed820304560c0c1808fdf856a0c627edcfdb014e3f827edcc8f1a8a3f6c6d78fdf1fc202ac0bc817519ee347c0a880c11f6e02741218d9503c60a4407b8fb59f6a18ba7f0c2031fc23f627efc2031fb23f7c7f0cfa106013f7e64782031a8a009c7d68d1f02a23f6c6d785d1046e06646ca82430056173c057817d02f20e647138cf71c3a3f1606084671f893f76391863c9fb7323c1018fd91a8a084c2e78221042235b4013802b00763eb468f815100fe18342f3863b1fb60c04057817d02f20e647138cf71c3a030423381389fb7080c7d08fd98ba208d411c8fd580ee3f527e9c2030ba2027c051830104d23f4c11a8fd784723f560cd82109fa7080c051830104d237341828995042602cc18c8c5d053e36547e8c23d03de3e327e7c39b1f953f36390869c9f9702747e4c6190bce1ac41e04fc78c7a1c8c30d4fc5827218f42f5c5eb1f87186c04e420384063792356c6410dfa1ab20fdc0c11f6e02740fd8fc1826e3efe7da863a9f7b3e3c3224fbb8b9e3ebe03a81469f0f3e1c0a88073191d3df62c6858100ba017c1588f7c8407080c6e6830f1f530c04051827084073cf46d78203042a35b410c8c8f009e01cc11d85cf1a8a3ebc62e8fbb029a02540518995028e0a44150829f1a3e33dc6ca80c103263ea27ddc23b1f7302747dbc6191f6b179c7d9c64503053ec618083051f553ebe02780730ba602cc0e18095004e046c0b58fad82ea3e127d5c1811f1219127d4c1ef01ee3e9e0eb86351f4b1bf432e4f9f81ee018c4bac62f0e831c8430046278c8e0b163918626840725d46f2830f1b9a1d0410182c5038a35b40f58d95053e0c0a4bac3010e8325d43a08f9e92eb173c2c5858102fa05e47138cf71c2a10dc20d89749f471ca43854f9f8b1616040be81791c4e33dc7cf8e149f430c3c6f24f9f886e106c4bd4f3d80ee08324cec0791e791d062e9858b0b0205f40bc8e27092a10dc25e89768407173c2c585811132222c101874102fa267471347418e820c027cdc7250de51d066f28305112622043a0820d1b5e08041878f8d1b99080e44988810e8208346d7820104063e6a7cec11106313e6e0bc830305220aa46ca8f9983ae3e5e32f8f95813a17cc3104f918b9e3e420e2c1c5002a07327c9c0751f2126660c981d6858b0b147be89989f2303440a54f8f8e4218627c6c25f1f1719cc7c4c5e70c3202727c3c14d029e05446618c8f1f03013404a4f7d81560c0a4ccc2c505fe0c0c0be817902ea389c4cc8c5d133e37941878dcd03de07c46ca89711ad9267e2e7858b0b022264445899d892a22244468449086126666f28d451a3e174c090811b0976330c0b5814f0f95265605183029303017c4b8c19903c517e602d8970858b17e416285cb1bc9259e02f819903c917e616282e10bf226844b383790a22141c62e8de5133a265444b829f0b4e36542f081ef0e0f1cbc2b085fb8bf61c1a4b3c5f912cd25c60388121014602dc4b4c319060117e617082c5087217dc2fc89688bff0a7c18c45f9933610e41bc85110a0e31744cf89971132168426585c10e261c5c2ff85f90dd21c1427a81ef0ac117de2cf8f6f0bc10b1616285810af20ae42e642c59efa0b844b385cf1f0e144c2838971133226844c0894d132a0f3c2d384cb0bc21cac2fb86f30e1a149c16285749efb3df47c04f878ba6162c2bc834f08053e162e78f8380ea052a7c0c2e119ee388c2c585811e42266c4b48507132e132c2d085c30e2617fc37484f3082610cc4bd4f218b3e3c827bfc29f1bc93df61508de49ef7167c2e145fd8e4e17fc38985c2834b17f434441a3834606942ca4f799ec63dbe7b787269eef04241584f7581160eda7b9c59f0bc53dc638a86818e4a1a027b7c5ff0e2617127b6c5b70b2e0adc2e64f6b928e0b3c4944f698b3e17127b3c19f00593d960cd804f038d3d8e2d585e29ec31ca43424f5f81da05aa7aec3d508d53d6e2cd83d70886123c07684049eb30b544944f57879e0fd27aac4830bb53d4e3e682dd12511b3639486cc9ea3122c0b646c58e521b12137c26f01613d3e2c4857b1e513d361e683f29e97004c014835c9e93195c39086729e8f0014000841306d203e47a2c6a31e871bf431a4f41885612aa79fc0a9015a00b20cfc19d033e165279ec3b907313cee1de80b08da71c843694f3989120eda79bc05b016e01c279ac05b1e670ddc0384f3187823cbe34e8f2d8e421ac221ac58108622bfa217c4350b0a10ba795c5d3098112be628846718b112ae25780af09553ca624885da9e4f170c26f8f258e2a1b8639286e09e470e0c2364f218b8617843898f1f8e521c9a5eccbbb08762f6278ec5a50b893c6e1ed83dd0059) (ReplayFast.packedGroup 6 0x3784844889911161254444508984a23374686908788364216060905692ab173c4af895512a612546f05083847608f46b847c99b56368c3e48ffca1030c84006507f82f20a84181499383e235224a6c0b320651f3e0668fac839b093c3e790530ba6264c057817502fa156c4a6816b023e03ac25d888d0236093c8298993015e156c0e681f109fa30d20e6c993015e155c2ad907f1a92140c0e6507f932641f6057907b89fa156a83cc199038525364a687bb133f0b3c3df494d815e028c053894d12ee267c83c815109fa349283cc4fd1a05267e27e8c7092ef028c0538f80929b174c2e785d11226025404d801700a20e641d8491392262534630814f18cd25360ac81511929244e64c8cfb02aa31a23e7c2e10ba6244c29b89770236267c4c9817502d61f3c29b82e120f20b4c4a650799e423f86169894e8f9f1f4479087ce933f0aec15c82fe92ef264c2e985810b1605e40be899f03de309462c8c4d086e12f420d8976933f05f40bc8f3d1fc2267c6d550778aa615743564fe183263f824c9c303056a0c02489c24f20ea080c0e785890b021744489853b0a8614042b58992a0eb2524167892ca0e703dc06080bd19293fbe30f809c8ccf1c843334913929e17be16789328bcf090404e861d0bde196c30c85e70ce6064c80b89991fc213a41488fef05fe244c182853d04c941c603b820d0422084c0c48fe0a0df064c27781dea0db0274835c98b133141a6388865aa0cf03dc66b506583d607bc6185063843a08646a650618c92417e3888604a0a307bc8285053840609040fd905302f23e441508d0305fe349418281111942053c7d5505383f6334c1018241013a186430e85e70bde19143198d2520a603dc14882ff060a061a82ec5211b11416e2af8f8aa0b317bc4485057813a3f1407e5053817603048295055864a0eda829cfad1a052dee5bd900f0a7a2e0a828c03300c5413e6c484ef1c114136391860ea0970a444cc50499a06411e2778d14a08b137c7d1c5751f461b7a821c53d0a722ff2820c04f012940fe8169032a07b1c8c334498b9316196a81dc53b17f140e60a8809d010240de30c87210c1940d60288098a06701cc0228094a06314ec43b502f965614ec592502d8ba640ae087816aa053174c022804702dd195e01885f300ce0764300800b0bce1a741b545ff8d4e17d604e85f50c4517ce32b865f0bce17cc30086a50bfd409e1208da31872409604e86190c3a179c2f786010d4217fe2ff8066a0470c74810c09d06d6187480fc7110d414076113820ca037197c36c86a4982f09042af8c17164e07fc7c5cf8b04c140660c48210a02f064c0ec50158b1a1604158831905fd404e190841b06e140360138210a017075c4cc8189042236627fdc5210642119c1c64f9180ea3e42448c63301ed1f2605d80c11f5a341a0fdc20303f61f24448831905fe0c0414882a902ea402a7ecc90f03fe23326d9c063000203da356c6ad0139224610181fb1b661f267ec8f3d00be174c2e7829f0606078c05380af02fa05d40158189033205b41cc88911a56342463c8d511b3237246e0815108ce086c3e44891912240347fd8215043231b2806c2411a7a321c68b81511f7122462e9816d0b9e31d46a68d071a5236946d5821d02a2119c3e441fb80be07ec0cc8891040625a40bc817506320bfc148900ca0231c44319500f970a2e042a18b7ca01b402c6d948d98836337246bc8d511b214ec46b500b8482337468690098182401e07b8fdb813a3f16319898b8e221872356c62104c619ee2f9867a8bff00141b541fb83f617fa1c5c7210c5d07ee1c585d100e63fc4119805f0406174c2c48579014605e40ba86ad048e401c7e281e303ca0a7c7ed804500e2026404a814d02d60394016834109ce142c68681fb131606d4499892d0a7624ba0fdc2151a5607ec66c498b9316264429d898ca00f33fc6918fb900e605340a78095009a32727e2c20300e63fc41c586ad048e028c2e882331f8a34ac8018c3d008a0254802c14d1f71400e01a900180c63ffe04e8f8f9f1e18027e2c20300e63fc41c586ad042a3f127fec41b01f93f161238f8b048e3dfe2af82609213017c448c29f03c51ab602f81e3053e36721c5c5d100e63fc411982030ba6173c00a802700563eb444885ff014602bc0be8099012a0e640b5839b029a0e2c0bc89088717009c7d68189048e3dfc7e28ffd1a1237246e080c108ce14841c586ad0271190637e86409ffb07c410a8ffb1bb6046c6284ffb848e14847fcc2071fef17ac3344fc599fe35a47e28d628bff0c042ff83029fb736cc0f88c409eff17447f882331efe0c0c14f82a919b93dfe0138fad0056173c057817d02f20e6466c8ccf198e33ac67982150a42119c4bf49099efe335a448c5d100e63fc411982031fb60a7c0f0889112123fbc6ce4ff5814625a2484c5d11212244c29e856b121d3fbe0ff88cf0a862322448c8931132150c4484fdb804e3eb401580150ba201cc7f882330b9e0bfc4ca8303060a0254057817d02f205341cc8fdb19b2335c66782411fdd3f6e2e882331efe3f6c1238dc11ac63fbe10a8f8c9fb7148444982d111953dfe6cc8d071b5636941208fc4840717441018fdb00e63dfc7118fef1fe708cc7f8c1a104213fbe7118fa11bc93f9e18281809fa706d45ea4fa1861e3cae14f82fe9c47)) (q (ReplayFast.packedGroup 6 0x365418790e58ace09da871c07304460832870c5670aad437e1678804a06f40dc04e50dd809e089c0cd81c29f8f0b2c04e8fc7026d3cb604e83c71e5a186286dc0bf017a340c7c88cd2a0e7173c83980f700ea02ec0a450d99b320b2c6db50d780ee3fc286ac0b504e1434e0a6815117ae31f2868c0770442083a484c1991211433e1658136993b00c40198c9d18c22f5c65450cd80fe432e03290c9a0be1842863c0c101ed43161658204a18727fc1678adea1832c441678a32a17f05d418050bd879e0fca0a3c0750ba6173c13880a3016a051c7c280cd02e11a1603a85d30b9e004c029804f0d0942be12b82591701425e21a81cd00c2425c64a82b5215e273285dc2d1139942e61678948a15f0b344f25097839a10d40308c95056a346e16782d515892e0e1668b82992b3e442c6858102461f3c1574b63830203dc5acd0110c9110d65ac8c95086a346c6144435919607345ac8c95086a425c67d8d0903de343468182b5023e044414f8cc71a2242bc1858b62a12f3424148840d0212331c07d862f0e42180468d8c2903e207bc67f8d0300a606640e4806509ca00dc6894d1b8236343235fc5d30b9e425a21ac43515621afa606c6a106d51afe21a81cd0b1a160435f82b5055d1afe21a8b590d7e325221ac43516b2325408f8d0c886b303468d85d30b02162c180817902fa331c68e8431097610d2606cc0d1a21185633786d90c2930362e984c1162e30341738b72a16f33fc859c0b5045609c2857cd1b0ba6173c20684111a3a425e26084aa96b32d6468485d301b605ac68681cd056a42b44898bd719fe02d403982912166344484b82a3198e3fc413890731a0e084c31a8245031a1bf48575097839a343415a88cb1a06425c0f690b5822a30a2859cb591a12174c06d816b1a1a073415a90ad12262f5c67f80b505220a7c1508d03198e09c40c590730426088c31a8d070dfa090c857c66d040d42b641582cd10292d662e980db02d62d64854c7e920830b3c40a4b5999f6174c06d816b039a343415a8291119615e42c5891300e641042028b590616097468882a1198e04948398045016618bc04b87210736428e35883c896b32d644f2504181b633ec0e68d0d0522232c08c8121198e30a483981ef0c5e340c390829f0c8a34447c7c30b030d2d6606e8b5897af01cc05a822b208117d62fa86ba936b3e4405781770aae1dfe67985dd19ed199638486648e4f02747c780648d9f004c022868582e2052221ac41117ad073621a89b5086a073417790a8888f046c18a4435839a29f484c82e1086a111c66386850d7f044418a4685888e325458b85d30af2162c3428aef08a61012342c5d302d6205406e89cc888f10d43c08b31039a29f484c82e10b9e3e442238815028e052405180af02ee004c0668cf3062e332c64985dd02b233dc632855704d60252223c5d3088e03347c28177097a2c5a223cf91086a073453e909905c2232c2e984472146273418b81710d0a10e4856468599de048461281ed199e08ac16d8948888f273421a8a6f166216ac0e68a7d213209ec14d90a30d0a0aec3948b2f0e261afc2e2443594de2cc42d585cf1616073453e909905c2162c07a8295088e0c5415d89cd165e1c9c21a877f15de0f3c35f85c50e2a1c9436790af08d51dfe59885cf1616174c2bc858b080a3d6c21c8aff0b8a0f5424a87150d1211aa21ac77f0f02173c5858b310b1620540a3814902ee009c0f18ca11b22037424a8aef15fe110c21a4727839a29f484c82e1088e1e045378317139a0a543bf88cb0ba615e42c58d03192a05ac4b8881503c633fc48980dd002a06d405a8aef163e025c1aa8408888f073453e909905c2111c59782bb0629111e5378b310b56111c35fc4390ba642b2223c0db0b9e2c2c2e287150e4a1afc2238f5715dd111e07689cd05ba20520e6c447039a42942e98727215b130458b47279ba203d458b845d0e4e0af27f9c1eb1ab107368568447139a0bfc46587810efe07347f98f910e4f173c5858b310b160aec3938b2e9fe7174c2bc858b192a05ac40a80dd15de10142298b16839b17443e78d0d216234248598cff036207ac0e68ff31a0542ce3e790b11a1225c468181ef023630a2398c5d301461cc413850b1861e0bfa393cf7b0e261ca43938f73215f124c24a8aff086a112458b4447888e26d616789b4a15b0c0c0ba8d0ca15701d42e7814b028e174c0138013019a070c398c22b02e11a4e8298d748d131c943674447859e42a48558a53215a173c51685ab0ba61a2434987310bc6124c24a8a231472111c25d50ad84fe16ac465829703aa292428689f8a15716ac2e982cf0b861c4c39487271ee6124c25e8a38a1530b3c52a47178e321c5a853c621013942966888f9119c1428e66e90a19f22343284fc7250d7d427622484ba9197232c16788aea1370e646f750958422367a53ec30514fa4254598509994fa2b1284bcd031a2216342c08cc705660a5453e8a6e95630c3c6864a7d94fa0b8c1778b8294fb2ac41738a7ca12b0bac53750938aba154a848c0750419423e0ba83029f2305cc7c8508b80ea173c845508d80ea173c018803318fe32c4845c0cd02c20522844c7290e4e3dca4b4cd070a42345a4aac1cd049e25544b444af895e30a24aac1cd049e173c2c0858b02ea05e40be831905fe10dc14889551bae) (q (ReplayFast.packedGroup 6 0x44743228219030634aa890c245047636da342c14d197e07a4096909702ee05d47c885d30b02162c34290f5013a091410084bd086e37b488fc41b15f143d639881e90c32187439087110c8a18cc07b80bd030631a48458c988d0b053486b812d212e01ec88e821303fa086c04e86190e42191487a81990d0a070a88eccbf0e6207a40ba807f0c22183c38887230c66186c07d809d083644661228dec997f435c39881e902ee05d405180a70b9e37d46a18dab048a027430c861d0e421c4430686450c6643dc07b8305061602ec00080bd1b92052465f8271029a422c109807f19151cc6398817705220e046c890d71b5604b484b80af0156029c2e781e3005641f41cc8e270a423862398c38102ea029c2e787311afa349488b91111ae242441088213004e066c0a48d49029a4464391860f00fe31c48718d750616446e11f81f11f19446630d8647013a0ba40c05111870207a40ba8d7d025a425c0578245013a187438886a1222236242908d950ab613a48098d84a22f00c40198c7121163282888c38103d202bc05385cf0732361418d841b06d11cc686b81750e621a84388861d2222367c04e824720fa37da888c7310d421c4430e90d7222241f404e9115849a36ba888c7310d421c44886c61d048a0272882c30b04c943e686b89b51a991cc639890d7052207a40bb81751f2202bc05580a70b9e16042c581e3004e00ac0a48399029a34f46f78da5048a027430c87210c8a0604704843705d60b8c20d8b028e63435c14881e9025a425c05587310a42079c27490131b4526d605589708e630a440f480ab03ce13a4809907d1c2907a61c0812d212e05d47c88cd319c2435c66b8245013a187438886a10e620a440f48ceb0a4226d20f4c0af0156029c2e7839919d200ac18d81e909d20daa80cc4e903c91cc67c8817719e605d4670838119a6435c66b82451996027430f86fd0d1a1cc466c830b05f217744dad07d19ed1cc67c8817719e605d4670838119a6435c66b8245013a188436c86ff0c3e1bf434680ab0e62333c0cc81e509d226d427e8cf6936b028c2ee854d05f2157445ec30504ed1cc67c8817719e605d4670838119a6435c66b8245013a187c37e868d025a425c05780a3014e173c2e881ad20fa33dc2ee852105f233ac1828395073209c40148237012605221c0c12d212e05dc0ba8f91015e029c2e7858d0b02073c15990f9117a33846798249136a1cc404e8c650c32186c30e80310e421c8c388860d0bd2196c80c81ed199e434466b81930702077c0a484e9029a156c03f8cf703fe17745395019814e26640eb901919ad26d67c88175117a3384124812d212e0c5c4da8cd8917b22f487c910503de07b46958d5121e61bf48875105a1f244141248f9ea207029c4cc81d721ff40646944f9f9b661b6432f81d7000e000c7cf48bda1f205dc05390ff220a092445e8db30db2197c4cc81d7203236aa6d9c6090c6e36ca45ed0ff220a092445e86fd1fdd22f687f910521f23e440ba858d0b02073c159910f220622f24c5c98b03b9440e0579102a20b43e40ba80a70b9e423469980630c02181439087110c5e192488650ff825a425c0ba81ed21fe44148808d58a20b028c87f827703da43e47c881750b1a16040e782b302ee441487986fd2222443c2b38d44a227173c54f82e714cd44460f6817721f23e440ba858d0b02073c15980a321fe09dc88290f30dfa064c12490f9013a1874388865b03be13bc69c910f8c9618d405385cf221b03dc05d8149221705340c151058ba64414868910f1b5544162e98d690ace44346b650ff83da43e47c881750b1a16040e782b302ee02bc18290ff049244148858d4d1ad2424413585570d1e35b42ee82f8a21705dc2e990d11b56442c887c5671b5e443625e85dd154d442e86880af0aae36bc2ee809d05f2187c884c6fd0d19441e69490d11a45441612490f902ee02bc87986fd0c6a192c34682f921ee350c881c5dd21c2351287bc0a70b9e43da87fd0f902ea029c2e78d331ab243446cf90f30dfa18d432590f781ee060405d90f6a1f304b484b817521fe0a5487c8d3303de07b40e98db71ab244041828fbd813a3ef40c35101a1a2367c05780a3014e174c2e785d104ee42cc2b38df70a4237bc82ac39520aa0e6287fc12d212e05d47c88ce1049243fc18b8fe7136b07bc7c88ccb02ea3384185809d1f1a18641098721212219cc66b826503fe15744da8acaa1ff3e443988c65006205d467082491996027430d87230bd2186439086450c02183409690970146029c2e7806303a20e040a4814d030201fc18290fd842609c21c0cf91199602bc05385cf005202ec0668399001a324c675838121f7056404047319f2205d46708249013a186439086450c02422c649803300c607b4667873117ad43e60ba80a70b9e0a5484680630c02180c39087230c32183c04e823d048636dc6cf909121c608441098c7f004e01fc87bc14d02913f9e6db829519b11cc60a68f91199e332c7f38730a1eb028c2e882371a463f9c13850f384863fba878c0c105960a5409b90c7202218fa53eca7d158919be36c866ea1df159c2a94d519aa23f546cc4f95854242c2347cf950d1d43ae8758d1ea1a3066c86850ed8732358a875c2cb1b5d1a663888698a1d3066c11a46a78d221a9a873c0b521c635c412282471afa) (ReplayFast.packedGroup 6 0x18dc0eb4fa5815e029c2e985cf0ba208f41218db71b3e0844871802b18fe0e641d98def073e22da32fc0c10e620b942e985cf0ba20bfc1488fa51a7a119c32f823d048634ac69490e318d20ecc1cf88de8cbf440c31bc65f0db218dc8634fa5815e029c2e783991a7200ac20d821101fa34a431a82431f4a266232ec3050e620b940f48cfb052a092405190c70c6a1bf432e866d220607bc0f68d2b220e09c4888c1930596414e109820494ef1c4431990c68e630b9469246858b9e444c17182eb162119e62e78a7716da0bbc55e42e585ca19e4342873120a60a448588d78a0a70b9433c868503d2340c86390158c5e1c8432281868e6319e40be82e50d0a03d40578d75202a414c2ad85571b2203d42e985810b16142c25e8d85086e106c5c6468582fa1a1439881870c92192c38886fd0c0a18cc30f91112236018a888c001222203e288dc1d3013944467e88dc9083636f2887c14d1f553f4611e809c9f6f084c4bb47318d0a0a4485887311aaa43cc448c6050e2219240c3473183d2343486890d31b3a3edc398468583d2443c3428d091a1a0c3c4484685a21e03048638b630c5e18d40a681510e421bf444886010c3e43cc342830f1fa143ce0f690e7806a018a7e8cc7d17ae355233cc2e503d219e47e8910f21ce34446db80c1218e2d8c317814d02a21c8463f860100ca2f5c01a8d58a1cf19e47e8910f05ca029c1248f9f03da439c10690f30182431c5b18633029a054438888910d160c5c17a82cb18ea2f5c6a650f383d2029c10680a31a12341c13a81930ace347c04e90490c3a41a40ef50e79fa219e488780f50b1a160415981e9015e162487390971a12224413585571a3e41242808aaf0a762ab2873c24920113f4633c81e905ca340c6be80c1218e3f445b1863318e205340a7871119421a2c4bb90e71ae209146d0c2cb05e919e60f482e51b42340c6be81530cf1439e10990e3044e35d488d8d48a1b7417c33b46799fa231c40f48d0305ca029c0c08fc10c960bb416586fd1ae219e4108820d21c6066c1098d751a9207c412f4fd183d2340c17280a702a206047e0864b05961bf46b88613041a084c018807e9f8303047e04da183d2174c14a8fd1029a05b46d08181062e192c87186fd21e6367a7e8c295212a03d405180a721ce00bc018803518fe356404a8bd704263f447f342e581ea0c14172829105fe436c14a8da1212a439c018803518fe35645eb8fe721ef07bc11e90f19ffe01aa873c1e91a22030405780a70b9e019430087210bca003418d83991bde0c846f65095814e06240c990949b4305340c186490e2218142e981e902da053414882ff052a344407a817f09260194035803503de36847f350db860a0b9414882ff03d2340c6be80c105c60bac6bc90db029a3f0286dc1e91a06174c40d814f19422c7482ac11f09810b9618281e901460b944488d03218e18bc31a87210dfa1834300861f013a41546a4803500c607c46ba8d7904e2439c10990db18e1415605180a720aa018c017803118e22f5c04a8d75044e420a82ac1e91a060c1405182511aea2f5c1388c71042636ce01890da912307a405780a3014e174c2e785d11122443c8788d09212e36cc67f90d104ee159c68f905512d136ce0f480af03da062c7cf8db304961b6468f865f21ed43c68878891218e18bc31a87210dfa180430f90f118f21a1401881ed00c5443e0f7823d1f3d43c686386350dfa197431787210c0202bc65f90f11f3e018c1258003006a42dc87bc1db21eb13a42ad50f1814607b413b8fef0496159c85b50db82a201fa85bcdaf21a235b265fd0c70c6a1bf487948919122431c31786350e421bf4300861f0cba32fc0f781ed0d0a438c85987311a991a163988d5085cb0c1417285d303d205b444890c70c5e1c8430086350dfa197465f81ed03de18cc388863f018205343428139026e119c6d08d511b9207e40be90d89b43438c8598d691a9a05f48788d58997f02bc7cf8063047a090c1258003006a35440ed90e309d2156c6d7489183d222447cf823d048634248718d06912307a40f781ed11211a160a686850dfa192c0c146858c0e1a140324891a16e3422342c65d0c3e174c0f4816d015e029c2e780370d0a0e541d38093041a3684398c24301391a1601a80031ac61cc40f786848e6302bc7cf81db0492092c2748def0ab6388a342d0b31b810b962e981e902da053405780a70b9e340c06090c70c5e18d431987210dfa1c44300861f0c7e04dc09c82e51b120e541d38d81070300dc03242e588ce36440be8d7d05ca02720f4c0a70b9e05d40bb838103d21cc43428d7d1b22349488b91111ae242441088213004e05240a68891061635d488790e30dfa31c4309807e9123445c0c08b630c96436c37e8ca10c26422c03f8c708d0b32fc86b873103d205dc0ba8f910d0a367c87b809d0c3a43d43888001112143de86b85d30b02162c25e84371b46106c5ee82f115f143d60f490d71a5205d46cf87310146029c2e786190c3a1c84388860d0c8a18cc07b90f701760c1418581491b32053413890f5042601fa342c73103d205d43428001211a404e07b82451fb51a1665f873103d205d405780ab014e173c3428149004e00a405d839901ee18d437e861f0d46027412281e51bde13a48098dec8d0b05d43429121029a027430c90f50e42)))) (q (q (ReplayFast.packedGroup 6 0x7a46a2809d0c3a33ec69483170e220b2c5658ac50d4214844494b81806a235e0f88062917f0b9412b81fb060e34ca449c0af014e173c2a18d3d073234e418d836a8d17106c82b425b85ca435c6cf80af014e173c01a818d001a081c18d85212135095e17290d7015e029c2e785d12246155c0fd83171f92095c12d868b061609746fb8d9f1ba222fc0158199073208cc6f78521112522fe17281e91a2202ac0f1829105464024670468ba2460b94057855703f60c5c12b825b21ae3f240f485d1117e235c68f8daf223608cc0cc82e521ae07a48758d1f0156078c6f2829105460bd467b8a770d15235e17280af0156029c2e78f8d03e2235c0f190f9213200ac0cc852121d9235e0f4809d0c3e1bf434686190e4219142e7829105f20bd429d843516d204cc0c048bf83d20b94688809d208e3e3212dc0af0aae096c12c88bf11ae37da45fc25904b622fc12c825b015e155c0f482e521ae235c875425785ca02bc891855703f60c5c86b81e90b9e449412b8b8516d62b1c5c081ff1b5e341c6cf85dd026a04cc1778dab02f62d8c66b4257a1ae0c2c12b8fd91b3d449617290d7015e448c2ab81fb1f921ab418581e91a220b947c5809d208f07c430e8d59208e1c444da8ce10c660a4486351238ba2441c2b5511d9bea05ec670511b86160b2c49d51138a060712823d0471ab1441e83e82e4a08f374415189b49f93448411f8d9e8613341c0c9910285cb0b942fa83089b673d246844309815e0c24606c55716f715741e34b6d85962c12172c30905ca05e45b68249047a3d246db4b6d86120b940bc8d7d047e3d246ba430985ca05e4184865d8cba092c1268d7c8cbb36541248df686130b940bc865d014e0c246ca8d451bee389c04e86190e4218045b68daf0422066c8798d6c96db07a468f809d0c361c8c334863d015e028c05385cf0596064c10282131f0e04ec2338e1d14e73f3c1ca430985ca05e432e81e9061236446fa8d1d16da36ac1658b6d1b56064c05780a70b9e027430d861d0e461c4433486a10416148470c83991c220c6c5394b6d814e08440c4819b1ad207b488184ef1c210c2617281790b9e303418b83091b66027430e87110d423f245bd8d251afa36246ba85dd16d92dee8238b7b03de07b46a8504782f20c5c05385cf0312062c84a82111aa217746948da516db0c2c2338b6c96f7027430e87110cb605e418b910303ae13bc1488ded0bba411c5bd8d3d08ce1a12823c5dd16f60c2c823868496f7173c5b68b7b208f119c6e04db385ca05e418b81e9014e340c6888cfb1a12341c0f7830b042206245bd430985ca05e4606831703d20c246818d1119f634240c981ef06162dea606c1e9015e029c2e78db3212e340c8238969013a0e6430e9049181a3452823c1e9014e0844868818919fe07b482391029b67027430c87210c020c246d98d2521e6441a6d9c09d0c3a1c4435083091f92187c37e86d70c321c8430682e502f2029c88985dd0932119c6d2820d21c6084c6d98c86a227029c6cf820d21c6084c6d98c7ea2030b0c5884fe78b9e367c6d285dd08ce2fe27e4c0af014e173c1cc802b063608446b88da314e713bc1b5430985ca029c2e780af02f2027430f86fd0d1a0c241ca839b1f910c262e78a7306123f9c6f743098bba0b2c18482f694e7173c6998d3d059614842338b0a85cb0b940f48cc70cba33cc05380af0b9e29cc66b821100560e64675846719a6066c66781ed0ba612f447c4a7385ca334c39880af048629cc67b855b09d24404881cf9703b144060f78f4919b129ce1728cd30486197467981e9198e173c5398ceb1fcf119c29082c7161529ce05780a70b9e0e64674831b09de408232ec2e503d216342c0817d02f60acc6708cc719a619740f781ed19b2333c8688cd705963d2467b8fe703aa29cc2a18a6e9fcf0b940bd8cd30cba07bc66c8f4903d2331c0be8ce103da333c8688cd705963f9c87fc5890b0214045924fe782f60b94669865d03de33647a48cf702fa33840f68ccf21a2335c12480af014e173c2908ceb013a0e6430e8ce9181b0c6c3888c0c9f4b16242c085008cbb0b940bd8cd30e6205f46708249015e19740ec84e90ab633dc2778ce88e63029c0c481930422335a32ec17b05ca334c0be8ce10c6f09247cb42e585ca1cc431b865d052a09247d28f9e8cbf197c0ee4fa583d233ec0f681ef052a0924695910705961a3e34782f48cbb0b9432e8d329e9302bc8704b7b8496027430c861d0e421c44339865b04ca07642ae853909d22dea65fc23d015e156c2ab84e90aba076432fcf4904c9197617288df1a8618dc39881e9015e33ec32e865f197e08f4121824b1a5634a46a28f3d04d6155a65fc0af014e34bc1878d2b197e35142ad855709d2157413286770e22196c0ec901721fd32fe69590710bce34a232ec1e919f607bc0f68d2f1a56441c65f90b08c6f0b940f4865d11be18dc67d48df82fa34ca31bc65d060a1cc4172863703de07b446f82ff1a56441c65fc291197d237e05190951b6e356413890d12202084c6cf82431ff118de07a82e50cba350c1828731015e029c2e985cf0b1a16042e8865f056618dc7d2823d04863f9c6cf821121c600ac63f8399076637bc1cf846711bd3e9684a80af013a1874388865b03b213a42ad8df709de37b2386c7250e1a15d231bd0951f4a) (ReplayFast.packedGroup 6 0x3f046f7830306020a441828b631a79006623385cf05963efc00e8019003e02b41089098a26b04d489a90811bea41fc6f0506da28a36ac121906ca28b0df409685d30ba241c46e490e319160ecc0b6839f0f5542061658dab00ee3fc489382111b2238640c4819b049235a401a809d0c361c8c2f490811c2144d6233805d1f7e44d42e88467225e01e42e783bb072a174c1cc8325076e0e6c02e812f0aae02c42ad808b0a1644ee0998fcb040220f289ac05d025e174c2e785d1225e01e41dd8395224e0e646cf832520fe0edc0588ff5816a3fd2897cdef20fe376a893c077042200ac2e783bb07313efe165877f88ce04bc2e985cf0ba21dfc172cda500ee3fc4172477f80f20eec1ca8399073600ac19283b71f9608fc0588211016a3662172c2111b12066c1248d6304b702740f680350c3a086e82f806683d3389c20d8cf6825f07a4097821b1a29095e165813c8437086c7df825b05ca04bc10d817d1ff6095c04e861b0e4619a43bf5119800a0192883cfa11b39433e86b8d9c8eff37b4165877ea0a7188c04e50478596148416f82089f8333cc2338cea9f7f05ec0be812f05ca435c69c8fbf1f813fee88c90d71b453f066748da31bda030486749778e2217b246fd11522991dfe0a68d39029e054465b8c8517ae25dc8298d5e84b70b9486b812f1b45086e10d825705ca07a40bf8fa1025e375a10dc2e5025e435c6d181791bda0b2c122809d0436186c391863d0cd2441c09b8007040a084c708809d0c3e1bf4346812f04ae028c70a85dd226a0bda10dc2e521ae04bc6d18179220e38446f682cb1c2a177469c85d3029e2c7425d8119022632b2097c1e905ca435c883812f1a3e341c8938247013904be10d910705ca435c2e7812f04b62c2c3bf817d1b3e37dc89d85211bdd1dfe2e7812f04b62c2c5888ffb220e07a40bf82030a8614ec5848b0d0a162b4a12dc12f1ff6086c12d877f02fa237c7e08ce08eff3fec88381e905ca435c0bf82030efe0274123914b0182335a3bfd14504b73fec883813104b605f48a5877e825f04bc7fd821b220e07a417290d72292411c04e914f0b9e16042c5843702fe44bc10150479ff6086c12b82e50c361c8c31e81390182411c6705149825e3fec10d910705ca435c09a9149013a452c8a7c17d229b367c1238df6a2970b9486b81e9015e029c2e7817f0406091c66b8dab0836119c07c8da50c6a0e6437e831b0d460da28a4c21b0c321c8432291450306237a8a2c61d0e2218cc30c87210c8a3fec12b82e503d205fc7d08d2f228a06047f490c6a28b3fec17280af0156029c2e78cf308ce448c6754ffb8436441c17290d701ea05e488e8d9f1bee091c04e861b0e461aac89d8ffb1bdd44ee17290d70436441c6fb8d9f048e027405780ab014e173c891412f826604bc12d817d220e096c101817905ca435c2e785810b1610dc3bf912f848e335c6d5841b179e151c5e9477f84b605e412b82e51f42027430e87110c66337407c841b1bc1096e0a6821b220e095c17290d71b3e37dc6998247029e054404e8cb118fe186c5eb89770e46356410985e90cd2096a10dd10705ca435c88a809d0436449a24ec5cf093a2c4409e80c10efd127687582cb19ae36ac2ee841b0939449e88382e5015e02ac05385cf225e448e891839884370b9486b9107222a027430f86fd0dae187438886330c321c84322821b227636bc6949145224e36ac8a3c5dd093144ee10d82e521ae441c88a809d0c361c8c334863d059644ec09b514584360b9486b9107222a027430e87110c66186439086b10c8a02bc05385cf1a52449c6d584671b4a0f048a1c39b072944f6694814f1949086e10d82e521ae441c88a809d0c361c8c334863d227a0b2c09e913b8012001c1028213227544f60a682e521ae441c88a809d0c321c8430082571a52054463a8bd71a9a3ede01a80648437053417290d7220e445404e861f0dfa1a3430d87230cd2095c1278133227a086c8a18003006a32746a68c6d1f6e08128a1c2e521ae441c88a8726a2830e6c1e05053831a414a10dc1511a52348c0c6821b040944fe05780a3014e173c1ca8097190e119c645513d829a0b9486b911503d2028c055819917ae07940f189130522014c17a830504ee140c0e4513b85ca435c8839115013a187c37e868d0c3a1c443508257014602ac89cc36b09d244de0f3827105220c1417a5135860a09c2899c01503c944c620d8ceaa25f0b9486b81e9225b425c895c9691a3d44a6290838ca24f07a417290d71a0e05ec66b90c71f820b8c0c051258b9e17742338862a22b091488a51238c3a1c44350831b005640641b550f98702344a876c29103c5426e2e786b50d761c4434886a10c460dac04e831b0642091484cc3991b4941f67d08de0a08f3e8466e48bfa0be1ad212bc2e504ae22fc6db907d03f5402620d80f91fb33d141b74b858a42082c104800705be04da4dac24505960024005813d070a082a45fc2e521ae095c6cc8245013a187c37e868d0c3a1c4431981e904ae342417290d71b320b2c05780ab014e174483e8dcd1a5622fc6e4817b19b2030407b8fc1052205340a78151195231e44da823312ed22fe86b8d99048a0b2c2e785dd16220bec23382911b820e6401581e29127106c2ee8b0284af0b9483e825705ca07ec69988bf05ca435c0fd8fc904ae)) (q (ReplayFast.packedGroup 6 0x1bfc8a481fb1b6e37b42a5ca730abe45742a551498032151c8368aff05ee37dc123809d0c3a1c4435086190e421ac48a4515d960621f603c85cf10f90bde165824503f2027430c861d0e421c4435886a122ba0bdc2ee8b310b9e01e42e8856b166a14e42af8dbd10fb21f41b542f7848a027430f86fd0d1a187438886a10c321c8435885d11c2a3734539856b05ee2cd412e88cea2bb027431086d90dfe187c37e868d00be45742ee82fb05ee0a44182915f00be17442a6855d04ee02d44b8823704e5457604e861f0dfa1a3430e87110d42186439086b100be385453982fb05ee0a44182915d22bf13a40f3515d813a187438886a10c321c8435880790b9e0dac1e3831b0aba0e64052827695ff151c00c8aff1bee091c2c0906d0b12140404e86190c3a1c8438886b122ba457c8b08df722ca13bc1638b2aa2cb35f48b1c6931af145863508a72a2bf37dc6f68d850bce36f28aec0190a8e2bfc6fb8247013a187438886a10c321c84358906d2293174c8ae82c7229145760978a7322b737b48acc301061e375a8a8c12f1afa45441804fed85220c0a57fc01920da151c165824515fe027430c87210d623fb28abc325016a0eda7f6c5dd0b0216242808b2b16622c0e29c83c695ff365412285810b12140404e86190c3a187c39087110dfa1ac4350868d1c2a29cc57f408b81160e6257fcb2b05f607544674a7380f2173c24a836910fb0f0418d839b072d151e00c812f0b02162c5398df710fa435c6d18d9f06060c0414882a9060a335c21b8d290182106c5b1905702662bfc2a38b0290fb3fb400c8a731bee41b4097887d0cba090412583011aea45461878d7890fb173c03c821100560e5c1cd819b041a084c2c085890a02027430c87210c1a1ac48aa9151074e438c049887d078a41fe29d853d205e04cc43a4df7840637da7f6ca73003236bc6b88d9f04963fb4319812f06060a443e48cd720fe367243ec5d30ba20edc2b5809310fa04cc5988b2b0a722cd2703cd951b9a381c0f78fcf806e019a539d06d00323f3c86b911500f2173c8a680a514e5453686b9115013a187c37e868d0c321c843588daf0bba174416191530ad645346cc5153a1ae445417b830515be09dc285805f00f2173c0f381e5052200ac17c8397060a0e6c13b913b8aba0f0a7e7c01905c219742c085cf20da162428080790ba2027430c87210c1a3f3c2ee913b041a0844109802b03360e5c1cd915302662cc45958539166a15ac871915122ab00c404151538736084c04e86190e4218342c085890a021744042915121c6024c2b5887d90fa21ec29c8876a2a331c46428c6d229f13bc0f69024a277177400c85810b1214046d18d7109de0b0c5954fcf80f2173c6d7821100563f3c1cb51359c3a16242c091348bcf07bc2f351358a02413c595506d88ce006470e812f20da3694123809d0c36187430f87230e221bf433486330cb61a3489d914f1bde0c0c1489134a29f387416585dd229545362af8b34a297174c8a4c4bd163944ee123812f1b1244ec6f7830306020a4404d513b9b12064c12382cb0bba081416b82f6a0db01dc7f882111b1206240cd824b1ac607b48279102813726640f78ddb061e370200cc5cf0136006403c83bb072a0e64708839b063640d62ab855b0aba13a41e18f2f06d5006604d8019206a36ac2ad84e901363864097906d1bea0c0c89d8e11225f0c841b5506d8ab613a4122809d0c36187439187110c7a19a435089b506d6384281ac5570aba026c09780771fe208341088d91042600740cd80b11ad209b40f68dc9047a3e2a00cc09b1c3202a40528e11064244bc6fa906d003236aa7dfc72109d219cc7df8552803304bc180830301363864190801922760dac27485530aba40d411d8dc9228b0c3c6f05035813a186430d87210e461ac43349034a2770a4435086a30e221bf430e8635013a090c6c891358552431c7e0506d825e0c0c1488ff1042236440c4819b1ad207b401a80670c021c842f2800d026241b2897c09b1c220c8405280a90032096c6d58245013a186430d861d0e421c8c38886b10cd21a841b584e90aa6157481ac3c307360e0c1ce839f0412380c64582132069096e7f882111b22066c124825b1ad1420610b8204a0331c84851409b8032174c04d85570ab612f42858ad48eff09bc1878f7c8137006404d84670ba616042c583bb1c1244bc21b8fc1083612f457c409b8b9e1dfc12290810efe091480c846700323f04060809d0c32186c30e87210e461c44358863d0cd21a8409b8c0d015202b40528e091f02026c102477f88ce173c172877f00f20eec00f8398a237321c11a90998432446a80cc05d0032173c3bf82452032420603c83bb14e5406604e86190e421ac46068467013a187438886a10c361c8c334863d0c321c84358860100ba02a40528e091f02081404d8137201300040324f818312002c0c9836b2032362204dc14d0ba617441098f81012a026c02883b09f03321c03e83c0826b053405280a9029e054465d8f81190d00660998135226a0064679812f210237d4181830105220c145b18d429f7f1574132408b803e02c200cc5d1003201e42e783bb072a174c1cc8325076e007c1cd9127226a04d409785570ab602c4274808b0a1644ec7df4955842a25527dfcda32012335a00cc01908ce44d409a8133025e) (q (ReplayFast.packedGroup 6 0xee4097809d0c3a1c44350865b22a2064c277912f03be3fb46f7413180320ef409a8131205e435c0fd8d9ea05f00641de8131026a37dc1dc80a9204e08341098b80964f40bc5934b81a20e2e046e08d8903de416a883c241049635d2813c0611b3235c40f784ef204d04c609a813121ae441c6cf4131826a00641de8df7077202a409785890b02140489c916115ca04c48718d7104960dfa572c5d30ba201ec1cf83b315c945866d2904f1bde0834817830104d62c9a572cae715d2150c5725139826a04bc0999161227204c48718d9f06020c3c6ce4131826a00641de8df7077231d40988c70a2c304d400c83bd1bee0ee46d28d890263092c098513980623e061cf8f398102183e30787230d660f02636c295181b14845374b8580be02c257fcdaf21c6323a392c63d0cd21c9209ac5cf003204d41dc8079072a0e6c57f82451f95224603c85cf07320c9400f83950ba202c405a8f388ef70c2c56244f1912201aa09acaff048a027430d87230c7a19a409a84f10e4a3822278c135003213c470a907b1c1200642788aff048a027430d87230cd2186439086b1059636140c9820b070638543bd88cf22761542467c4e9220607bc6de477b89e2438470a44f1877a385209acaff048a027430e87110d42186c39182cb003204bc2e78135096a10341b486690c7a00240058137042f0b7c102413595fe091404e861b0e4618f433484f10e4a04d402f861d0e221a841658f81040a084c3bd82171b811dee052805f013a187c37e868d0c3a1c4435086190e42180488c9138826b13c429b8aff048a027430e87110cb61a8430d87230cd218f4165812f0b12160428087251b1244d482781932206077c817877b0efa08140f782eb164e084c6e08ac304de34f41b58135001204da392c2cb048a2e12278c01909e2459470e86f3877a41ea278cc0d15fe091404e861d0e22196c30d87230cd20b2c00c849318da36246e0819303de082c80b84cb0a4a13c437987250e56177c4674c0d95fe091404e86190e421ac400c916122ca38741de8c0ca2cb017c57f8245013a187438886a10c361c8c334863d0c321c8435882cb003204bc2e789b5225e0f041b484e907360e0c1cf840d22661e0410484b5042602941de8099191d458600c8c6d060e3872636caff048a027430e87110d42186c39186690c7a186439086b1059600644da812f0b9e0f041b48383081a082c25a8193077a365257fc01918da2bfa7bfc30b103931b62e783b900f20e6401582110b9e0ee403c839906360e541cd8da31e6231b257fcaff049a006404e86190c3a187c39087110dfa1ac4350868d1efe435c6d28da31fe3435c1908c6d1fe236648afc55f078d31b609785cf18d93fc602f824d014a44bc27481e7078e0a442ae853d04ee0c1417c4f7f95fe09348a481311fe23614126809d00ee186439086730c0236f40f78f7f0426083c0cd90f31abd3dfe1268f7e9fe3093404e861d0e22196c30c87210c022e046c4904f1b8207bc0ec800300c52e0604e837f170235d2636c4b5081a0da25c0c0770c321c84300821103362e046a4437f813a187438886a11fe104c603b809d21a2438c1068211042606240988e090c361c8c2f486190e4218346af8c85006a0dfa098c09d0c361c8c2f486190e421834636803522ba362463883210261457627781ed220531b630d87230bd21864390860d1ac631b41908031026304c403f5149849a027430e87110d4236946b88da31fe313bc8974aff80322bfc6d780771fe23654170865d013a18643908601228a373480ec1ef00ee019c0188035191e40746b651458c321c843008daf00ee3fc46ca90f3216d2bfe1de907b060e41b457f4f9f83de0a547cf506d847e09246ba4aff860e0ef404e861d0e221a8432d8aff1c0743d459acd851b4636f403b821103de06240ec4aff8b9e04bc1de84b5081a0b942a3c32106d10c1e1de90e085ef030414a90568033006417b83071c22151c17d8df514e7389c57f8247032629cc277906d22050bee1658e27048e384404e86190c3a1c8438886010d42451417d8dc91c0617442af856b166a150c5964e03813a187438886a10c361c8c334902506d607c4005831d1ad20814701819909ca015c10981c685f7389c7088247013a186439086010c3a1c44350914500be187c37e868d0c361c8c33486b122920dac27481e503ce0624148820b0a860bea8a4c24700f2173c18d800b07320e5c10580a50736454c29d83c2a28b389c7088d9120fb13bc823d11906d5151e00c82f71c4e0c1c6d58547208e37d2836c1ef1b91411e03c825a9f33364471385890b02384428085e789de2c92183c01905ee38641838df50bce2bfe6c8907d03f5179e00c82f71c4e151c6d58a730bce3722539c12f228a0c022a3c12f00ee3fc46c882110606092c0c4819b052235a40f68f98860f006417b8e27049a027430d87230c7a19a418390d71b56148416590470416001c09b430780320bdc713824d013a186c39186691b220c1c6d585210596064c105430785ee364400c8e27049a02742a38dc903de157c126809d0c321c84339830704c9151e03b861b0e4617a430c87210c1a0bdc871820d0422322c109818900620dfe8aa807f06fe04c6098800c85ef151c00c906d15fe0bdc6fb8247013a186430e86210e421c4436c86b10d42) (ReplayFast.packedGroup 6 0x2fbc29d82029317262c09a812f22b1262e63e8135040604bc180830f131635e2869c5d30b9e12f45f98bed0a862faa4c5c12f026a0c0c1488301061e0c1412584ef013a262c30c81ed0e4234bc6aa864521a606024c5c98b013931f609a812f06020c3c6eb8135025e0c041878c7d1af14096121899898fb04d41dd812f06020c3c81282430cbe376c190912f025e0c0418780190d3e1c8c3558387073e36748718c7ca04b04bc1818291013a186430e87210e221ac4350865b0f260dac00581de8f2713a45bd85528f2337dc6be85cf0b12160427785010f221e4c0584c9d84d608323cdc151224904d63cd8d7d026a006409785cf204a12d4870840d1bee37b42e785890b02127427785010d3a2fe464e8bf4a29314ec89c502580320ef41dc8ded1bee37bc2778321225e26d434f88fb8e461aaa3cdc1350f36438432e88fa9bf701dc05848fb8b9e04bc25a840d21c2027430e87110d42127430d87230d5619a431e86190e421ac43008d851c2a0f041cd88fb1c122c0e03c839491f70064581839f225232148718da28f3704d400c83bd0772197404e86190c361c8439186b10d561e6c6c28d891b2a0c848b383c08f37027430d87230d5619a431e86190e4218041de83b900321e6c7048dfb16060e1a3cdc09d0c361c8c31e86190e42180400c9171013a187438886a1228a452427790d1204a44bc0f68d62826b04d46f688fb026a006409790e10f3545c6165916da01204f23cdc5cf0b1216047088e150a0217745fc8b1117fa1e6c29c82cb17fe44446d1515d813a1864390860100ce000c881511180ee0834880c26d016123ee09a88fb1bd926d689483871b3e0e7c8718c7e91f704d400c89b511f5357e2ee910091f700642e78e111b0a38542ee8b110596368c8688d5f03da23ea4dac0a9077638246c28249013a186430d87210e46183431e86690d5637ec1c38005136a368c871820d190a084c0414dfb84920294054839b073a0e7c6fd8c8521c601446d1911101312c0e00289b500ce368c0f690d11abd04d600c85cf0b12160409a90e10cba14045818d7d22ba37da581c13521c21974581809ca2cf44a41cf90439ae2438c6384b03a1c2187438886a10c361c8c35586190e421ac430080190b9e45845818079072a0e641cd831b0786410c1b54b03803244641b5904f16060e328b0c5d3097a00642e78b6d228912761b4836f06360c848a8904f1c3904d600c85cf0b12160409a8d7d093a37dc32e850122bb13bc04e8bf917ea186464ec53b22c1127600c83bb1bde0c84172865f225d0b9634f86a10e461c44355861d070e02741cf824303d331fc8718d9e826b093c172865d013a186430d87210e46180431e9167081a07a40568019025a04bc2e9858d0b0204d408682ad022201940b58035193907a604e861f0dfa1b5c30d87230c7a02a400c812d093a07a412d90d10422106c667818922ba334a5d4c61b0c3a1c8c388863d0d4204c41b442e5877600642e985cf0ba212f48b6809d048a09241728d7121c60ecc638839f175145b61dd861b0c3a1c8c388863d0d4204c41b5865f89d243ba1c7c0ad0b1a160409a810d02320ab209ac0a9004e02ec0658211027a04e4165913c826300640048321027a0b2c1724019826a04c400c85cf025e12d41c7865f20f637dc86b840d22da0c0c14882a9210b368c67482472109197e1c78019025e04c409a865f1bee45b48b7890b8ba215ac2c485811b0a36f428081ef0abe242a8b7c5cf096212d42e9858d0b020c0418184c1061e109c158516d871e04d46f6516b813a3f1407c465f871e04c4870865f1b7a08f46c2465f826a04c4870838f1bda04bc18083030aae156c18282910aba13a46de8d8503de197a8b4c09d22cf186430e87210e221804350879f80ca00141b4438f8f3e173c00c812f026212d42068135071e435c7f68df703f6367c6db824722cb157c796438f8f3e173c00c812f026212d420681351fda37dc883809d205e0e3a48ac2a906051e7e48a812f0b9e006409884b11122435c25a840d026a3fb46fb879f1bde3694181824705220aa48428cea8f3f04d409880190b9e04bc25a840d122a3fb46fb832106d21a7435087210e221ac430e83c707820e7c1c1879f0139456e22284c08f3f435c123854118ea1e7c05a8b849fdb155c2ad855d09d23fb28a8c5cf182f01e41cc4915826200642e7812f096a103409a90e11bee305c1c789149fdb0dbc797cf2f078d0e3e2e786190c3a1c8438886b10d420f041b4836f07360c6c1c7904e982f04d409890e11bee173c00c812f096a103419083690d421c4430e8915813a092c8a84131826a00642c485810ba20ef46fb81311bda305c6de856b03f6157c6c2850103de242e485890f0a86245260bc12f026a456c098c13500320ef46fb83b90ba204c47f6856b182e07ec6f78db70a42157c1638b2c982f00641de85d11fda15ac09a8df70262091c1dc85890b02140460b902f0139416e5938b310a7a2cb260bcdc11b12413c0f78c16a05f187438886a10c321c84358912f09de457c6ba4fed826a00641dc8fed205e37bc7d08ddaa05f40bc09a8019077a37dc0988247014a1484598905b164a14f479651618e4244e635883c6a0b72b64274912f0a161a7c13a8723042619a4104502f858e04c27f6c13500320ef46fb8131048e))))) (q (q (q (ReplayFast.packedGroup 6 0x26c86b80fd03f617442b5844511be027430c861b0c3a1c8439187110c0218f433486a1071e0b1c34ec0190b9e04f45868001000e019c12c8204888b173c86c8dcd16162c4429d8b0c871f17442b585cf1b3e36646d7855f17fe2fec2ee85431b5644bc1dc8da481fb0eec1de809b21ae04d400c812f0b9e16042c5838f06060a4414f82a9086e111407e823b0cee2f3c1008af681fb027430e87110d4218cc07e8de105f644c233bcdc908363362222cdab1b4a335c19087c9083618e43538368871f0eec09a84450776026c86b81351b3e366411f838e84b7173c5ff8bfb0a862fda04dc1350136099c097809d04b61874388865b0cee0c0c711829120de458a33bc1350136099c12d81f9013a16042c485010ba215ac00c86770f261a746c88d7d1b2a0ee4165902f209e2c9a3c9c5810b1214042e78d7521b237342778b088cef07e409a8267003219dc34e8d7d042e365234ec09d0c361c8c31e86190e42180400c812d03de457403384ef000237dc875813c8cef36dc10b8dcc84cf19748838e2284b7174409a80a90136099c1068211033608e4109802b013a186439086010d62096c33b8b81203a365233bc5cf072e0e6c1d383c30abe381a133d0271b5d096e6ba8d51229e373204dc3bd026a04bc12d83030522026c6c88dc903de08f404e906b0f29026e09a826703f2026c302d083048635d204dc267025e096c181829106020eec04e861d0e22196c17d809b1b110bee04e861d0e221a8430c87210d621e4c8974267825e096c1808305077602a409a82fb042208340c4819b04261e5446c823d1b12352401a81f100ce180430287210e221a7433b912f04ce13a484948d9826a35d46e08d51064200d40f680670c021c8434e85e506d2003420d840f017e33646e2811319511e56054812f06020c1417d820d04260eec04e861d0e221a8432d879520ee3e3427481ef225e36223cac12f06060a440548d751aa207b480542fb9b3235c411e81ef013a45747df861884b70ef405481350032173c17d8d911b9237d40f7825b1b560b2c46242fb877602a409a879505f608440cd88911afa36dc6ac823d03de400a448c13520da0e3a3cac3bb026a1116890838f99e6027217dc3bb026a00640978d991b3e08fc04e861b17521c8c206841b081e18f466b8257871e36a210bc5cf059617745884135842e04d486b812f0b9e095c18182910552111417d907b04061e5425a840d21091e566d58c7d0e9b091c7ed444584ae04d409783030552085c00c85cf0b02162c86782fb0e9a080c5398247096a12c404e84330c3211143908b9122922e523a6cfa12266378217dc257219e04d4097830305520a441808fa105c2085c86b80190ba6173c24989b5097a37dc89285570efe09ac3ca81ff0e99095e10b813504ae0bec83d8ded21ae006409785cf1c2212c470a88911b460b2c58585211c110bee09a82571ff6027446c8bcd1bd9095e10b813521ae006409785cf2246438446f809d0c361c8c35582571b3e37dc6fa9129096222446f742578c3a1c44350861b0e461aac31e813521ae006409785cf05f612d4258840d11220da47f8800904ad0bee00c8e271b560bec8948e18a26704bc2e784b5081a3fb2891c217026a435c02f80190b9e236446f809d0c361c8c3558bcd1b3e37dc8948def00f2448a5e6c61f0dfa1b5c2498019228e458246cd0e1042f04d410b8fa111b2375a4dacd9d048e027430e87110c66431c66e48d9842e04d4097830305520c041828fa121ae00645e6820311b226d41dc90cf048e027430c861b0e421c8c32286ab2252061c69e5129864244a207ec36900120c8407e8ceaa19f04d47d090ce936b29cc6d548d9803216042c58493136a10dc123809d0c3a1c4435088d90b9e45625e6c217026a3e841de8de1042e04d4097830305520ef42e984bd21ae00642e789b5179a0274892820117d944962e78b04979b0eec10b8135025e0c0c154861d0e2218cc5e68ceb0182357e20d80f8979b187438886a10c361c8c3558217026a04bc18182a906020294054805f00320c848978369070e13a420d839b073e154c8998c6504d602624dac58b0b0210dc2e984bd0b9e335c20d8bcc842f26d46f6813521ae085c4da80190b9e38546af8da305962c2c2908e11077238226afc5cf1abd26d609a90d7042e237c00c809d224a186c39186ab228a37d46fb83b91bde0c844da5145826a435c10b88df013a187c37e868d0c3a1c44350861b0e4619a431e9125014a017c00c9145059604f4004800706d608142748213226d451686b8dab07723fc630f86fd0d1a187438886a10c321c8435890d7228a3fc46d25125842e04d400c812f013a187438886a1229a37dc8b391251ba1459e24985cf0b02162c21b8ce1083645665e7836f0a862f4a8a6c09d0c361c8c31e86190e42180424983bf014a00648b8914d0269449602f82a303c6079c01384e9021a10341b74217826a435c00c91251bda368c1658245013a186c391863d0cd204ec09e8007042d0bc62e984bd05e144961dd83bd026a435c00c85d3097a33cc04e82f18b9e2c145f98bed04020bc46cf4cf38c321c843588793026131f68638cf28263187438886a10c361c8c31e912f06d604c46f7498b8a42367209ac98b026a04bc18080190ba6173c8b784bd17e62fb43c7877f0aae) (ReplayFast.packedGroup 6 0x233a5c8c44908652e061c2865d0aa2006409785cf170201e41cc802906363e1468f904920412e061c2865d0aa204bc33c8b358032347c681837f1a2d19e62e985cf0cf12c4600c912c936b335c5b18d288aa302b40548385025e173c2a889b521ae445431a8f910296009c05d8ce915ef0274539c1e30c3a0a4482c49b58aa20e1432e80a9025e173c31a8f91029602ec6c2879719d125a600c9097119e027430e87110c66242c2908d8910fa33aa485ccf710fa3652467cd7119ae0a5404e8fc520cd18d600c8d148aa302b40548385025e173c31a814b004e0334108911500ce07942748551077204f4448ccbb0d3b00cc3934551870a18d403380ad0b9e02a4097814b004e079427483bf0152173c09786350296009c10891150aa1019e05485cf025e052c013821101763e4434e83b900cd1f262908cd680cf445400c90970f92195c04e861d0e2218cc03384ef19ee21f614a80f68f9304f46c4879719d51a7605485cf025e052c013821100520efc1cb839b0d391e5e14a90068d3b44547e546579b5e13bc6b84635814a006484b8d1f049a18d486b8d0712d20ee468e809d0bba186430f87210dfa1ac434682c122a518d600c8d1f049a425c68184ef0cae25a41dc86348caf006486890e319fe319c0f686568c6b006468f8d0309de09341df8551813a186430e87210e221ac4350887c870b006409785d30b9e0e1468880751f76052c00d80cd071e00648528d11211a0eec1de8def1bea37b41908796870b43841c28019015a02a409785cf0d3a34541228f910296027467480bb0c3a1c4431980f712160a546c2438580320ef41dd80a9070a04bc2e785810b1618d42a88d171c3209147c8814b19d610dc05d841b17a62bdc17790568c6b224486b83bd015a02a409785cf0f923e440a5802701760794274912f027a1a8c12286fd1b56335c31a8d5e8f93224486b80191a0e09143e4489180320ef41dd80a9025e173c4678d891a2e38641248890919f02a409785cf119e052c01382110f9209144ccc2491ae1233e00c8d0304921f2632f813c870b006409785d30b9e0e1468880751f76052c00d80cd071e00648528d11211a425c1dd83bd1bde37d43e48dec8cf301d47dd814b003603341c7c8cf01610e1687083bd077602b40548679048a027430e87110c660e141c7890b803204bc2e78d151f22052c6748027017643b407b438f803204bc2e7838f1a2e38647c8814b19d602ec6af43858cf2091404e861b0e4617a41dd80a911b2006484b812f0b9e34546c28e090296064c1c280bb019a00340198cb691b300641de83bb015204bc2e7838f1a2e38646c488919f22052c67580bb0d170a543454679803204bc2e985cf0cf2435c68380751f76052c0668891170a233e05a8170912300646838f9119ae173c03a812f029603346528033212e0eec1de85511b561a743e4c3850f2f106c3cac06506d21e4e7e68600893b006409785cf1a22367c03a849c8cf3438405483bb0cf21a742a88249071d1a7600c812f0b9e345424e8da28cf3006409785cf1a0612746b84551803204bc2e78d171b4a1276806814a871f006484b8383027a027427486190aa61c842ae90a2827b17fc89741359afa37dc2e785890b0214046f684ef17e903267ee869e818f0c2c55e409b8d0a19e2033d05d1b2900660338135013600640fd890b1c4500660638067019237b486b81350ba2026c2b580670032173c70a8da30abe0b2c58640c9818e04d42e8809b0ad6019c00c80c88263173c2af85dd17fd03262c485811c2a14042a840c7826a019c6de409b80ce04bc04d8303018e0a7c6eb40c7826a36f40978303052236140f7823d20e202748358da28137019c09a80190136031c86b8fc91bda368c04e82cb0c361c8c31e8669027a001c84040c780ce37b4033809b0a6e04d400c85cf047e027430d87230c7a04c41658b0b162204f400380c9018e0e3c58484cb0b4e13cc222c70d0dd50e3e4678d84826304d4033809b047e027430e87110cb6380c09a8019015236146f6824903de027430c861d0e421c44339865b026213a42a9855d1f1609941098685041a0a444cc8da28263361480b8b34813704d46de4067826a00642e785890b021744033856b013607ec71185010aa2096c6ba84ef20762fd204dc0670262435c46f8019026a17442b584450136173c04e86190c361c8439186b10d560e3c6fb8d9f0abe44a43cb83c3228637ba1c7c0670262435c46f809d0c361c8c334863d0c321c843588601003204d42e8856b088a0e3c165869c871f457c6d74131826a019c04d80190cba02742c085890a0217442b5812f0b9e186430e87210e221804350849d081a12d4098838f0aa3157c12d438f871e3652098c5810b1214042e78db71aea37346e480fd8bba13bc5fc4067813600642e7853700ce0b842ab855b0a1614245ca8f211725019e04d907b026a019c890809d0c32186c39087230c0218f407e8131059635f41c7c1ef00d504c600c916c81fb04d4890809d0c361c8c31e86190e4218040fc801921b245b2033c13501fa019c836823d1af9019e07e809b013a019c89390f50261019e04e861d0e22196c30d87230c7a186439086730c0200646b88d9f03de457403384e90002000c2a8813d03ae1574171826481fb04d46db8d99224e224204dc019026a)) (q (ReplayFast.packedGroup 6 0x3f046c880c10f2d095e2c685810566367c6d28d7119ae0a5466b85cf0b02162c1838da3086e36ac20d8467152104be12b812f0cee18ac2c085890a02127405b85d30cf237bc6be8ded1bee1e442778521164a04cc81588748cf316042c4850100ba173c16586791b12382470e913509de1774593877d1c3209bc25a8ac305d6042453646798ba6173c2a584b1096a109c260454b8596152c2908b310bba3e622a5c5d31c4e119c25e854a8cef44ac21a462b84ae04bc24e862b022a376a315c581025e162412b849d0a0204c43158d7d1bda37dc2778521026a2c94099902d10e918ae1658605014a36546a28193013a186c391863d0cd208141098f87026e02fc0878cc28c0b17ac392454b8b9e2db224ec0190b12160461a8c4518a2317416585210a02179c626412fa1c204c409743998596174c25e846722490e1608b842c861336bc2c485811b46140432b8fe684af095c6d28131013a187438886a11b460c8432b836a84af006461c80b71a0e369402e81310ba6173c0978307016212f46d584670f1d04c60988245048635f2098c9991b3d04be1de809d025e04c412b42fb88ce378212bc0a521c904c62e983bd097a006418a90b5003204c400c82cb022a07f6257912482630454622412f8c3e1bf436b861b0e4618f46cf8da51a0e368c6d58467092e1034207825680cf1bf4315401980ce0064098812f05f607ea097c067003204c4097830305520a44180830521ae01e42e783091f76052c1c28679029a02ec1dd89b5048e080a00cc067026204bc18182a9053e435c1cc8019025e019c181806119290066033812f0602006484b8b111a0e08ec10081fd1a1212742ab877f04d61d2a24eccc70ba616042c583bd1a3a10dc25e911f1a290e660988309070b173c03a812f029602ec0138fbb029a019c18182a900be3ec404e8a7319950c260338131025e0c0c14f80191a19077685f908f061e0ac2098c067025e173c2c6858102620c0418183050522077403a8f911f76052c158814d004e02ec18782110c0a26d20eec067025e0c0400c8d03047a2ac468441318262173c03a812f029602ec7dd814d1f22019c1808303060a0a4404e86190c3a1c8438886450c66060407b8cca826304c400c8d091a0607bc00c8067025e0274838861d1a0e1c4432d904b060504c60338019025e16342c0830106060c3c85082b080cf006403390a51a22173c03a812f029602ec00d8027070a04c46be90d717022bda098c38500ce36dc00c8d110b9e01d4097814b019a32c482886010e4218647e84067870a077403390d717020bec2e78079003204bc0988e151b7a34540a58029072e0e6c31a41318b9e01e409785810b160c240988fbb029600a40668399072e0ee41cd8437093a152c31ac09d0c321c8435886218abe0f0a2a5c69d198512760a68019212e372466c8677195236646e685dd112600cc0ff90cd12f6024c63c4131803204bc2e78cc7013a186430e86210e421c4436c86b10d421bfc098915106360da4206841b096a3472184c0191f22027430c861d0c421c8438886d90c021ac435086ff0262454419290f88263006468f8d090ba20ee42b58d1d0a9604c217dc3bb20f5019e1c2906d0032019c6de8d151b0a3e4445c4067870a077483682fb0b9e01e40978309029600a40338398861341b417d80191a3e3424681904903de0c2400c8d1f2092127468142fb803204bc1dd915100520c947c28d131a12340c01b81ef200107764488e0905f607744488019212e435c70a85211b4507761c282fb1122197431a8f9103ba2e446de41dd85f619741c288910c6a3e442c685810566233c84882130b9e01d4097814b01763eec0a68f91013a186430e87210e2218343008633121621f40ee911700fe31c403182271325077604e861d0e22196c30c87210ce618341098019212e07bc1308f8d0a721a1488181dd0706000c0c582950106333c1138c6490fb336443e8d74919f233c70a489185f60e1400c909712d2435c5ca8b110b9e01d4097814b019a44544489115013a186439086450c02006484b85cf00ea04bc0a580cd1f76053446c85211a8a2ea618581808f931f2467b4b959b8236642908dcc92d30bec32e8968966b19dc82b4969966a01d47c885cf025e052c01380bb042225a224ec077042206242f981d885f70bec83d8385093a18d47c8906d1b7a361445ccf9f19d1127617d907b05f612747c883850b1a160415988b8972336247cf8cea9173173c0978f910b02162c2ad84e91172236e25a8b91096122e683685810b1610dc09e8dc11b1233ac70c81ef08360a5445c449d85f6006468b907b070a006468480191a0607bc1908019212e173c2ad85570a1640d41c188da85f70e1409785cf015202b417d8f910296009c05d80cd04222e0424e8dbd19d232dc04e86190c3a1c8438886010c66414407b90ed1b0912761c280a90b9e04bc17d814b004e02b424e8b9389fa07925c0d1211f92366246ccca50aa300cc032449d870a41b417d8f910b1a160415988d9062e026a17dc0191a12345c68a823f05f50e56390855d22710e1600c8385072a34446fb908d093a091c393449d893a0e561c2812f0ba6173c2e885511702435c33c8b1100f20e541cc915717092e065c08551025e19e431a48cf8b9e01d4097814b01763e4400c90970a42) (q (ReplayFast.packedGroup 6 0x16041568313013504be07e812f20da174c2e7831705ca04ec34ec3bd0d1712c425a863d8892130209dc0b30d0a0b2c0c9809d0c361c8c31e8669040a084c819868b029a04ec09b80c11f811a2e059903e8d0b174c25e85cf1b3234a46d586578616119c5b242e581fa0c5c2e985cf0b1a16042e883b302da0b941de84b1096a130421381fd856607f2172c5d30b9e12f432b82cb05ca19e62338b048caf174c25e8d9918ea34a41cf830b169104be8368019186a30e461e809d0c3e1bf434682cb0032174c2e78c2d03d20c2c1de84b1096a36842608295084e309207ec12f014e03f46888d171a06092433c867721a2438c1068cff18ce084c32b4679849e36ca2f3cdef0ba6174463f83b302da0e7c0a888468a97148453e42178032174c62e84af18b230b410b8c3921c605b43cd8c1c893b17745f942f7814602ac00c85d30b9e30e46b88cd7008a0bdc20684ab00e20e1622d84c083fb174c2e883b302da0e141658135093a0a5469281fd18e1127666581fd18c90e166948d7118ea335c1cf8151052a1fd2172cc8b1a8607f60a8839f100d07a62e984bd003207f209ac5cf14de299c1c18a6081fb04bc05790e10cba03f46f78d7d1bee37b484a832105ca338406081350a42367c0f490d11ab200ec33c41358b0235f405790e11bee37b42778019188a162428085d3026a2c9409988751ba20c2608d816a85cb35f405790e11bee37b427785810b1214042e985cf01ea44746998467026a14846cf81e921c605440b6885c81fb160409780af21c2162428080a70b1a03f46c48e1d209e0b941598ceb052a29b45558aaf05960b9c29d8da514f6327455642e58ba605ec25e8e190bba302207ec12f015e438432e85810b1214042c680fd05660b9403d90e306120e1424e86052085127614a85e70596335a1c2c49d05963032184c0190ba6173c2e88c5d1b2a33dc875829514de299c1c18a6114be0ddc1d842e58b02162428085d30ba20ecc0b682e5061231c4692839f15ca05443fa82ef10910c262e885d307661df4350868a85cb365467b8c8f070a0a541cf82cb14c103f609780af21c219742c6858102f603f42a5830921a2045415683150136119c6b48d4321c60b946454309861236aa1c2caff216e3514172c39f007640e2097c12f05ca1a1468f8d031a2e344487185d30b1a16242c085d10a02345427783850566331c14a83b30d150e1617280191852045468642e5825e07e417281e921a2356401d86851bde197403b8211031237b4190838519c2030433cc00d0bd617a21c2cd7d0d0a37dc6f684ef0b0216242808019188a04bc0fc81e91bde438c2e985d10766043c1cf816f12262112172c6850cba04bc2c685890b0214041c282b30cf236246758e1d209e0a5417246798ba2174c87183b300ee43441068213042216042c48501031207e433c869d0efa410c6a4839f007640e4692477d8ba2174c1d9829518ca33a41cf8ae509de0bbc5d8469da1c607e434586a10d3a410a345c5cf0d162a6a350c4ef190a1a761cf8a8b0a862a3a345caab07062a2233cccf715fe42dc70a80c10d150e162c086850b12140409780770422009c00e820d0426438c86881f90ba616342e88385076619e405b811501620ab4086810f094a05bc4898de50d3a410c421839f1bb51a766eb84ef10cd0e16342812f00ee08441c280fd8b02162428080190b9e30d462e8c4d095e03f462c4685825e01dc10890e30032174c2c685810ba2162c1d9869d077a1a1468e8d151a22345c6148d0318ce0e141cf82b3198e10dc14a841b15051a16097869d077a17442e990e3076601dc10881f90032173c2c0858b0d0a31146f781e91bea37b41c2839f08ce338421b841b174d1a7603b8211003a44442ab4685825e01dc10682130422438c86883070cf20e143428d8919d6382470c8249052a421a342c58b060e160421b858d0566438405285d10ba6438c1d980770422062400e8015041a084c86881f90b9e1a14060869d08ce026c03886a1088e0ddc14a816f19423604821815507462102350c5cf1522106c2088e0d08b62a5a34ece111ad2322c345c32100760e7c041800d12ee1842342c5d10ba60ecc2e78fc118ca0e7c5708bad05de2a1233cc0190cf231421c2c027003a16342c0858b022a0ab41c2810c8cf3006461a8c31183a092432bc03b073e18ae81b808284af119c7e082951b2104be31582570cee160409780190b16195c6228def1bee148409a84671bea374409084330d7d195e2c082570b12140431586770b1a04bc15982cb0cae36246758e1d209e0a5453646578c56095c33b858d0b0204bc15981310a96195c2e785810b16236a2f3c29519d233dc3e485e68caf0b2c2e786571616299c29086851b29195e16586570cf21a143028d948d0b0a546748cf70f9213bc87f4679814a02b42e985d114de0e0c53083b3076201147994657803230d46128c6d18b918ae12b86770b1a160409782b31b3e35c466b8295093b16242c08da30a02195c172c2c314d9095e2c68581025e0acc12b8d111a0e340c66382950b02162c1838d15086e347420d82c114c9095e09782570b1a160415981310b9e162c1838437093a37bc6be8ded1bea3384190841b08ce2a4447881d505ca0dc224ec3070596174c25e91251f8212740608d891c121a2c70c449d88ce) (ReplayFast.packedGroup 6 0x2a404390d701fa19da105c19903fb017c5c941e980560d8a07ec4fd21dd02a60548def010e435c6cf80fd03d237dc2908db7003231142e985cf0ba215ac2af8b2d17f604cc6e8830910f107a686b8d9f0ba6173c83d83bd097a37d423382c7160902a607e8317010e435c02f8019015231446e08d3d1b4a1df418582cb008a02cc5658ac50efe1bcc70e853b0a862b1c34e8ac2827706640e4412f82020362063c199038d02a604380fd062e031c86b80a903d20b2c097813b03fa174c2e780a3014a1a2a0fed0d7062e07a409d805f0ba6173c2c0858b00e207f426084ab08660454084854b1bc907f62e7845b089a12aa0f4c5d10ad636646d78d290616157c1618ac682771a141cc82cb1b92350c185813a825f174c2e785d1008e0114814804b12260ed440688150706201a054c08701fa0c5c06390d700be174c2e8907b015202941de82e5008a13f403881e506ee06641d886a0818f435c00c8c3d018e1bcc0fe40fd81fa37bc04390d71b3e04bc6fb85210032311405b8d3300be174c2e885e7008a01c41bc837709820ec46f4839d175d03f607e81e90032314405b8087025e435c6d288df041a027410580b70c36187c39186fd0cd21a34862821721f9082e86b8da50032314402f8189031a07946b180490d390826084843283d3021c86b80fd025e07a446f820b041a027416580b700be186c30f87230dfa19a4346821704e2084c10490c5031206340f2869d009214846b64217859602dc02f830504d6368489b82910d3a00540f1420d816e174c2e785810b1609dc18a81150242130421984aa8417435c46f809d0c321c8432286b116f6435c69480b704ee0c14223913d030107a686b88df003231743028c38825f0c1c07ec08701fa37bc6fa84671bea006462290d71bda0bc404e861f0dfa1b5c24b841b081e338408b8df281fb021c86b80fd1b4a0b2c00c8c511c32174c2e785810b1612f48a58b05092a2be42168117086d03f604380fd042e02dc097827721ae017c0f4804903321a740f2412fa1ae0c5409781e98ba612f488a820d03d2389c6d582cb0a4206347fb820a83d3174c25e85cf08ce0e6424e8dae81fb021c86b80fd016e439486b81e9048a36ac23382f083d302742b381e8841b173c6a68d69059619e20f4c6190e421ac418a812f016e435c2e985d10aae09d40548237008a111c0b59141012d04be02f82b512e103f600c8c39059607a2043c0fd010e34448368d0919f6027430c87210c8a0c2c0c38cfa810f04bc07e8def010e36dc6be823d1bee0c5c2e8856b0abe0c3403b820d0422084c0cd8ff31f150c3611e809d0c361c8c3348d9f0326148410390af121d021e043830c84af016c0248070810f0ef46db8d331afa08f400c8c4500b6027430c87210c1a17ac051855b0aae1e3c34e8c7f005e01240a8839f010e095c83145eb8ba6173c345430d9a6636dc6fa8467062e174c2e784bd061a2d9209ac13505ce2a3a2a5c2cb0a950bde29c8bf88277173c55e8ac508ce1484713412f81fa41b40978dc106fe34f2097c0fd025e41b409d82f704ae17ac6928d4500ee083410982270abe348c0f58f8a8bd741b41bfc30b1f790bde8368d751b9a0dfc6de425780ee17447eb820c827703f418b812f20da16242c085d1027607f412b856b0a020bdc165809d0c361c8c33485eb03261c946ca45eb8166011403985d30ba2081410980991e6a0ec217bcdaf1a520c2c2af900e84af03f409783170276174c2e8823502da095c3cd80fd025e0c5c09d85d302da095c0c9906d0bd60b2c3348725040a086464742578ba208d46948c75061605443e082d1100507f600c8c5d187230b429082cb0ef504ee8368b951aea366486c8dcd16622b1417587250e4619648378dbc825f04bc03b82110336083410980fd20da04ec6c48dc11ac634f40f582f6827703f409780770422066c0c4801d002a04ec05180af0ab6155c0fe869d003230d46169065061632fa0fec01d002a006434e8c3c8277174403b820d0422066c11c8189003a084c836801902760ef405880b30f2230f209dc31720da174c2e781fd0f2212f409d8d250cae364209dd06d013a1874388865b062e16342c0813b0566026c23382571ad207ac0eb413ba0da027430e87110cb618643908673108213a42a9855d1092119c08a813a9093350c6b481eb220921060ec81eb022a35523c8c019186a30b483282f786163e320fec5d30b9e372423384bd16ca2c141738bf2825f03f409781fd0032314405785570ab6028c05583171a7a1e3c3be41fd825e02bc2ab855b014602ac07e858d0b020c5c3c8817b056607f417b82cb0f1e006461a8c3d185a3094185829514b90bde0bd906d05ed07f62c68581025e02ac05180af0ab6155c3c8817b03f91e6e692909918e11e4607e8317018e0b943c7c0450d3b142c038412f81fa04bc6d282cb1b82174c2e783171a7a0c2c34e877f8b9e2af456585d31c32125455d909d157d1df66d28dc10ba2446a350c23301310b962e985d1046a05b417282cb0d421df42338d432132322a3bec5cf157a250c185821918d11a862e78d2b18f237240a8846710190b962e78d9918ea34a46d581510616119c41140c78032173c61c8c3d185a12bc16580c6825f04bc6b882cb01fa35d42e985cf062e34941858abd08ce1a746c8413b8b1a)))) (q (q (ReplayFast.packedGroup 6 0x6461a8c39048614840548c5c810f00fc187830102fa02bc7ca85cf19a6331c3988fc10136021c5b482cd1615026e01f8f95061e0c040be8cc71f82332c2e985cf21c605b4632815110460b34406408799ae1f24121855b09d23e5c0ef403f8136376c043803f013604d4096858d0b023e4415781cd0626052c6e8820d028e435c5c04147810e00fc04d813502960c3402d812d0b1a16047c882af039a0c4c03a85d30b9e174410690d705e23e140a480a302ee078c0cc8233013205c408e81470a9634ba178c05b004e078a0a5c087061a016c04d8f910ba617440a580a300e20be484582f1024d0be62e985d10765052e043830d00b6026c7c880750ba6173c2e88fbb029603340b88127016601c4178c3750761026e01f8087025a006404d90d717020bc48528c45023632c405e81211be60c240438d33007e435c5c090051f750bc601f809b21ae2e0418b808705e2046c090814706fe05dc2a58c991a82350c05e82f88a9716047c8858b0862174c25d85e7061601d42e7854b221e05222f3cdc51b9210445af8af905ce2f722a5c05f004e02ec57b437f810e00fc86b8b81028e01d42e7814b01760dfc8b58d41081a104435f8d4286ff021c7dd814d007e435c5c082f1028e0dfc1cac30b1f550dfe04385d31f7605c405985cf00ea052c05d8027007e435c5c08f91025a32a41bf8b95039a0a44223437f80be02c40f18dbd077a0a4459a4147807e435c5c08147010d0bc600c8c3d06fe30b204dc03f010e04b400c809b214a31146be8db7023608f465880bd024237cc1788fbb061305dc6fa82f9882245aa178cd331afa08f4802409b810e3e4401f8019013631446c48dc11a7a33ac08d829506160bc465d409b810e00fc7c8858d0b020acc18b809b025a07341c1906d1f95051e7c88ccb06fe3362098c0bd01ed00fe0988087007e37bc6e8812d214a0064622805f016e046c65880bd21ae367c0a381cd03c614840138df71f0a02bc0bb8ded1bea106c7f6414785220ad407b8277072a18ba01fc13121ae017c0438f910b1a16042e8803f062a0abc0a3897103c6079c11b802709d202d47c28277015e157403a8dd721360f1a01fc0870262017c01f81e3004e3e140bb85811f22162c09681cd0a96028c090843100ea173c0a485d3097a0be46758e171c3210445498af905de2f7217cc14d21ae03f446f830904ee0c147d582f88a9704c486b801918a230e407e852118b9111e05e900685f334a42908d44807f04c401f80b7056a09dc86b82f911be0c262ae8f2c85f303f409842c780520d8a01fc131010e006462880fd18ba006486b8c390a42091404e861b0e4619a4355803f028e084c103800b031a0e24618839f2166307201fc61f0dfa1a3430d87230bd2091400c829100ea173c18282f90bba31640bb814b2156313405d80cd18620c84610818d007e003209ac019188104c604381350032311403a85d30b9e04c48718211004e05240b8811b1ba104c66998131013a186439086451ba20064622811b1962085e0ad8182841b0b1c04d4135810e3e442c685810566083410b865d016e04b40e680750ba6173c09a90e30422009c0a48171088e046c13b855d0612376a09ac0871f2216342c082b3041a085c32e854b062a04d42c4858d0356016c05b830d00e23e4403a85890b160de41bb8127065e0334016430d808e0c3209ac20d016e04b40e68f910ba617440248f35076204d46ed430d80ea174c2e786ce826b026c3e48383061a04d22a5c20d023602dc02d85e70a96011403885eb057a145413b45eb816e016c022807100ea174c2e882bb0bd609ac1bb83b10131152e2e981710a963eea2f5c045016e016c03885790b1216042e883770a02139c28b45e7841a012479b811b016e42ac2a5822b04ea14440e2454b82ee04b40e68f9100ea174c2e78171029202ec2a58d891a7a38746758cbb1c32321c14a85dd02b220022a5c7c9013a1874388863301ee0c3614a8d710a42365210bc0871f2216342c082b3041a04b40e680750ba6173c2e8821721c608441d98027029205c4223811b0136376c163c38319ba0c3409a4217810e3e442c685810566083405b8131058e085c18a90e4861b0a546bc4135826a29d210bc20d016e4394106811b1f220c1410b8d891a7a33ac65d829505e302f480a80f6842f083405b8217025a073429182f1061a12762b38274861b02dc02d804500e20aec090811b025a07347c8826b0aae154c0578fbb06ee141c049830d0a960e0c24e8295073a360224ec5cf153a22ec54f89ad093a2a622a5c5d3098215e42c584050a960a546508d8d1b020fc45d2454b935222dc5468a87151e12762cf8399836a3c9a186c5d3098215e42c58405192633bc67283f1073a2e92178c5d3041a048426080b7042e04b40e685d1046e09d42ae830d03fe0bc4892430d8b9e0bc44c1894305de24da163c2c7010d0c2604d82f187060b9604e90190c310b1e7a490aa842f3e446b88cd7052a027430e87110c66196c07b80bb000e3e140ef80af21e9083609681cd1f2201d400c85cf186a31446128249052a02a462e85211872424486890e30422084c6188c1d004e00ec3158f85070605dc54f85dd18b102a600c809d0c3a1c4432d865f03be06240c982111871021e04380a9041a435c6888cfb1a0e09141bf8d08841b) (ReplayFast.packedGroup 6 0x178a4b8c5b30872272c58a82dd102625a624584c0926f0aec18a831904d20c0c0ba817902d2049c091808f08be01c2489c5b515fa2cac249849516122c5423f84bc921f121c201490b819a050a478c53b0bc1237e1ec840291b70aec1bf48d989ba196437a43658b9e176a1adc35b002e0d92467c051074e0c941ae48bb89020f6420248b9a13e1b8426e857107e522de2cc85da912704242de843691230d3c205487d87ae101243dc355086921d638a85c490c703c4204486189aa134c016485f81da101242ec26b062d216e08f816a909309ac2b548438336083a420c7170de9208e2638528902b120c23e4445888a13d2361c1810d8601fa400c051012d1f2602981c88f37413434f479186d61e3e3c980688eff00e43be8131071618323bec15900fd1dee2cc81c88e6300dc1b5879300c91ca602280968e4b05cc06881428e4714d41da4721814a155a38cc45b097d1c4603f86c303051c3e05b870b80963cd230ac24303261852384c03d0746020a380c37900e11bfe2cd85da8dfb01cc0b746f9891e176a37bc2451f8d1bce24483b081370a547d3809a8de31a141ae46ef831643cc3a081d68ddb0b6c07046e980620e8c372c06521920202371c60b0dbb18741e346db86f2049a36cc2471fd51b5e0be8f3a8d9f0c741b446cb81960432364c18301021b0e82686468d7f0ef42ac46bb8c521842357d06103051aae1d180808d5300ac0e4400d9e860032350c5970bb51a76208818316b203e234dc3f101c5019e033800c8d2f00740e146938522415a348c48d0bb51a3618e836a8d1701fc10d86108c2b01fc30a82068d0b0ca419385948cf3013c11783af013119de0318975218d19ce247816c8cdb172c28e466b94ee19aa334d01b06d50bd6336910905e9197e02d878e895f016c34e4019803212ba32ec053038507ee0fd86928cb71c6437646598e321b8a2e6c7110b9918a6388862889cf1c8427346578e421be232ac7210d51194e36e86c28ca31c2437b464b8e121bba31fc7090dc9179639485e4832f1ca40cb463b8e521bc2319c7290dd118be34887008c471a4436d461f8d221b2a30ec6910d75186e348869a8c331b6437f46058db219522f8c6fd0dad17b637e86c88bd71bf4325454b8e46152a2f4c7230d2d179e39186528aeb1c3c2ba45e58e1615d20cbc651032d00362f8800c8b9b17b4006454b8bd20032273c5e500190e4603c8390813301cc04c41e380be078a1c9c07907250e5e03c839683cb017c0f241e780be079a107c077041d10162cd840488f7173c23d447d8b9e11f223cc5cf08f1043602e810c812f01cc04b409580e6025221ac59909cd102e2cd840a880f166c20344038b36100a204c59b081101c602d807086ff165c2e6414580ea05120a1c0750285052603a8148810b0df4042421180ee08421a0c0491e6d0c3600c8c5c8613006462c43078032315217dc01918a10be600c8c4c85ef006462442f1803230f212fc0191871096e00c8c34841b00646184203803230b2100c0191849077600c8c20839b0064614414b817e053c09b4147847e0c2c12f409d8a6a0ec204dc295218d021e25884b307be11f2042c03f0b1a16040428f9103b9021601f85d3010a0c0c17f80af010e438c79e816d04d6155c1018fa50136051c21a409b807e021418180af05fe021c79e826b0aae3e9410185cf029600fc042830302fa42c40e64087810a021c01f830302fa02741018fa521a5021e04d8435007e0214043409b807e0214858809b013b00fc7a483028137262c1014087860605f485882fa810b00fc17085d30af216342c08085056205e418080870136438c79e816d04d6043c48981170212173435f90a9013a073617d8d0c813b173c431885f10c214ec790409b810e16042c680850562027404d81cc828f173c0a3905b026621ec83f8878839b174c0b6810f122642a20a3cbfd04b614f45fa409d816e00fc2c0858d05623df42e9809d205640ca04ec0b700e601142e9858d0b12162c115810f00e206ac0b58101005a025c1a0832e813700fc2c085d30b9e16242e8816d01360c1c28082030cee14846b88d2918ea368c0a884ef10ba0e0c1d988448137174c0b680870b02163404282b10ba2026c63383b3097a0e7c421810f1225026e04d8d251a8634a4634824308ce34e404e839f0642188c1c386910d5d026e01f85810b1a021415881790136051a0a5c25b0a760bda0a3c03f0b02163404282b102f2021c2e9816d0b9e36740878913101a08047d8409b88ce36446d58c8b048605447d84087826a0216148803f0ba60c3c180817d010e021404d90d121c63cf40b682130296051a04dc291010a00fc1878301014602ac0538f950ba616342c485d10b16026c0e68045216601c408d81ab02d60364016809706820ec20e6c03f061e174c0b6814b8236244c856409b8522021401f830f0602028c00c8c351872090c0c9827104263fe2042c087007e0c3c180817d014e174c04d90d121c63cf4108816d042600540a382f9023641cc489862f0c661c84388860d0c7e084c0a58c67073e02120a5c0c1027244fc1c18084828f00646148c2d095e30c460e80c10076054403f81390c1a02a6390863a813700fc1878301014e026c0be80af015214848708e228153174c2e78d071b56119c090811b097605ac89e885a8137)) (q (ReplayFast.packedGroup 6 0x11ea667c59f199d33a618f839d070d33960d0820e99c33ed48634cdd89fa079a66cccd919ba1eec0da87cc99bb06c40d987e499b31e843d981b70f450aae138852f04ed068e03c805d05560a9c0d18595065a00b266bc5830af616242c78cd3834607925e6c5a1098a2f342e14c7f98fe170a61ec4ef187901fe0ac807e886f15f42bb84368ac702b42b18556999f3dbc2ef4c4d83163132665c5cb0a3d331e8088649030e0b640c14cc388ee0512364c0390d9132fe0e18434958b08143378ac48d8700e40ac86c2997716142c982b280ff087403f4cb78bb615a413a4cb187d60d723cbc2490f2d1a5e00786969953064c2a54ca58b7a0aca43ec48f10f91b260ac86c8801700e40054ca18b1e10223c6c493015a02ac02e805b003e006c2c585810b9e08048a88f85086e106c00c878c810708740414c9d8e36171a0ebc18b03ad326629e82eb153132562d185c49927090c80b46ef83da1bba647ca971ef531360f58c4c990f016c64382f09917028413b495592aa097a643c0ad00be016c00f9151190b021417d4783859e1e0a63fc5e50e2531f628f851d09a210d239dc76305ba1cea005c159001531e62cf85de98eb14d404983b698e30c841c346bb8902176a005c0810d76038a001c00b00061e42636c4c509b91dd613583188eb31d64167877498d31e6c0404c6784f6319a21fc5ed087d1cc618e873098bb02b4055805d096631742584c67898a262c2d78fa298cb17a419d4c5d87be10ca62cc22104e11dde24285da8eb71ddc167875a8ee70b3c3b94c5583de07b476d46918a5a1a42628c6070d461e7a626c23d220531262c785930355311624281709883062c61ec24b03b1086e1e0821b0d69009600b801f004a00ac78d8406987302942ad4c35874e30c6192839088eb11d47c14c2d865a16520efc24303bd30a6059807096632cc42a44c2585aa273a610c489097930761dd832d07251b4632886d0981b0ad418a4bfd80ba016c0924bf980be079401180b0979b1c5437084dc97630f6c1af45738ae60a3a5d7c4c709b91a0e24584bc8adf15bc31f84df0ada15cc2e18f71051d15be341871b051e15bc2e148d98a76131c46c8524975b14e42658524917714d40498234858f004c163475588a622ea3a5cee51dde148477a46598cb21c123a3c7470eaa1d2a3b2c76501ba1cf25d3c21d1cc12e960d984e28897112c57f474785a21d1a2bac5750ca60fca5cac6530ae92e4e24883b2972311342184747859e1d1a5b6c073002201dc01181c9046d2da60398077046a08c4299871e8ce701cc03a86728eab0b6c3aa4b598b4a170a59ac5b908652cc630c90a6965b0bbc7904b2780f201cc1d94b2583662c4626384de96133b6474b82951d9d1d7603c807509020f6423e44f789ee165239cc77b046d1c7e0088023039106962e181a50e3d1cce3ae873905a60b3c3994af78062019486491548ebb1ce43bc82cf0eb91de603980751ea11ce657b873900e601d40b6848b0ef12bfe2da837e95fb16d4227837e95ef0b743aa4ae583420792570c051013106a60d381a90b292b1611d90a695630c9c1eb83630a0e0d72556c4ef06dd2aae060916a953f09247f541b983da062c0dc4a9d816a088c04c4a9b82ea050a54cc5a70bc12a5e84487129527131c7934a9189c62a3e79285c2951b0e7c1ce8e4a908321042934a8b8ac217ec38d478f8f1e0dba544c031073e0202543c467070d18be31786708d37010434d4a85817a030471d4a8380ae29f627281c894ef015c0164a758476063410a820694e705cc068810c94c33f6c07d4999816a026249bc2ef1ef11c1e248809302e1178e2db85e30e0e0b3416982cf05a226645398a610fc624dc4934a73859e0b4c16685b70b6a16cc2ce858513c6276c3eb89a513be122c177827f08ba12ec202849313b23d8c1e689e50e56132c386499993d624cc49b87ee8e0f26642db85e30e0e271c530c2bb08ba049c18a81790605266638385e30b6e0b744cc893714c1266616d82dd14ca264c3df47078e0e0b544e3870705aa0b644c987d48e0f2afc53989ba8bc7266438385e305aa2afc4cc87070bc60b54539c2dd1326200a2f1ca7513321c1c53985e301b616dc2da859d0aee16044e189a3139e26ec175853d05ae0b642f089190faa1cac076909f13820f344e383f70916176c29a8533137e0cdc4e44a7593321c1c2bb858114ea26ec16b82d912321f5429785db0916271a53ac9990e0e15dc2c082dd05b60b54401893b0a5e176c2458abe94e72b2c16a89d294cf274c16d894e94cb271c4b8c2db12891c1e53282bb062a16dc18c830302fa25c40bc80a3049e0b8407589990bc616742e4812900e2145458e8707163129964cc8a6505ba298640782bb0b6e2982532c2bb133216dc4e38a61862a0c0c0be85c9097d26d624384c09333266415d82cf05a616dc4da87e308ba0c54181817d097d26d62f1899905760b4416785b70b3a0c5418c82e1049e0c0c0be8971124e09ac51f8a3b0e0f14f438385e093330b3c16982cd0fae277c4c9c45d12d1262e26284de92f718cc36f4977898a41122f1c5b70b66178c16782d3059a278c3f382bb062a0c0c0be8a3712e31174489c48b0975178e2d989cb05ba0b544098ac3057625c42d985b515fa2cac06d859d01da0c5457682e1079a0fd435e8f1f1226) (q (ReplayFast.packedGroup 6 0xb5416d88829cc3131c73045c58b3e171264ecc9d09bd405e1988d0c913322d416d88989fe30b6c50d4c9d8c7e3272792c193158b08ec5624e238b823c94588497d92fa28a26c8c45513e9255e4ab8e22811701e40454c119b223fc46084e1d836e3872445c1b5111540564c882db148d3dbe70e82db1edd387670e89329f770b547dd495d92ba279a807c2d5148d4036263852692bb0b6c4ae41f78cc607da805c4cb0b5e14e47acc1d509e932fe088816a895b0ee42564c2d877630b460b46d18da214921f4c02b07d12eb67b0829892b32eb44ac89e092b7256c65f4bad85ae3d624a8c95105b6275a37ac5a10dea2eb2802c3b916053fee29d8fa09ff30df419883b09fef0b1434f4ff38a7617827f8c5391811177e29d85ab0bbd17f62cf85fd1f4d0a0e1dc839280cf0a0c140806701c132960848ca49e470f3c7914fed802a00ac1ae4fe782123f22420c8410b853f6e12c8fa09faf09ec2d282969fa316845274fc997162e6c21d8b8c9f8f167c2d285a1155d3f1626585390a4d3f0649182d713b53efe44e82d710fd3eee49782d713cd1bf603a86fc9f6b05c405981249f63038c31381829f570c941c94fa78a7631e2686c48f01da115c20547059a1a1c127d2c49518f13e865458f7a92af0b6c16a895688db04b42364f9f864a0e5a4bfc2db12fd3e6606d856e9f2b013404a495b85aa256a7c8c0ed08153e1e0db81b511193df62dd84d70b293de60db81b5112d3dd624a8bda9ee30b7c3f74d13891e344a1abc58f0b0a3dc2048c48d01220d5c1db488b836e222a7b8c1e10a012f5624a8bd49edf06cc45a4f639e4a17027a8c1b111f93d2622b8404865b14ac58183970776212419648e9836e23a2703c52f1091380e263839911a12a3e5478bae997f381c49647c18f8232fc70147c185aa0b743e047cd85ba1f3279ac4911ee93cce0f185009c47388c4ef4edb8a86169c2ef497d85b625f2767c337117139860d98f269c4f0cdc6fbcdf70d820fca711c2d7124d257e71182d505b6257a711c93305ae27aa474c1b111d11f7649082df0fb938760da88989c330b7c3e947e585be1f9270bc6330e2538562658a369c2313142d08f269c1b09ec2d785e49c130b543f2495985b62562703c2d713c91f0616d87c09c071eec16b87d69bef18fc5d74df58b42170a6f9c5370ad530b61958c2c9bdf10ec5ea432d8056005c1964cbf85b232fa3e3c2db0f8d1f3616d87cc92b70b6c4ad4cbf85be246a196c32d064a32fa6f6c4350a220d726f4c2d50fc5379616e89de9bc31f6c16c89d686270ad41894ddb836a1e9a6ebc3371e99374621d885498ff0f3c63f4dcd8b6614026e4c5b90a01367e68f82dd21bd348e16987d8905f20bc6cf4ab5956a348a431c48d06ae218a55ac2d5059e2ad26e2c2cf15b12b1e1678ac69b830b344e34dbd938e0b344ef4af3859e2bca6dbc2cf157d36ce1678ac895970b3c5654abd859e2af26d7c2cf16150a3e13d828e869b0d343494dab8212341a2f0c5ab05d617826d4c2d30fc136962dc842c98ff132c2d08c7e8dcf194c37347178e2e1cb26d1c17301a205126d0c331086920be16e82d5105d367e3f682d913d136761dd85569b2b1c542e14d699b2a35a243bc2dd10ed36662d3853d0bbd2f1e2638d089317262c2b081eb09e92f06036805890572f045e347e990561fa25e0c53d1781365616e82d51061364629d854318092f0e29d85431785292e29d85431495363645c87149b130b744134d85857a048a6c0c017039135f61dd856a8d971b2c0944d7584d208e25e2c2cd13a52a5e29c8bc48b8b2a5c2e24d3d8a76333a694cd3d1a5135c629d85f69adb1fac16c89e69ad31fbc16c89ea8383070421a47178e2e3dea54cc53d1531358e2cf8f269a67200c6994d5993c20b643f248219ab20b7416a88209ab31f7416c89d88fd31fa416c89e49aab273c16987ea9aa32c542a18b1c901f353416e82cf101d35364e38d4985a61f8a6a2cd4310130b3c16e88089a871f7416989c09a83292c2a18a589a7b0b74820480385aa0b74167880290570b5416e882a9373167c2d289b89a73272416987e49a673494697c2d9059a1f52695c2bd1bb934a64e682d30fd134963eb82d31375348e4ea82cd1379347e3ec82d31379347605685da926f16ac49b47398baa1ce204dc2490135108e2d1842299ef01cc67b40838076020a0dcc03503711df601c877c99e709148624c87848e41ba63ac0312199245602b8cf28f1b00e487d4693892231d232fc17912290c261758f6285f302cc32f40ad803602ac7c2805d00b608040e680c105f2007c2e780ad182e321c02f825b047a1e3418484b5081a00fc349830281af05dc06b4cd789f2335a614c04518512bf615d8afc9a2f2c0c1c983d9064a102268ac4ef22b9344e07684089a23114426046f58dea343638b85c29a1306d426f4d07889a10ba331c6e10cc5340e0138013039133fe2c982b092eb25d40324cfb809241e21b6c31d06d91b2e365812a828f08540a34c19877615525d0c3bd096305f425841df8326077a5cfc05301e5108e21d83cd084516a62d685a30b523062345c68b174214e45d1468b8a7a14ec5cf465980621a2a23ac4e30cb2158206bc0d708e933de02d80b31e751ca605987288f8b1f143e683370f8d33ce1108cef89ca066c0e34ceb87b2) (ReplayFast.packedGroup 6 0x122c81a816d02e20cb43e7885c8bdf00f4355432d8b32176c2c4887b086a05b40b88bc50cb906fe19680190bde14ac1358235037e084243dc0ad02da05c403a8bc5019a1f3c02a803f0d5b0c94016464d872e134c19284348bdf0bdc4fa432d803227d4295801f05ef0b6c4a242bf85a217ba101c015005637b20eeca31059e2c3a0b3c0bd01f1007e13582388033007c2cc852b0032123c2ed85cf0b12059c43d832d003e1664295848f0bb600fc2c4843500a221ec0ee87751fea02620eec01f0b3214ac24785db185200fc1068503060a157418782f11092084c1198ae504b608f435641678b3214ac00c848f0bb63d7c2c5848f02c213942044019803e14ac0a681dd0a060064242848b0922059c0b2820300a20d74015828b0a56260c57042038a56140c61484350b2213541458203062a335c09584611eee048c0838302851709ac1088232840730a41078203061e15ac2ad80af04cf0ad418142038986335c18282b504060494230840d04ce0bdc14582bf1e42354416782d1124d0bde56f82d1129d0a2e14582bf930e24040d88a3c85173f1c7bd8715132e25f41e7870d05160afc4e3426785ee099c7698ebb1d3239ec12180bf22d50bde73c8eb91d823a5c58480bf16c5099e1608a6484070ad407a8b9d13ea080c13382db130d099e5ce8fc71ef62a04389827b1759080e54082ef12e100662958503060a30a4039855d029a16642ed8589015a04d41068435119e00fc18782f104060bdc0b581cd0222080406081850c8e19347ee867b027200644248213011208cc13186d715ca099a424cf3d12a90bde467803f1f5a2f147a58093041e25520eec01f185214ac2cc82f7091640d4272813520aa07722c0c521040d0bde2728c290a56166417b816702c2176c09a85810b16047c65f83070ceb10cc7e442f78a06007c61481dd09220bdc13583170a561dd415a8303015e156c42442f78a562ae20eed0dd009e0c14295855d0b32176c2e782f7026a097c0ee80411872070c109809304d60cb4178803f05f608ec484831f04b605ac7d68263017632a433a4c3982d62f1601580270b9e3e0c7d680af22a200fa55cc04f15712b2e56582d517892fce2478f5e9593123c7c84a6d9c663c140f78ef0803f29b4245801f08721302449c0a32039007e536801f0a56166444984350b1240d2449ca6d1126140c614852b0b32013c0e18027033a122c81a8135060e2b2415e4b7783ca3dda3bbc5990eed04fe09f816a9557106c5554ab3966e0b8c5594ab98132260e05a898294db255c449c01f0a0614ac2cc809314da2ae424590350b12173c21a83970456224a0a0c48502811dde2e7877682830f9c0a08b77050611f25bbc485207611ec1c981411e7d29b600f8503185214ac2cc84d3086a29b455c9035026a122c01482bd09822b262c0885b02323eb44b382b29127224c2b54ab9851229fe16a8dc094e337cc7904a6d8a56134c00f84350456024c2cc858d14da176c2428d7d160529b62c9832e803f140c00f49a18b760d942ca410594e204121dfc3bf1c5a3154768499b93b20b3c55c4997941e0b3c5754983987215aa00fc01f21aa29b24a7c94f1342266c4b98983132e24e413f8c7e94db007c295859914da233c19283a715c202948a886f886cb0a141b24a6d8a5629b42b54a6f82f604a24a2c2cf128929b600f852b0b32014461c80990922224e2ad80af0602224a212c4250579224e01f85da884b040409243bfa09236ca00fc4e5003d0d96143802c803f024c2958599003e233c192848f06ca0e5a144cdb713bd041656482ef14fd007e2958599003e123c07681050bb505fe0a0847c820b00fc85f816a803f14ac537823300a2024c8228c290b320d7401581e5190a40d42ed816502ce12142e9805101260d7401581e5064e007c0448c2900e60a2424983bf016205fc0824289973a29b4148828908c23f242558ee11dee38d478c824b0ddd0a261988b9d14da0c9c0158f4b11261094144868494db2cfc536904e85130a24084812508722fcc76d8b7716e6150c5b84edb97e63b6c827c2cd16353b6e6678c8f05ce3542537c22300a2024c822852b0ad529b67bd8c8f0e260b9c1758f1f14de3b6c5364425884a10ac0924d519aa22c5a825cb1d059e28fa824c1f103d638ba822c52b208a159c11950458a5616642ad8211015e0eec0158301007e1be41ae4add891e3c6c01680e9080927f656e82cf13f9410e2498716820b04ac15e810502493dde2de8f769e1b410c57a4a5b966e0b3c52d417f88c2041c0bf8ecb05fd2fce5f985c718252fce38a909f17e642f45de46599c66196473742ad8b260ab2765c89308c138c67868f0506163b2a6d9cee718aa38c24f4c9e905aa0b344e849e99b6627a25c9c093172529c617582e714e1410e1678a1aa083122c0b54acb959627aa5bbc71716ed40fe24781708e471244391503b890a11e23a2c2cf0e8940e61678b1a980f24040ea8c069fa316845f24c798b863dec7e847178e2e31e25a8c2d516a140de17585f6a06b122c2ed5033801e007c02d836306f514a60fc8528a05f087432c452986fa14a2816c4c70a492f461e783cd17a13eee2d28a8e92bb3eec4ae4a8b8a762a2c7b4502b892612fa814d0550631409e16d8a0aa03b029425a501b88ba236a80cc26f06312f7621d8bdc9107)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212e06f816719d91cce3998a188f7316642cb851e8e8f175403b8073046a1d1a399c33714111aa6673873119c519d60118077002201cc39c874683b7062c0f681da885b21cc0da87b881bf10e42eb84c101be10e406d8675024a10b40848a1c885b212c06f83f1085a26bc2d28599146a2a3c51c442d8b2e037c51e43ed915228d40d98926871f015c354836081bf036c33a886501be10e40928b7f14e605cc06887330b2e04ac15e805d0aee15f48478317085a0fb41c744a99b92145a1f6c4a91f0506967c38f511309037e43283ed087219d4425885701be418406e8765036a41aa06fc0dd0872069406f90610f6106962cb906110d5037e21c80db024a041c13d859702560af4182873301be037402e80f50b3215ec2bb857d0b4a069414c829b05c2073c0ea831720c223a443381c51b92419c5f8485790ca0fb442580dd07e21ebc42c88570b4a06d4548486581b610e433a812b056a0494084886492db3f4c47948658bae10e4260886487db0fb442548e9985e36cc69043ed8872175c26083ed07e216642cb8aa1154a3654553484b8872036c33a81250256212c474896d0b360b3c531496d8b3604245a848e98b36283408489aa909710e42bb85970b3615f44258a0d143210b42d284930b861c4c78f8a1b1ee60bbc4e0484b9096165c2cd8af2909709ec21c80db0cea049407a85a50b861c6c38985fb1ec20a6c14c82e11095214e42985990b3625b444348538b32166c474484b852204ac09285d70aee166c2be82dd05b6214c2168a73197e212a429c59702560a4415e8317039e0494399805d02f6214c5d9859b10ba221c0ea896e976716642cb851690a7093c2bd85770b36140429b83bd0ace15841c7885296a30ad45a8467597660fc433a84390bae15dc2be906d06ee374c260811519c610cc0b38a1d202203743248182a0db10e406d85d7185205c4260859b20da27d233ac4390bae15dc2cb859b0afa34b469a811506ee130433a4bb3a0ee41cc83b8bb31aa6045466681670c72187c21e4bb39766166402481c9033607142ea8c29068208d25d9c377176604546e98dd50d8f10f43678fcd0d8d2ece21c85770b3615f42198bb2a0ef10e4830496d836a25b2839c5990b362ee447381b5141d36562cf8e791b2941c63c985469f473e8c26e506f8316076611e81d8a0db2e2c06e88388d2b3f3434a4c69874e0d8a5dac547073e31a2432c2d516bd0b1e1cd82c690b3165c42c48578b32215c50f4859944e165c2cd8bb501ba21623c5c0b102ee2dfa3b2c59910c91bf606d85d70b2e166c37e87650f15215e06e8856a0d722a406e87b0a0cf0ef4216438f8bae0e3a831c4c50b420e62830c5d7098133ae0208cea90ab166c42a8a1d01ba2eca82ec4130822383a7acc5af1eb1210626585391081416e127872c8df3166c37c5059865611cc60b4355891a0d542015057890611e282ac23b1fdd1f260cc87c8a0a30f5c104c5bd04111aee2cd85cf0d753ec605e8fb09577011455d504f928e24640da88808aaf0ef42ab50498ace3062822c48f08112dfe2eb816a855b16141564a7b96fe2b0c1778a7aa077066415481e2a03b241445981b7112d29160d881b314893fd606080f89fa3437c3ec46ff890e1bfa7e3c3b908ee30c27c8c3b918613e360d081fc9eeb16fc28f4ccb89ca332a7afc2491f113d2601880649e4b35d40c34f19859e252a77cc2a905460c4277bc1510076020230dc61b0c2d3b860d081e29dbf335c4b384348cdb0dcc3364edb864a0a0a76bc52f046500360068eba9da7042409441cb80ae07a40e54ec180ae072a75dc0f905353ae61dc83909d3314f45964e978a762a3c1ce902c9a5f0bf4188452785e63e3217ac3e30865081629d84cb1ef63c847ed87150e363e6c3258527058234ba0cac2c9032a0bd4102472d898e18fc328872d09bd0cb629d832d062e093c7d04e7b847a457273cc6e1213e138c14683f68cfb09841e1861d0cf92ae601980bf029e04e455c80649c6b10440b34e3388261b3a716c0bf027133ae18e83f1067512062408cea8f0f04c401989748f070ad415847638f061d8a3b9c7870ecd1d5e71687730ead38b616a82cd0ea519a60c5866890bf123c42f473785ba1cda6f6c48f01da3d2239fc2dd0e7d1e1e16787869b6f13a43984db3830235d683080649aa3159c2ac47058e0a15824c5ceed08363bca397c41b0f291cb680681ad03f208ca32dc4c50e561cb439786e10cb617ec4c54ca18a66328421a4d2f8a7a168426585271f423c9427a4cf789b2145a03fc03900fd1c8e0498722995305f467b4c5585aa34ba46fc48111bd19a6277866918791e566288f4301f200240008794987301247b34bf184d202c25d6c6e109c52e9e02a835c970f114c25d4b63811235d2587c0af0aad0ed6039807907692c2603a807908f92ba608082b0957702cc04c4ab99fba180a559c17d06010f761ec83dd1f0529967ba8bf094632acc5c3420389aa080a32cc70f1c663b7c32c81ed1de1261e26a8210825f039409745a98b523f424c1ca0f217a28a24bec211046d006600c8ab492e30b3448c4955967610ec59e494f80e204924a2c49f097514ae1678ae8840714ac10148499df22e9c76b46ad80f21ab2355c2f1007e2124106465d859e2aea196c2e11e4106fe0528270803300642958599037e) (ReplayFast.packedGroup 6 0x3314679809b0ce131a63c580610b2e09ac63181250b36008439c814d057a0a4423385d7030619248088c6899230a4408882a3194632bc64f82450ddd3206135859718c60af4148878b0446119c03085d701b604941518c811b4e362c12186ee98d718c481e8cf298c7119c3c582231b36159c6f18d2b048e3e223c5c467006a09ac032860107161e2c63d8597057a31ac1488c5f192204640988c62992331ac62f85d71912320606f8c7389823b02635c597057a0a442eb811f022232246318c69898231ca3c5c467006a0194301904d00c2084c57b870907360e7c634826b042631d40a68467006a0194301904d0e122bdc300838b0042175c2cb859b057a0a44635878b01e6047c0888055098237fc6718c739d8203ea3c5c21318ea053457b839f0736119c01a80650c06413438480210bae15f4659878b197131ae0a6839b0bae15f40ac8d3b1a6a1e2e192878a98d316642cd8dd31bb20d6c192836300aa0dcc09548c98826037a456c05706c51e2e1c98283072e02bc0a1847a8e73013407946a980a216642cd86a888cf12f4010859b0426119c3c587391a6a320463a814d02b22e7c65947398b32015c0e481990b36088439c83630736008410988ad173e2bdc62f803300ca182c30e913a915b16642cd873906c60e6c2cb826b0426053463a8c7318de44ec35a906918f6159c15e8c8d19060a44643478b8b3634846ad8c6b18ea05340ac8c9b0e5f01540794467897a16642cd822b1ab6014423386a9864a31a2233c4bd0456356c02882231a9600842eb85990b3615f42ae8d610dc601940008033193603cc0b0814d012633f423e86f706b6355c1c286dd0c86414c09c824708ce35ac5d08d66897b00dc2ae8f5087930e741e142c7806e0b1a199c603209a1c22163d0cb0e1107a6648877d18c5040e45682cf119103662cc859b002a07a2010c5990b2e09ac2ae8d030f16036406580cd00420af41488103199a33f486386391e86187430385990b36396c16383c882071e2c7db860b013718745bd402181b2032c3c585991a06354c04d801b0042440401480130b361574199836101ff33d46e9409b81b2032c66d80cd1a1616646818d530f16009c04d817d1bbe1cbc6ea409b99b615dc2bf82af1b9e078c6bb81ed0316026a06cc6a90afe15f407f80d904d6165c3c5806102460af40bb81030bae166c25e8ecb004e1aa42bf857d01fe03640ba857704d6165c3c5806102460af4159850b03c91aa6081878b0b32340c01386a90202046406881e31a5a2dfc6858d53195635dc0a781ed051a1e8a354c0bb0b32340c3c5801b0042440401480130b3615743548c9b199a00cc0328d5d0c02182c1c5861d1abe0f0c6b3839b07720d8c6b0839d1ab533d637183808d5302ec2cc878b0036008488080290026009c2cd833306c216642cb85670a361aa467a8d2b8c023eda67ac5970b32146c1c5857b0aee3ccc14880f68d5313a435443338f1600d405d80290026009c2cc859b0426157403286010c06182c1c58fe30c3a0f0c1cd83630ace142c0f2833319ea339c66884ef0d510cce1998d831afe357c1ce8d8f0772361a199c5e7006a07b40c581bb1a5637e4199854a9a57357c61e8e051c4a0e741dc8e1a8207040c3c585991a0602ec1358d65006a1094148810119da25d407b44258b2e34aa081c5770afa10e42128103086510963c5826b0872175c26084249ea30f1c45f8064884b01842124bdf9aa632ac42acec101bd109621c85991a06165c5ef8ec1084a354a3c5c5991a06004c01385d704da09ac3c580710ace142c1bc870f03ca3d44334810f020603441c28b7f1aa637746558ec110a93d462cc8d030176175c2bb85970afa0af408d811505220e142198f2919da38846c5824b200d3ca65ef8ec1199a104c6ae4ec19e52165c76090729e5316642cb9073087630040da890097bf166406f8a1d12da326a334c5770afa10cc2cc8d531ba6378c6ee8cdb1baa35dc18e841309de19a451081b517bd33c6209840f19e1212e6738e0b196a417406f478b84d62674148826d017615743c580cb184603dc31c861d109526762cb82bd187d212e07283c90052004c2cc859b07360d8c04b8c470746306a3c5cc2b0b32340c617826b04da004c014801b0042166c2ae884b0ace267435983c307360d8c623839d0746313c60d83b90f16025a4cecc5b183e00a400d80210afe15f4109903d209a1df460d8223186e091c0c682070a42313c1dc899d016211dc07f80d89097307c61585d7097a315c1e386b50d6e40442f580bb0306053c4258d0b01a2336c6af8dd4909716646818597057a0a440808131199a308c839812101ba212c6768ec1887628f269dc39f02b234ea731cae512ce08da39cc02b002e1ce272dcfb70702356a6d9d16b0bfe36560048368997f03540a14b6d809601c2237c45d089e12aa1d2c3a508de3e425b4c36100563b025a8c48b22b52c2e245838495e714bc5b64781813e01cc03b8277046904ce1e6843b07e901f60ff807900e601dc03a807d1cc6396c1c181330f012a86243845111211b461c186d108d128365b481c2941314d479449ab82a2060a4c2c40106c125be29d8fda91b33d8c5d743b3876e0ecc198837d11b123a60768706916f173c58548658a6622da0e0c53306b2070242cc237016a025a42bc337175d)) (q (ReplayFast.packedGroup 6 0x309e27e81a11c86066471f8023003a393420d8e530dae29ac05c4bdf848e395411d8e4509fa29aa557c17902191df63be8e4295573b847214aa98772394a540c19914f929ee4b381e7119238fa53cc31f071129de18e86b50c3a407c1b584e915ca390c123905285530aa472447418e8201a2535ce4d016e38a43ca841b1f6e394c300860b1f1218741238e5516f61afa195c40d08360caa518c07912eb393c2a28e4c92db13a46a8493b80b602dc058490d847e3e22464c1ed1c8e0a8c72048558d0a29da2a2c5451c8a1e2c42a8fea8a8b1c3c54683210a8a3cc41b545458e1e2a3405b832107821acc35886b711f63e242f58389030e151418290e51ca921563c58f890d620c8480f836b09d20f041e38a8d0aba157c1bb8b6d1caa1f2605285588f1708ec11e82411c8639047c68e548caf39140f882410abe2b9413082151c8518be1878e468657043471c42e38cae44e2156c2a31c8d081e12382070c5e1522138c2710b26088486b8e411c7e0aac2c78585065602bc1dd83b91caa39342808e5309de0c0472485dd05c6243415682b303da0454714432b8656318462f83931eaa305a3becee10ecb0a7c72347279ca21c060908e468dbb318462f85da8da32b947214671822a391a27bc4fb09ed19a6044817085af07a416882d713750b8e53d8b2b05c62aba257caa916f20b8c59142eb85d629e41778ac085d70bac1738a6a820b0414518442587aa1b420f4c2d505b60b3c49d409b81363b5411f8ed8813708ec1228edc8043026c0108c2b03d200842128121022a325c69f8cc901be104c69b4425804234b20fbcd65199a35744648c9a83d3008408d8d2c8043026c010859b04d615740f48291133a07dc02380f3029a09b60c186dd0c9d07de135859703d20a4415e8cab042607dc63d815900721c420fbc26b0b2e07a414882bd1956026c4ce85d704da08ac61480451aa60e1442a8701084907a604d826b042607a425781f7133a308c3348123183e0a7c3bf80bd1886306c1119013186d19a6257826b013607dc4ce8c2303d2008429786691cc6078433880530ef519c60f4852f0ce119a62cd873902c205346708c2683ef07a433481f704da14bc38080450ce3435c11b4669809204ea257c1f70136045c30a42f9988e1aa462741f78bae13040fb82f903d212bc0878ddd0cd201b409d8bde8cd3165c2cd8fe7150112be2eb84c103ee0be40f480210aee15fc2cd826b024e011c07984af0446058433482af1b36342c6e782cb14d119a609381610ace2acc66d8dd51b36342c6ef8de3048e2aaa257c26d0a5e12bc73142f985f204a20fbc1e90136175c2cc85770b2e15f413582bd054607dc62981250f9230bc2608ec10866119e4b68a1c83ef046c0f4826b0b2e0af41518467197a15dc2be843303ed119e08d859704d607a415e829f0546084c3348ced08ce37c405e82232026369a334c11b04d6165c15e82a301be10340fbc5d70b2e166c2608fc900da3ca409dc599027507a604d81e9186607dc6c58d770236045464f8cd101be104c6c141f7824235da0f4c09b03d207dc17c8615823230fa17cc09b042615746299061078e30fc3598111209a307c3be8855183608ac61741f783d2043c08a8cab03d209ac087811720c2045404d8ddd0bae093c10988551aa642cc110817118f6366c0ac877d007218543b2861120d240940fb8b1083d3084c17c866903d219c40908cdb0efe04740908caa8ce3048463d41e98cd20be4010826b04261574338872703d2320c673877f196907a61e386b50d66404482681e90e9b104c07d47278b36046c02380f3029a31ec66d8dd51e8e1c42338c5770afe1094233811b056119a617c809b0aee15fc13582130aba26746118c4b18360ac43bf8c1f023e314c20980fb0dba18e2233cc8919da1dfc65e42f98456088c04d856708ce0be43938671185d0be62b3822b013615dc2bf826b0562267461482f906f21c3c334472788ce088c2b387270456026c3a686718e1e19c23a6c5d718461e2c08f8a6118e6314a338c7270bae16642bd85770b2e15f4280851b070a19c43c5837908663ca43a6478b9846111c60f474d9b4e382c7cb8c868ce3046c08f837a88cf159c115809b0bae15dc2be8c5b18520be41bc870f070a10cc710866902363ca204dc0210b2e09ac233878b0446318c15e829101360a7c15085670ce21bbc393c243049636b2338cd6f0ce21d346c946718b36334409890c7193e34040b08738813725d4631809b0232119c01a867119be0914393467188ce25d40c68c630136047c3c582130ce232bc122856719823f0c7f5903d20be081c1c0852119661aa465c467188ce09ac2cb8c63057a0a4401a867092eb09ac2cb8c63057a026c08c811f05221e2c1118467006a3354651867192ea04c204dc26b0b2e318c15e82910f16088c23380610042166c6408c91024a1ce40a681610136341466a8ce11a4d026e3c580610b2e09ac631846704460af46408c91024a166c010873902c20a44109818d013634c4664867119f1026e3c580610b2e09ac631846704460af46408c91024a166c010873902c20534148809b19be3384687409b88ce06343c580610b2e09ac63181250b36008439c8161057a0a44109809b19da3464338cc6b218d026e233818d0f160184092859b00421ce40b0821318d2) (q (ReplayFast.packedGroup 6 0x298472a41bb83b639042748e4d09de154c72a418b83da062c01a80690376181430441db89d201646138e288347076c01a8740828f09047f5410b9552393a02cce4d00b239143c586711c7232bc39340599c7a28c40858e5500b2391a085ce3d01560b244ba40598e1e392c71e8a3100b204841958e4d081a38f43388545063a051c085842e80b31c3c7258e3d1c9a068c2a28e5300b2393a195c70f1c9619c471c81211ca20cac2098e4c865738f45c684bf1c9a151418e81470217393c1dc810a85930eec49d42a9828638ea10ace550776393c1de8e53064206240fe80ab039e06640d08e3f1c8608ec10a90a71fd62b14337901f14ea0da41b585230656106420a841b088a38e416482a8984f079c542ce470da30a44151829f1c721b447244a7789fa2fe2284c29d1c8d07f62848e3914ee39040fe82951c920a440558302950744bc7274a7b8eca078a53bca7703fb142471c80bb03fa401a53bc02718d114262848e4901560c0c150c2a11c8d1bde1dc8e4e8a13034471d81fd0a123904853866f0176009c1088e4303261bdc16f8cf294d708447214a6189de3932284c2ad004e078a0feca61004e078c53081fd1caa093428441fd94c2009c0fe4a619c82090c72180270421232682f910d1c8618047c482491f1a3902368c8c300ca180482f8fcd071603dc0048e4d06d6443427486d091870014000803501ee38fc31c89670d4e13a43cbc36b1c991df61268fea86e307bc03441a39c9a068c2778e4106f239446608a770a7a0f1a0d1ce4d063a0dac80f86b5078e0de47288cc10a820dc202cc07901560ee449d807907721df472a8e4d1c9602ac6308c5f1c521cc427484ef1c82259c5c28e3f00b22b940f381e51c86009c5359059034638e23bece4d1c96159c05583b9127638a46db86be8b03091c7f78f8920a63d0c30086a70b021df42778e4112ce079c71f8291006a01a453d8e39083636547fe477d848e1c0682986a71f1218048234581a0a61a9c7c4860109d2411a1b8c70f2046392a0bcc275077205e472783711c861566123813c86e308840d0822512f90b2e123858082f313a40bc8e4103ce09dc13a8e630a66145c15b8e4682f313a427786bf1ca9051e2ff8368821702ac120893b1c8902ae72680ab1c8202bc0858e3902f205ec7248e5304923fac80f8f2d0aba051c1b8840f1ca20b2c72a855906d60c741b98e4a85970b2c71480ab1c82042c71c81791c9209247f5905f203e41f21b8c0ab1c82042c71c81791c9209241658e291e5a15747f5901f06e21df427787011ca91df68ae836b03da0c7471f8e471996392a380c10b1c7202ac72081791c920924796855d015e15662748558828f02ac720810b1c7205e472482491e5a15747f5901f015e051a165c10b1c720b2c08b8371821638e40bd8e531ca212fc207810717190b2e0858e39015639040bc8e4904923fac80f817b1ca602bc796855d06f23944207814786de2ab427485591ca9042e0558e410216106c729817d02ee3924542879682171e5471487271c7a331c0558e410e9a042c0a34153835208420a3c2951c91042e0bc817502fa38e45428d5f1ca502ae0a380ab1c520ab40a940ab8156051c0bc8e4906e2018c82f810b1dc24434721410b855a051a055c1470156029c6308c5f006a00dc71f8e4b033207940f185bb054e042c42a41478596051a284c7651c91051e71c81471c790b2e38082ca828f38a41b885091caa07f40cc81a11c7e390c01a80630c0218241c5867b0efa39240a38c6a8efb05d46138a8501f114267148509006a2a0c71f450986e2328c33b90011c7609340ba8e488597049c7288e3906e2393420982cb085e2322165ce4d02a60a7c1b882cb03422b940fe84e90efa3952165c1771c76392472182cb1186129c46341539c7a0dc47708e430a1205f40bb8e491c7605a416581530f4914261b88ee103c6028c00a8e4d0a1238e40388e47024239442098d07119312fc47945099c8605e40b9817b020e045c7248e3b1ca63944165840f11850dc62848e390ce20dc2284c8c90a120dc2464c1e709fa39340f1801501460dc40388ee11c86395412383791971142628484e909fa3954726877d81461c2c7258291063a29841b58e490d4605d40be8f43150a3ff47294509814607940f38015052201c41bc870b1ca2392c726874d1e8a38ca1b8ce2906e2259c0f38e3f119238e4723829f19010dc671480a309d213f427f8e551c9a0dc471c817902e605ec7248e3b1ca609342ee87311f86429c725903d0c3215342ae850903c63b840c48e4319e6084c12c82751c89142605580a718c2317c0f088c9054e042c42a8e3e86e313f428483711ca605f464045099c52028c0f181991c7e07c47228e470efa09dc28482bc8efb38a472381f11c8a0c3c64043719c9a106c72a84e9052203ec31c86a706e20024803824d048e1df47244c6b98d63912660c40f0d9e126c2f886a299470a447708e43048e078c0cc8e3f1c8e328c0908e4d19733944657c4131b65328e8018e28990338a47248c81052232464c08ee11c7e321e721910d20be3eda640ce291c922a0c71f81f11c8a31ac72a8a611c9931ae057856709fa1552530c24d14c2106c7298177150a401a541ce290332259c72684e90e622a0c7254c698522078a631ce390836394c0f0817d0605) (ReplayFast.packedGroup 6 0x10ec51184a5094e2d44290418f818610e44da40c38a46137c52984730a12127438986c51e3e1c6c33287150ad6093c24988af031e13fc25184a70185063e457852309be294c2398509093a1c4c3628f1f0e36199438a856b049e124c25284a10187288c5168a550b460f547b9841f0842151452484eb09de0d9c38681f503e6030c1498035031e152c31880f68a8b09342ae84e9166113fe23985090ad61d7c3b084fe8a47137c52984930a4513fe13784fe8a1314dc2844523999e2952290c26f0fd1142652a84df2086294a27fd10112b5137e28a89f8895b122426044738a5e11ca24ecf6914a911ce85d892c88e32d7406e8830883306c40d98a42882b144400c4403891a100a1aac05513090cae220849f097d0b8e66982b0855f13140fe42a9807a0cec30d808084cf07140e4852f21d1017e1de82a902fa05b4559805f0aae01d41339018855b0b3c46642ab95b60b3c4fd405f82fa0aa40b681710f9e0b841de82ab00be12cc18185bd18ba10e429b87730bee1d8a02fc2a9156605c402f86bf0ace40a202fc17d1566017c02e84fb055a15fc3c18302855b0aa42b18d1c85570aa42b186a0855312142458ba0829315942ed4143828605240bb8478854301ec10c8848853b27b419b89ee84e714ec80642719aea060a130c1830c4e1a6a121c0cd02890136026809684431134219421594ca304a103c6e10d0215cc26f41fd866e13720efc6631621076e29a8238838705dc25641bf8b0a164c15741bb87ae0d520d0c533086905e61af805102e1043621d8dd682172a3c05cc3310d2502ae16889c6814305f425940638a6a2e4a02cc3a71f3d007602c829102f239040508e39021600744c08e3f17be2aaa02cc059003a02e40bc8e410216028471c801d00c639240558e4317be38fc0cc8a7a8157018c72481791c8204340508e3900b238a400e81fd015606840dd8e3b0cee00bc01a8e3f0442070a031c1791c8204340508e3900b238a4085824d11863954464806283772a6c1078f83090a19a20bcce47014238e402c8e2902f238fc01a810b0492392411e8e45061e04340fe80ab03760a4433b8e3b153631147c141bb857a172c092417982160924724823d1c8a0c3c1218e43049605e472a410d82160164714810d1c8208f41258249048607b47228e551c92390c71f8e47061e05e62b3822104e5043602c8e290376392454281788217042c0868e4103771d940508e3900b238a40f181e71c9a318c3ca410d821a01648788e2883271804035410d814238e47c48feb0c02407c08680050002401c0ea8796821b01640328e288217028471c80591c5239240868e41052a042a086c10d1c9205e602c8c911c51043614880a11c720164714810b9f12401c3009008814302840bc8e40814339340508fcd021604342068aad0a8e0dbc72a8e4f09d241220bcc0a11f9a043420680591c52309c274836f1c990286086801d00b238a40bc8e41184e16e430080a1013e07f46308c5f1f6e0e0471f8e4b13020664153885482f31804085810d081a0164714817903da38fc1c08e4b122a390c12191691c9905e602c806b1c51043608581fd015604340bc82a11c9105e600e8e4d03fa02ac0868291014a05e4720819309de25b472a419380b238a412486ef1c7e1cc472589150326390a0bcc1fd01560ab4086410b9c8a016400e824f0171022e2388144803b022c72080591c5243dc00e408b803a016471480ab18c2317c726810b09d213f427f84f91caa09042af8179037607c471f8e4705c624244c0854d1c920a742ee85951ca604f472783b908e6022a0ddc0591c5201a40178005006e00d41b58e4b1c7e1a9427281990cf6071c109826082f3157c371410b9c9a007412780591c5202ac4b38e3f006a07c403486090cf6195c0f2821517f10076722810b1c9a06ec02c8e2901560074727912f203e1ad40bc8e4300ee2e1472081db037e15742b383c31caa2a3412582ab122a07b471f41db827a092419541799c9a06ec00e8e4f03b605e472041db9c9a06ec00e8e4f021602ac53b85591ca905e6121813c803b05e400e8276837f02ac6458dfa803b042c0558079170a39040dd80b1003a017471c8a6b1c8e0c3c72482950327443483481de82f3042c0558079170a390472680591c52159c72a824b055607b471f817904d61a5c13741798ace39542b48c6118be176c02c8e2904960aac0f68e3f18b2390c2c08e5303760e943988e4a821739340dd80591c52318462f82070bb206fc08590e504ee39542ae81791c82335c731822509fe064c72783b91ca6160472182710a1216520c9cf2f225d05e610980591c52092c15581ed1c7e088472185810326076a085c1bf037605e4720810b1caa0aa480f8a9f065718bc724410b80b238a412582ab03da38fc1108e430b0204f408542ab80b2345471442a987762a0a0bcc1bf04d6176473184fd02f23952112cee1130208da0bcc0591c5205e472985811c862a1477041bf8376127413a8e5500b238a42ae81bf055239041128e3f1c8e0c3c72486d11dc2321a154c24b1c8e0c3c724813d1c9e0ee4729822d878e177435c86190a9908968898966840f318462f8cb703fa02ac10986dd055608941168e431c7e0634723830f02e2392412290a70cde33cc15441db840e394c29086f68377076c72081bb0ace)))) (q (q (ReplayFast.packedGroup 6 0x2ff2007c45b0036124c489818f001d006e22d8bfd003603b439d8b590e263c7c39b873f0ecd1cde7b982ef0e6e1d4a02dc45b00b5017622e805b80ba016c094401b88b625a4007c01b001e03cc5fe47658182118c09c46d18a661be2331c6630da11d062d085390e091b4629186d083b7024c0ed46d188b6144481946c38b4a1c12331c4871a2113e63e687e5125112d6247840a87db14e429243418c963d62153c04700e1091e22484be834b06941f642298e522534244809c818f1b445144025841601243b2896709d20d0461482291502091c01282a7195e12d406391651d41031e34680c7203e051c72b44b59cb2031c75842a78eca30a41a08229054e39d48b28e66854f01243b28247004a0d0454082290cc63abc1d18e931d6a18d43614025887201243b2819903c601c44b385bb09f22a0405280a3013e04ec02d810f054e040408481c907ce00b428284b5004a205a361cea31e0e043c1d186c91d05198e0cc81e304520a4422386631d1e046c78a46638eca06640f1829104520d042238f890c1a1ac4331915f1d05198e0248a81023633ec10987091e1d091e33182470236047478942478cc61d9461482471ce6048473642478cc6091c024819903c62a041148291088e3a241d1803d0e8218aa331c0491502091c3b289670332078c2748c290cc61b0c34686a31e861dcc08d811d1cdd1dce148813100391b0e3318765185239c40908e6a8cc7066402481e312ce13a411482470522031c331811d0242401c05e8e868cc70a4480380bd1d16046c78840c78d1a1dcc34f84d9209a031c1098708848f01243b28967033213a41a08c29048e1b0c3318e911cae3a9408e81c91cee13940ac8ea10bde1e6c346466380921d944b38199048e1b0c2748c290392136427286631cb23ac43b9c3a3007a0c7434686950679198e024876512ce066433181c90a0604841a0855f0ee60c445a182d513f51dce02487650bf1198e36180490eca259c0cc81e300c23adc2af866302363aaa331c1990392049c2818909056a198c5a146c380921d94038896709f206640f185bb014a028c04f83410276016c81d8115022e0a9c77c81091c6207241f38503096a3c1478b84bf0abe2dd2123c741048e3acc0908ea8848f1d941a08c292076043c08a81171c623a3473986c31d9908a63b28341048e1f3c67d82290ee5091e1238cfa8ee730a43b94247a1ae084c3b2819903c60a441a08c290fda091c405881f022a045c78b42479062091c1208ec51cbe3bfc3bf811d1cfd20c6418823b1e063994763811d0efe3a02418cf0b1cd23b2408e877f1d09207e3b28341101620c23f6c76512ce06640f184e906821fb4405881f10633a7c11d8ea6903f10e4024876500e2259c27c819903c616ec05280a3013e0d0409d805b20760a9c0848b8103920f9c2ca8505096a3c6c40bc4bf1f91202e3b28341049a091c1208e9d20763bea3f6c2910f2d1f3e3e78f09048e3bf23e7c23b04823c023cbc4130ebd18162d186048f171144243840a8ec73c6c20446638ec6198a073c0e7080d1d960cc876503c91e0e47388f3087624023b2c0490ec91dce86b823487cf173c2ca83e587ce0f94016476583323f923b1c30b1d591d8621d88f28ebf3f6407d4741842633ea1d6c3ad10011c9e2d088408def013c0e446579bc20b5432b46f385a60b3c3f646ef97b2303a373c3bb07251b8e03b8f3a8dbb10447fa44e1898a06d427046d1947e125450e46bb97aa300a292c39d0a491ae616e82db133d1a5e0d981b5126505a60b48c450ab11a4611d8fea8cdf05dc1dc8f85005245421f1c44d0212049c337802707c6033c2dc8b768cef0af4093467180e608c2337c109024e3b4c02380f28cc738ac08a8e9487af0f5c487465b84ee08c2171c59105c5195e16e881e8c6309241228ee48b1b0b7443c44af82ea32fa175c2eb095d054e2c3857f0b1a164c0a9462f9aaa189e16782dd102d186e0698aae8287050c23e4619943e0b3c57d46098c12270c16987de8c130b74167880a8c0b16942cf8a948b97166c34840ef96020b3c51340e781ce03bc01645b98b720882138c03704e1050601381408b670e7453c42c388ae0b0a2d4c2271ec90b2603c82c885af084c16b45a78a5a1bca2c2c26b1dad160622190508ae7116c8304569881e1b3a2b2c14f1c59158e15a8d2e8a8b16fc2a2401f8a5e007a2acc1731f25155e02d8c38851714bc1454141802605022a6c0ed207d15162cf85a88a4712241c24521850a3df20e1c477038514260298f6682c7014419283a706bd022e0bb80cd02c6022a27fc58519fd13ae1bb869289bf115c44844a59b1a171a251c52f0df1030e0618a388943093c38244738a5e09ac133801e883f053469443518a5a1aea161c0ef06a2101a0d5c1e10355030e06184a10586294c80d87e8818727e40618a51083e124c1618a5314aa16cc524859d115e11cc2898a4089430b0c4c98a52893b169c239c53d0cb63662173c45310bd0b0e52a841f09261d7c3b08f7b191e1c541708689139a0b9c4f2831705a20b0c496849d17e2129c2518472893b107c24984a5094211ce5118f5d145910862d988da883f1c644fc43d5898a3d621b3c449085d030e69480c30d050a4e19b8dd70dce13720c7c487170d030e26f8a5308e61d7c3b085090ad6030c4fc818f142a) (ReplayFast.packedGroup 6 0x4b6096880285131e9c416900b105109fe44e900b13c5095e2458171011e1c1c1738453176212d2096c2890b4a170c38a909f025a1d543ad8769091605ac26f895503d229cc2d285bf0a6619a412b8b3d213e0f347a6827f1b41095e12b8d8484ff130c13f870c8ed316942e18715213e036c0998b3c8eb7122c2df845b1236036c099865c8eab266c26fc48b01da114c26f816b096a29cc1ac8fb5129d04b62d285c30e2a1a243708289025a1d543ad892d0ed21c1c0f447698ed22d02496c289091616942e187150dc21a2409687550eb605ac53985bf08b619da3adc5a50b861c547cd909f0dc2036c4968133098e2ebc5888337168e129c4a94755851216942e187150dc21a240968b550b4a170c38a86e11622427c3ad89d8825b122c17380ed08a61d541e5816b096a04b41988baf16ce40ac23548d18a222d6c468850720162d5a3b4d09f0ed22cea4b8c33101b612d24a9c9db05b6254a4b6c25906622ebc43d491585b237a2412cde5104909fe13d827e91a70d3400c480390063492074c0f101d21e6a43dc2d51ab121be4e08751137d1fae16e8dda8eb706d414688d10266234a3a0cb1f0ea22b9a2f0c9150bc2296213fc27f13751c9e6c489e08e470b544f744a7835a0cc4294441f8e4e1d6c3a04247883e21ba0a0c4a7048d00a601481408c6b174c43d461b854a186a150c2410c69091612782a0834707b40d14195848a065202dc5bf00b514a639b85290e451f5e3eb87eb12561fba09bca9301850326064813692cf3dec405871a92b7285c1678af0928f0b4416d89ce9107220c7df445188a225a249dc93b158e279a49dc2cd184924ce16a8a349047208c56082cf13c124b65b0813316a924ae29d90369253030c4f18ff3149d246e33b8a7302d524566a080c2922708ac4cc48c98252209c55747d591921f543dd490f942610ec510490988762f8a3eac2d10fa91f1e16e87c6917310ec50e47bd85ba22e43de43f397a20fca413c12b019604a22d5c5ab1c12209a480c2cf05aa2b0a479cbdd1779239e6f78bb8919b0b6c16889c88f4323343d082db0f45233616e82df10fd0afe15f8a66913f227c16882cf122d227e49a82db1345041e08385b885af227c4e482d1125107a60f482d712e2246a464c2df11870b4c48c48bb866e2d3a45cc2db1c31217e42f88b5925e0b444e748af961e0c0a418c8311071227e16782db128d223e44782db1155224608f83149103013c029817086cf04241b3487987ca11e243ac92b05a2272a430ca0701860e0c517485f85b63c62156c2ad11611d863b088e690ab0d3c686465d8cba276a426cb5f08762d4a424cdd11099210622181ba90630b744fa4823859a0b544e4481f88fe176a40ecae512ce08ca35dc6bb17d111f622989b48287050c066847c902f205c16782db1101205e44d82d110fd201616788b48e87222c45345958b36173c1ec85948e7f11e42eb85948e77346c061468f84661bdc11a4663859e2c4a31dca470b8b0b3c5914287850e2ba22d5c2d905ba278217ec2fd0161136e06d9044893f08fc347440b866e2a3a1ebcf611fad096622083d680b7016c7e882d300b61cea0b7c315060605f4341405b80b61d9c8618ad715b2131c2cf825880b7035c55a816f0816430c24f82ef0806136c21c805a89b7169449b84931842198c167875113d9127e24f82e110ba1d0a24fc63b0b8a124c341416f93fa367c205816f0e8a127c16789ff13f6136c21c80ed02f1136e17784da893f127c0b7417982f2024c81f449f81ae2b520b7c9fd02de1cfc16789ff13f6269c177849f09b735c4061449f8872016c4fa416f8e8a2b5c5678adb14be26f456f85ab05ba09ec7bd88050e2a1c4c0b78ad309b610e421d8ad515a2127c48944db9f361d4445c8acd06621c8c1be8ad90a7640b20b7c689079e179473c84db06620cdc103816f1599202e29d873482df036c0b7463b88722b5456f805b80b6323a0b7c49102dd096612c89bc8817269c1678a5e880b1b7c31d900c83ff07fc4114179891e101420583db02f11d263a488c08fdb08cc11b80b504ed1f960ba816a81af123c17380ed08a612ec06b816a8f9f0b7441c47638ec60b7416f891c8ec71f6416d87c2801f003c3b146e3801e1b8a1f3c00f07cd0f9600783e481cf003c0734509801e14223e6c00f13411e6e00788608eff003c5f846ad801e1ab23b9c00f15b90d9600783648daf003c36b426f801e09ba058c00f016100b6007802c8ee3003c78d476f8eda207416e89d48edb0b543b5c2d90fb11da659c810d16791d9e16789f48eb707e412788ba8eb315c40fe47578a6a1a823a9c2dd10091d46767887488db06d4633416f81261c8c0b7837d08d91d163a287428e930b3c44f474585a20b3c48e4743927a0b6c4de473f859e348a39dc80505ba26f239bc535012608da39ac5fb20b615821f4c2cf0185009e01383e88cc70b3c4f74403859e27da1a3c337167509661cc88c0831f0a7c770405d868e100a007c757001e0aec007805d0eb502b618e833a801f003c3a1800f0e89016e2498912801f003c3ac401b83d630ca007c75b0cc61d5c00782b500b5003e0078771031e1cd405687690ee21d4400d81b51f3102b6245876f015a16642ed85330e921db412c87410a0e1daa0c7c00f031e016c15a8756831f0b743a8401b88b6)) (q (ReplayFast.packedGroup 6 0x27b42e182df0e2a0b4c0618689213e166448c853309be27cc1e78f2302ae0fda3d8c0e70186228c3658a130a0e27ba397c37706e604ac413872e8f3b0b7c48b478585ba0b3c3f847558f460b4c44d44d3924a0b7c3f040e78f3a0d3c3c285330342163c26984d501cd0b0e51d86cb146d039e161875501cd1eb616e87b48f4f386448b40e788ae039a3c4c78911511e763ce847d0f9d1e7623e8d4c8f330b3c3d2478985ba1ec23c2c7890f0a230c3dd478985b61f523c2c47d05ba1f2a35cc6b90fa91dde2df851c8edf1f1c3ee476d85be0b7448f476b86e611823b4cae50fd91d6e2de84bf08522acc159475998222fb232dc07700e6027c32d475580ee14c2202c40516211d3e58a87418d962c5a027c04f12251cf65768aef15e21b2c53147278f5a213c80587f68e471d0457746cb96b2385c80546c5954214720a1c14307260a0c057890b08f501f63ce873d0f0a1d3c3c4807d0f31196626284f48caf2bac21d8af88bbf29bc36545438a862f0c41543e7802e00ac03c83e71605150e5e58a97179114c642c823289bf173c40f44dd808e3cda1b0c05506c112d62728b68894f232418a401d806600c400e44238a7614e45f2441f8a7240c2205ce170b850fb63708f9b175e3fe4816425781da095a19acf5b09bd019e0338335134a0b3c52e433585aa0b344d1430988ae0d3c21a858f080d09fe370909f09ba15c41fb406780ce1cea085c7591cf102e621d875080cf07a405c810b0b4a019c2e187131e3e0cd205cc06704fe02e408585a50b860b543898f1f07da141c4fd8ff313fd042e18487c11052042a184c27f00ce042c2df88d318a90b666148e2e821707a405cc27f00ce31542d2810b1045019e0f4880300ce0b6405c84490b4a102c2e140b984fe124405c83090b9e2192184c06704fe0b6405c88410612141c59f440b9276177c5654347898e2a3c2538b10861316942e187130846107c5b842d983d202e42df8415100502e6033827f05b2019c13f88250b4a0b642e1871516de1b8405c8bae85b31124256427f80ce0b6413f8309089216944af895d0bbe170a184c27f0f820b6413f80670892169424584bb09260d1c2e187131e3e0c244af43478b7e2c2c00c8f5b0b4a25441a38958872f132c2a18f58866b0b546b68ff31ad109fe13f83350b4a170c3898f1f15963fcc49d4335872e09fc16c85bf066a14443b6439780ce0b6413f85a50b861c5425a83970a620b542d285c30e263c7c2058a0b1fe6281a205c5a50b861c4c78f87150dc2215c2058ff3148512d63708f5b12d90e5e13f82d900ce0e5c25a88210cae16942e187150dc2215c43d44b58b4a170c3898f1f0892122c58584bb09260c243918b89081716942e187150dc2215c80743978a5e09fc16c80671eb6096425a8f9f0cb10d066fa84cb0a860d0438d427f8d8a0e5c32b840b0e4e1dbc28385110b4a170c38d864b04fd102e41085a508151b1616c80670b4a16fc3628b0b0032170c2248b43168a177e3898f1f2056177a211cb5b13ce2dac2118b7c8d8b0b643628b0b16711b1616c83970b4a2c2c5a08347868e2a3a1cbc2d900ce09641988f5b1f761c9c299834906560e5c32cc6ff0bc30bfc01f42d992ae0b6448a882505b329fc16c4531859a0b544e042d980ce3d6c59f85a50a62170c0648507167e1c4c2f089df05b22dc22f0c71b0c963d6c46845318b4a2dbc2e184c70e2a1b8429881fd169114c670189d8896b110c2d288df06620b545478d588847132c1e78e0c85b3132c70683cf16c904b655e89dc819314cc3bb4067896a0324033812d08461da429882d9104210ec3ef453188461d5421d8b0b13e1108e33489f510aa24521f6c5a50b861c4c78f85e1083e24a2064c067025a032425a87a70a221daa064c12d00ce032425a834d0b4a170c3898f1f0b7e0fb44fd892b13fd0fb622d82bd0a0e17842a989290a723c5a1a6c5bf066b2c2c00c40c9825a032425a8334819303243ad806703d214c42df82bd069a11841f684e50d250fb60498213029a076c34982250cb103260968915105a21bc2df875b08c205342d2812d0b861c4c3628715213e12d41668a0f143a3d3409980db07da13a415e812701ea29cc2118ebf0d1a02fc06443ed8b4a283c2e18715213e28747a689ed07da27ea437c82d0eb6019c09682d50a0e169450785c30e2a427c50e8f4d059a273c2d285c30e36192c43783ed9c2a0fb2437ca05201622821f6c5c30e2a3e6c1f68a36905b21bc09684b5105a1daa437c82900cd20b62888066905316fc20a47d798521c3c11c47a785b21f5a3adc12d00ce1d6c3b4c4df18a91d6e25a8dc102590cd616c87e28513215400c4067825a0a2419a82d500ce287c21d8a1080cf16942e187151f361b842638a8f1e4e0cc402181ad0eb610ec0fe8a0100ce14a47e0475b8b4a131c7938a8f0086019c3aac9ef161619a645c8a0e866b0a240968335096a35642d284c711b2388c02180678b4a170c38a909f0e260b6441080670fbd0cd6334882280cf0f3419a813300ce1792334c2890b4a04b42e1871505aa388c0d688d906623e6c26382cd03d214a443744b585aa04b2173cd0d1ee90a26096828918aa10e42d280ed01ae12d41988a8f12650a26096828901ae3152144c12d18aa24cc2d288d906620b5468689f484ff0a2416e827f13cd) (q (ReplayFast.packedGroup 6 0x1c4c84f85fb1e3e07e2143c533056a10d476f858309aa0a1c4be80730f6907e62a28359217a3d341f98bd311e22f3a0d4c2b50b3211342de810905120b0c145410381ce0c34299830904be0ad40148b0b035208cc0fc815321ae3ddc1bb83730a8a040c1df876082071704536871511963e6c0818fc505590e5e5ec88f30cae1d8416783838186081448743598a8615844ad430d84be00a458580aa86131444014425f8052141c014825f01ce0ad418485330d710c2622b834f0b320c2421a858305860b8e087837a835314cc0d482328587163c2c482e285170ddc21a425f8586093c073802904be144409585450c5e1c1469485430876108a12fc6b90052141c161826b049e097c2cf85a110ee293a12fc5c10e3634a431785fb065a158429c841f05a62caa0e6cc0d01cd06a64c381a082570ad41f14029805210e40d485bf003225a45cc8b97065a2e7207ec2b501da153455d812a805306a416180e70b7e006407e828b0a6609a463e8b6d00520ad40768bf30ab2048a014c53318fa0d241ac85990b9e00a43ae83d90f6a1f3428e40f1891e03c40b840fd8b7e06a400c82c3049e039c148828b0a6609a463e8b6d1fda3d2c07e81cd209508061678b1c839b2e645458b9681fb14cc1098599206a137c10686350422016412f803f05f632140c68fad01fa197c0e6830d040219ac165428b8b7e06a400c82c3049e217c15f8a8b046f0e0c06141a98586039c1cb84d10d7209a40d0880116da0ff4299823700ee13440d085bb0b3207041a4836512fa435c2ca864d190a0a2c0d443fd8d7214cc1cb84d103420b0c1348801050a08da101c1090406112426e8128872f0b0c2df86b904d614721a0c2f1041a313412d42859fda08420d5c28503550cd625983bd0ad5080e224820285873f7c073428b87fa176a144c2b51da5080e084812683f70e5c16787ba81cf080c07389af059e29a2073c0e700ce166424582c305160a2429985db16c619342c4803f034222bc3858969026a0834858866d05e2130c0fd428b8406039c064889e8513227c101c0e70b7e080c145833505121bd4156433580ce0cd4145820306821bd639e85070de90d061a082ac8e7b230416788a88deb040c4638e99100902ae17b80aa872f1c5484f89828517039c23482c301ce122c2d285990b821c4c7b083350a660e5c033864d0bb62d8c2c4803f03420b84145870b12d23f5c09a820d061e19b417884c389d231321cbc7a9066b205c101c5a501ce080c1cb8067066a1ec417b853316c619342e187131ec21ef436840e9891e06840748ca0866b039c19a83978406169407385990f3a14cc3d880670c9a2d8c1cb85c30e263d843de9035059e1d3a1cbc6f50f620e5c21c80e7040609ec4b48b990a0e130c16787be8987302c5f78c7f18090e5e3ce86f504061d640d084d1072e0b3c39e43978b4a170438a820304f61e743ac81a109861c3426885990a661ec432680e700ce2d8c3898f610f7a0e5c81a83cf17da1b2c5f547bf8a0e1cf23acc3970f62039c033879d0a661664101864d16c616942e087131ec21ef481a86f50a66039c0338b630e161d643df850717151efe2df851d0aa6150c1b987051c6e07c477147598662170438a909f217a0fe42df828d0eb2141c5c747598a3a154c1b987591dc50e5e07380670f3a14cc2cc82030f6219345b185a50b821c4c7b087bd206a1bd42d285c10e2a09ec3df83310342130c268870d0b4a170438d864b072e0f3c5dd439797fe2fec1cb8bf68f7f16942e08715213e2eec85e8bee8f7b162401f81a105c21c2c7eb813520ca42c417847bb8e2a427c58290bd15d51d3e56a85070e9d1ed629984d50f36023c4be47b18f521e723d5c2cf0cad1ea606480e68f4f0b3c4a1479d84060b6c101879d00ce0b3c15f832d12911e7637a8f1904051bd641480e687070b6c85c42c3869a039a101c5a50406039c03386f50516030c4fa850705850a2e2998b630186166481a84df0b12193414581a1007e170c38582e10e260bec78f8861070623c450546f584061bd23c4c91f05a226fa393c92505a2271237ac06701860afc19688b4851728bc1968a328407039c2df828900ce080c1458503018631e438d82bf10ea192c1cb4469887225a2055c0ab124d0d06101828a81cf039c23482031a660a2c37a83410f791bd61a0846901ce080c699828b0f4d0d0669980e708d2080c1a0828b0fa90d06234850305ba144441d87a9107a0d0441f44698c5e11a4393878905ba26a406182dd0f3a166429984df135a0e0c3d586f513651eae28389a68f131ffc3e987f50f7a166429984df0ff20e0c3c486f50ff91e2628387f28e4f1c9c23482dd135d1c9e3fd84698f620b7407384690b4a170c38d864b10a21c9c283883488d31ec42d285c305ba1c6c32584690f56211c80588450a0e20ca234c7b105ba1e6469487b10b4a170c16e871b0c96402c167881309a2141c3d885a5059e0b6c16e87890f7e068419885c30e2a1a2484f85990a66137c41b83cf217a0e0c21c902b08d11e263c487b10b4a170c16e871b0c9621a480588670a0e20e23d8c7b10fc6030c3d887890d960b4c3dd89f48f63030c3d887550d961f0416987bb05be0b4c2df8c7d0a6624623d8c7b1018616943aa86cb0f6a1f063f385070fb11ed619882d30f6a1eee28389ca8f6b) (ReplayFast.packedGroup 6 0x138c1988ac9003e06b44dc85c30e2a1b8427180890872035c4b48a03066e283a044c01f035a02242e387150dc2138c0e9833101ae136417341d3803e06b426c85c70e2a074c64e856d059e1b845888722850f00ac6c041d3803e06b42e387150dc2074658880c281d3035c26c80e901131574143826b003e0c5c0d682e10112412c2cf8f7b1e421c5438986e10d023d8458888ff01862a8c13d8fd7051e384479384e30532074c0e88041017a13242a485cd0df50226143826b01ae0c5c00f84d915e6122c44084730112381c36b8682850f1364142c1c5003d035e06b8d3284ff0b7421641c18382016a06bc27f01ae070213fc05b01af1ae47bd871b01ae14d4694880b0c5e035c137c535027d096e26c825a84bf0b3c49a425b8a463dd212bc3b904dd08b679385a5154d04de17083d681af035c16e80d7040206b416981370b4a268a06bc22d040206b406b422d8fa6169410081ad026d083624a842484070cdc1fb4201803e34ca095c12b04060c620fdc1ef1cf506ae26b81aa80bb0f6c02e41f988fe13020d4c24d045905962e7873e81af035c2e187150dc203f65888d2881af16943c240c9819234e2042c2d30f4500a616e8798803f00a406b8201003d00a60fc80fd0052059404240fd83f206a406b801f0a560b3c07e8af483f3035c00f81c185ba0b3c40d41a981ae007c01485c481af007c01480d70cc63dec38a86e1059e231c5e38b1682cb114412b40d782ca035a0d0cc531b8607c46b240d781ae203a085cb1115cd0406370810a81af007c014847d0192035c16782dd100d035e7bd87150dc20b7416788090f4a342419b810081930b3c16e8810803f007c51f80c9003e00a45058a4701ae286c07ec33708d21292064c01f00b71fbc16989d2803f0324042801f01fa0684061805b14063dec38a86e1175e0cc47cd84c701d634344fd405b9ef61c54370805b1405068604280c9003e059607e802901d316fc07440fd810a09ac297831705c229c200fcf7b0e2a007c061816514061b840618baf098e03f20b2cf7b0e3614bc09fc26b1be61cb202dc857141d007e00f805b018503f67cd862f01d714ec292405b865a18ba00fc52f04d6161400f872900b61bfc86b82f1041a096c0f5875480b709ac7ef802900b61f6c16989be80b7350c19b805b179a142c4d98e07139614dc59640e99616147a073c26b1fbd03260148a35005203244b4845b13ed03260148d38810b0afc06480e7010a1ae416d82cf01d224f2042c0e7038203ac04288a91ef61c543708b250185021604280e681d7021449340e988ae03f2073c0c91ef61c540e0802901ce0b6c0b282db1ef61c5437082cf036a138c4a08337127d039e7bd87150dc203a407380eb114206a445140eb9ef61c5416886e1174a270419b878881cf03a40738f7b0e2a06840d98b0b027d03a60738f7b0e2a1b8448f892110fe03ac58581a881cf3dec38a86e10f4203a416d82dd01cd03a67bd871503f21b8407441f99ef61c5484f86e1123e248408680eb0256248a0e0c0291ed600a446640c9902e0afc01482d70b3e032416d8e610185032606481c0839b06d449741c185ee249a0d4c337034a138a064c0c90052021444c81a19ef61c543d0888f02ca0b6c45188a108d23b3a0b2c6e1110a21fc443810b866e042a080c5711cf10326064816508a625a408082db1ee104062298969020105960648029202a1a5c0d08165174a3fc419b9026834324e44b589730b4a0cdc54841658c7e1c6c0abc5c305b626e209fc6e105b60a7427141019fc21f42064c08500523dec38a86e10192040446682db174a2c2c14e410181923dac7bd871516160402097c33709c50406370896312c203ae19b84e3036a2472064c0c91ef61c5437084f905b603a65d282df0ede0cdc3ed40c99ef61c5484f86e11ea61d8c3b7845b01ce0b743b680c9021a11fc4a2892281cf33643e284e281933dec38a868905ba1db42698337079e09fc0ab846b09261c62042c0d70d7100a607380290192097c26881a10a66141c07581c106921664074864d09d206a43eb86d1007e04d417d8f2b010a0d02075c0c909a2097c0d085330a0e140c0148fed12fa014414285310466022413b40e98b9e1d741ec87cc81cb1ab443c40c9835207e412f80c9069e19cc07440c98352097c0fc802901ce0404075825f0a66040401480e70ed207e432d80c9087203940978353068a0d9409f412f97b22134479876105aa0e0a064c1010352097c0fc802901ce0324075c1a10cb6162443281a109aa16442c7853301d61e6c097816512f9032612f81a901ca0cc4064413f821210bc5598ca4819303240fd85c6820314440fc40e5835216fc14380e501da1b12072c1a904be0a2c0738287061200a40728439097e124c2a285c30e263c7c49d8101159503963bc853309160b0c07241018e2e36647d389090a8503963b481a10b061644075879b01ca040409f81cc81d7023c0758bc0861300a4143828b08b612fc249893b159634f439d42c3821216f41a983450ef20d9422d853308661da43ad428b8eee0a1e1a681a884bf00a40f441f9835216fc20a851c839b0c0415941a9805234ca081c47113d500a601485070052040c42a825e8207039c12f802916160c241868533039a0b84081824f019206a41438331072e15142e087150e36))))) (q (q (q (ReplayFast.packedGroup 6 0xd5432486b502ba3bac1e089ab07360e7c1accebd06af3f1c777421b81461e340408c71069105760ae86e8811b02cc05a8e2f04223bac028821b069e01940198e7d06e6100416f808d0969086e300860b0c3a086c1e34351881a109c3ca8e9a84373f3404182111dd602d47738eed1aee35e42ae855f1dea0dcc35f84e909ee44bc1fd88cf1ddd084605a8ee7016638bc77680a5006e1cc403284e90c1618741e3855d0abe155477a40839de63bb41088e5d014a020c7c486b107820e6c1cf83a31dde3eac775408384360d5c71780b71dce08ec77283510d6a1acc80f88fb209a020c7778321073e151c543838708363af423185591d35020e1a980831faa3b421a9c39b07460d4a1a8c0a51aee0f041e3839b073e15741a88eee86af086c1aa86b507820e6c1cf83a31dde0d4e77583250dcd086e77a83531dce02dc717821b05a33bbc1cf83570781086e77a83531dce02dc717821b05a20f1c1abc3550d690b461a98ee7016e38bc052853f0a820b4477583550d6a1b541e084990736118c6184355a0be3d2210dce2f1f1218047a442119dda02d4773821104363bd41a9c24122c9086e7778321016a3b9c0598e2f0a6e086c1a98eea843700dc161839d04361ad43598fcb03e21a6447d823b067a10142d943539dde02d477380a506a63b9411d813d1e5a13a42ae855486a7014476180b51dce02cc1a6834f044e33ba1a7ce2f077e439c768434d8c02181c3058f890bd618741a683c6842302d477382110c02182c7e6861d069e0f048af831b07361b9c77a4211816a3b9c0528d7704220f041e3915f0736157477a8351983a1b9c60c84fb07cd0d3e05a8ee722be3bd41e3855d06d613a43e442118bea02d477380a504763b941a78393005608421a7c0b51dce08ec77280b31c5e02341d388431dd60efc7e743499cfa0d147774131822e3a6a03fc0b71dce02cc72e8ec300fe0c2430b861d078a15740984309814a0e6c1cf8fab1ddd01fe025818107360e7c777832500fe0d742008e7c83031e3408e8e7c8263012c0598e5d1d8602dc77383491dde0c9408e81171cfa3a6c0ac807f0c2218343099011121a17ac0988ee91fd2060203fc30900fe13947684349816639741cf8ec3016e3b9c1a48ed10076020c10e86130c2e18ac2f5861d078a0d3612a81868693139428f8459071d0d160a681511d7a0334661434197523ba2186c4770ab105a60b4872486130d7c1aa839b0f1a39f2183c6b10c8a061c12e83c685f70f0435a901f20be411a0bfc093076500b61f2817f00590bde198847485e322cc16e87b685cf2ca41678a4c85bf13941ad41eb881e15a421f86a283af11dc75c415582aa00e405f82411fde3f0c320904d02720204231839b0721000e27785f3000630f202fcca900bd074e3238fdd0c9240440608ff5027210340e3c463095506ae80e81ab148a3de449841ab920a29144c741799b8a030a0a4c1ad003d04d64f882cf15a103c6288850f003203c43a982cf01e3143c28880191a3d007600e8064819721244354091847a07ac0eb408f8746017630b861d0c221a6480f831d0d1a0f0c19e84e90aba33da01fc0cb0d0a1422007c0670b760174033813509b2003c047801e801f0174076813509b205e421c85c70e2a1b84007803f0662024201fc48f08120f740b5400f80ba03b4033813501e213640bc84390b8e1c54370871b15e6123c05787e51a2e00fc0a48091066210241ab800e829314bc247859b0a6e0524396873a82f3142c0bc413589b2071400f81e88123138c5d781ad0186007c031c2d5036a235202ec35103a60244431852d091e13645938067035601742e582df0a1600fc03185f9038e04d4355829f19090b7e68980590a9906ae01581e10356305c2a78500812314b4247859b09b2162c2c98091164e019c3b881e105be30b428042df8a5a02442478b270ee206ae0318f3d038a06aa10ac21501121aea168c3a31e621a32161c39d0781067e1c58fcd083636546af4027804e067a15fc5b706fd0a661de8500851711547b641238db6048a12fc5cf09061d5a095c44912d211f409541cd84be073444a425f836606dc458425b8e86222c0d98924846f1bcc4e882dd1031072652580c2811f166c2a68bf3011e08ac0e48bc50ac60f7429040f1811e03c20abc0af0ab501de03b867080cf0224033405d80ba1dca074c53b11e20fb4395408981ae022407488e902ad08b61bd851e82df06cc40b40e981ae02240ab80e90af6162450440e981ae02240ab80930a6a08b407485bf09b208dc0b782250952367403142378126084c0a6851f09d6095c18382371411095e1b98692846f314c63a8c88845b024c248816d211e21720e9c52d1e9d055e074823703a61c547bd81571311074e26c86e1034a2c420b7c7ab0cd103a6074825b011103a606b8089095a308421c849302de03a42e387150dc20b6c0e98b112171074e26c8e1d209e24dc12f416f8126217402f8e0681d3035c04484ad087226e42e087150dc2308429687790922030c0b783ed175e216c29b833102ee15ac12b85a68113007c0d680d7011210e40e980e9045a035c7938f5b0c0908b62b685c30e2a081c4b88bac81d3074c07482cf15c6074c00f81ad01d20b3c116856d0b861c540808aea845b358c11641d3811210e400f81ad01ae26e42e187150dc2) (ReplayFast.packedGroup 6 0x2cfc3ba896480bf011c01f808300be3bac7788e2f006e3f2420680650c023f3428e84e906da3bb2041c03f1dd600ec0418aff054e12ac2318e2f0702180432a8ce91dde0ee453784b281073bcc2df8ef1007e3bac0f58eec807f3bb401f80831de20234779840f026902360418047007e3bc47e48eed026a0d6c15f85de8107020c1cd8047007e3b0c0898e9b023a38bc2308eed0f2a106c779808d06c20c9c194832508de3bbc231881518e205dc32a84b30d620ef41e18ef51b9a1a2a046ceed08c2143c15584e50a0a3b447db86010c06417c7e6904d011a3bbc46781c31cba3bdc75e408d9fd644bc29f85531de9020e08e8e2f008e00fc0898e9b08c210e477680550662036c6bb8d79174e0c6c1928eef0f2a106c20e841717160fe435e86cd05be172476886f1006a3edc13c86010c0615d47e6865503220dac2a584cb018211ac1c6403f881a3bb40418e2f007e0e6c1e086b5203e417c3cf403f9dda011c01d8ba7064a3bbc01f85471cba1a8c40085eb22163b0a041c055007601c2023c04701da20c202fc03b054d011e0238ef100be3bb41bd835b1dda017c77580471de20fac363405f808e3bc41f5803b06960ffc1a183771c5e3bb402f8e5d1bda013202fcf490c0e182c2f5861d00be103c7798ec313560f0475e839f03ae3bba02fcc510bda10f2023c05f0736011a02fc4011dd60fac08e8e2f006e0e0430185e9015a3bb2023ceed08023bac1f5803b063a03b408e804d1c5e397401b838107463194301403fa0e23d2201ec3a3055100ee01d8e5d016638bc05a8ee71d8600fc772803d044e0efc1a6806a807f08ec82a86911e5a17ac82f818704ba01aa01ec03d007d00ee761805f07821adc2f58183008e39f4761803b014605340a8818080bf0e8c1848eea808f3b0c01c815900fe3bac1848f38807b069c107403b88c600f40238ebd007639740a88ec2807700ec01f8463008e120475e803d029a3b0c0a78e7d019e1ce2023c03d029a00fc0518cbe807b3b0c01d8ef3007e017c77480471d3600f401d898a80ff0e8c30785ee80bf060c01d8ef30c8a193c369861d09320f1c2ee855d0e423bd2023c61b081a00f624b86230c9e060a01dcec300763bac01e8e2f0702181c2f58183008e397401d82111dd5011e01d8eeb007a38bc1c086010caa017c761803f014605440468ebd1dde03540a2846319d100f602f803b1d8600fc05180b31cba00f40a881591d7a39f406a8145008e03cc08e88de807b00ec77580b31cba017c01f803d0bde1834054807f0c3612bc4498e9b0eca3af203fc0b700be01bc03f405f829a00ec775805f1c5e1ba41af405f829a00ec7758ec3016e02cc7738e5d074617bc30986170bd618743108ef500be0d0203fcee71d863ba41888f7e8077020c71780b31cba00fc76180a3007605340a88cbf1d7900ee0418e2f0166397476181830c9e187403f803b064a027e777839f078101fe76180831c5e02cc72e80b71dce01fc388403b8166397401f85870b26027c6bb8d79007600e47688e7d019e155a046c1590309020e01f80611d860d5405a8ee700a2020c82f869102a63b92041c061007e0d3c0ce8a7c80ff00fc109821d04323b44772819d041d00f6206807f1dd600f471783810c023f343678eec807b3bb403f8eeb0166397401e83a3081a1b3c34f88fb209a086a03fc08d1de201fc0418e2e80ff0dd403f408d811a10e401f85870b2610cc76180b31cba02dc773804b081a00fc2c38593013e35dc6bc80d31dda01bc0878e7d02b200e45da8eef064a1ab42ab81a7048a08c44b289690f850236046803f1c5e029474d82a5132902967618cc71d86103407d80f90522000417f83051e4902367618ee9011a38bc05b8ee7061608fc7de408d811a397420680311e4a0194300860707163e242f582e91356060c07d8ebd029a1c9474d408d816602d47178ee71d860c2c18384f081070d44776403f811a0d2472e83651dd601440aa8e2f016a3b9c0418d771af200fc0328f510c1615742af861d1dea0f0435f839b156213da01fc08d081a0d9477581551c5e020c04f8d771af200cc01a8e7d1da23bb43ca8e9b085610a401f408d8692397404681551c5e3b0c05a8ee7010607e40358307014a3ba2183c90d060d07e61a48e5d011a3b0c05a8ee70106181c2f580a51f1e3ba2052c0a5112607e4050436586920d7e1088e5c86930d2476143579aee35e42ed434982aa38bc018808300ca181c30585eb0c3a26ac75e83491dd60f041cd839f06ad0d260aa8e2f00620194305861d0c06413404180a3074617bc161878d069106161a28e7c82ab3bb40598e5d1d8602dc773808d1de2020c0aa8eeb06be0e6c1cf8eef064a3e440eb84631d7a05440c28565027239f40608352830b190c32080a90c3a3fbc32283c704aa06121afcec3016639740468ef101060f0435a86b3203e23ec826878d1cfa086c002836906b7104c1a9c10f1d35086e0598e5d1d861e3473e80a30102086c0a6815108c606061218ebc82ab02cc72e83a307821ad480f86991c6633ac74d810f1cf902360468e5d06b6055477583a3030105561ad80b71dce023472e8083014a012c1ba835f07360e7c777832503ae0d7475e84011cfa05541a98ef486bf0d6c0468e5d03033b0c1e086b3209a06021adc083011a3b0c1aace5d1c5e)) (q (ReplayFast.packedGroup 6 0x397401d8097029a3b0c0008e7d1de2007475e80bf04c1007600e8ef308ee05dc02f814d1f5d017e778804b1cba007477983b908ee30d477580011cfa0fc4020805f1d363ec4761405f803a0c34779404d8d32031200ecef1000239f40268ec3030619248088e351d3605cc0c1864f0c3a191403c837d00760f1c00e80b0809b012c72e814d06fa002c39483a9129a14d41ab404b800239f4004c15f001100f60008e7d00730564004400b9de23bbc0008e7d1c5e00cc0328f510c023f3400e800b1dd615a4776401d9f9a3bbc1dd8eed1dea103c1b7853f1f11002e71780011cfa00cc032860b0c3a0f041cd8c3108c638bc77880011cfa00cc03286010da63bb420784968013000473e8009017a3a6c05f8ebd00f605a2004c0090116000473e8039001638bc3728f4918ea0e6c3018213058a038c1f5801d09ca072a00ec213007609d402f400b8012002c778801d000239f401c8eed007a0e6c02580e30c4a18b4054861f009a3bcc207843c809b0c940008e7d03ae01fa025c03d07360024025801d064a0fac1bb835c807b000473e80391e7100760008e7d00723e04777400b801638bc0008e7d007201ec00e804d18e9002e21c80090662000473e804b06ea3b0c08b8e9b1dda002c777832500721b247d8839b1961002e01c839f0642020400586110c1a18a480885cd0caa03840b3827d0712105c20e84cf0ae9002677585ef0c2218a43748e2f000239f401c808d1de200241f7803d01c23bb42f786110d32407c30683a3063a1b3c346833d09ce16b40d7827d12ed00f60008e7d017a04c2004c5ef0c2218a401c803d0012038a046c5ef0c2218a41f8869b001200f2045c55d04da3b0a03fcf911d7a118c2b28ec280bf38bc7688ee7077e40ba02cc05f074e00ec400800110fa00ec1d3880100fe121402c407f80760e9c5708051064a0d8c299835680bf0dcc22188ce809b180c16286ec808f15a47fb869a807f103c20d81311de1009e0008e7d02ee3b0c75e814f030500161c088bf05850006776807f1de20004775803f00be011c1e08e2f0d6a043c80f8e331d35000603f8001009a3bb40028eef074a12fa002c03f007601341d68e5d000211fc03f8ef10642009c717810f1d36104c7618369000a1a8c2ff81511e8617ac75e874d030e090c17481751dd1009e01f803b009a0eb472e8f490c161874013404d80fe13040004027809a009c1e0408386ee04d2026c03f00764504026407f800204747178d791dda01fc0238eeb0802020c1cd82fb078213a435a905f1e923edc72e8ed1075e122427286a10a35020e0238eeb007e00ec4008ba71cba0c94168407f88b60002023c03f00be0e0445f83c0807f011c72e8ec3029a060c324864f20be18747dc803f1c5e01ac7db9141078e094c768804f1dcd011e0a6803f1c5e3b0c3578f48807f3b0c08e8ef1029a3bb41a980058306104c0028644806319a451e4027873e3972000c07f1dd600fc1bb8000800b3f341c58369001203e2000cec301063bcc03f8eeb011638bc00080051cba3d2401381290c1605ec30e8345013d001601d80731f2a01341cd83a71dde0f0435a86b320be23ec032806b1f6e0014768838917ae089c3a58ee70dae0c1c77440019c5e3b0c0418ef300fe3bac045814d004e39740c185eb0c0e3edc76880010251009e0188f490c06181c82685eb01022a244d5839b06b100060a68e2f01063bcc03f8eeb008e00ec6bb8d7902c219e475e81830c92191c32785eb20be3f7430e8065000204e42318f411dda31441e084e5081a0e6c2d481c5004e013c347408381163bc4046814d01063a6c0878e2f1d8602b42078eec815b060c2f58c511dd9020e046814d1dda020c761408d9d86022c03f8eeb007e02341bb8128811b01fc775803b021e38bc05283c7078215741cd88011cba00c47a48f250c020c140468f88814b1ad435b85f520be17ac7a4806b1f6e061c72e82511da22f5c773407f81163bc40568ef31d8601fc74d810f1c5e0e0413880bb0c1501fe20880a50936125c231807f1d7a030436e869d0c7202ee0a6861d00be0f0203fc0cd00fe017c0a283c102ea1ad42fa8ee920220bcc07d407f829a058403f8e5c814b17c431186b70c9e0f040528182815b3b0c198808b007e02b41718e9a815b02b402f80bb018b1ad41e040bb81163bc480f8e331dd902b60a681830c8e41342f78e5d02c2074c75e408b81163bb2052c14d00bd022e01f83730115028e01d8147047e3bd436b8ee88117044c74d8ec3023a38bc3ca841b1de600fc226803b1dd600dc1c0831d0e621804301905f0716057472e80a31d7a058404581c31f2a027402640a38f2a105c20e80c1218e152c14084cd0e1a1114343877d052d020e0cf8fb280bf00ec1cd83a3009a397201fcec300be011c05181131d36020c227803b023a38bc01f8eeb006e10e406d8d79070204d43008603071617a40528f95009a1ce41cd80bb01ee16c40568eef07521d5a056c655063e16cc674833d0676139c26383cf1eae0a045ca40a59dd6057472e40a380be00fc775814d023a09c4717408d84aa09dc773408380be00fc775811d1c5e12f401f8eeb00be011c08e8e2f006e044c74d8461081a10e406d80650c02180c1c585e901f603e400480c50a3e136419f83f50ca61c7478e8b9a80bf27d416a82db00be) (q (ReplayFast.packedGroup 6 0x1042ae8dbd0b4201ca020c8a900be28f40208a35135e1b2c0418a3680bf010451a80598a2627d2020c9af1b7a022451e808d143a017c51f85b1012a280c26380ab042614ec10689f5145214340328a370082016204ac0ab0a6a123451f804f05de03a202fca1d00be280c4fa80ab04be14344548a37147e031c24e405f932e131c6de885705261b7c21c86330842017c454408d9b7a022457e8a3c8117140c51a40838a0e27d2039c5c30e263c7c51d8a37147e2a6429e807280ff28dc0278d491c2216fc03f833101021a4c26c81a48103030c2638a3d147e05246b1407f979a28f2032c3311b22237a02fd00b146d0136026805f138d013e032804f1635019602689c700a2017c589405180a201364e38ad50096145458d850b0a222c5446390631625012e02589c700ca0132039c2e109420c4a032cb19060a0a4458b8b1d1ff614ec24f8f2080bf017c46340338066203a025cb1b138e16dc16a804b157d017e2df805f162a141c56a405f809a019402f8b1880cb2c6c53481d5015637d41358713026e0c5a02fcb1b0e8229a2027c04f0bc6012a02ccc6d0dc21c0c36f8f1f0a7a2a6464c85270ac101464e380890099012e02588da809f271c026c2d5157d012e22f8ad4808f14f47d0404582922c42020c3d512f631b201fc32d0185008e7708981046500460118011141900f67b78907132206c4523403b8356354a01ccc9b01be3592019c4910a6a05fa009c01314b23dec3898f1f139e00cc5178717165a3e9424989b714760d9c512401394b2004c0e4850713f500ce00985991476251c26f8533125d004e51d89fb006628940098a170876290c64a8715213e375c2918a068067290c51d893b0112009e15a812a802711f451d400b951e030a004c5a1081613d2003c8a50366248a002c48909160802000cec3007600f472e80051dd600041cd8801029a060c00486488003000473e800702b63ee2003c0131d36001c004ceed00123bbc190905f203e000473e8369001615447174007807a39740028eeb00a201cc00384930012000473e803b0c921ad40c18187078a05340a78255012a0eb475e8ee7044608ac0688da301ca312423c40138076009c77380130aba00cc8088649117a061a019c0011cfa02f401980068027000473e80bd0026001a013c0011cfa02f4003802700270f1400986b48067357c7764027800239f405e800704aa061c32480139dda40446af4005802600f472e80091dde001416c40139dda00f472e800700123bbc01d832100263bac1b98ef1081e0da4351901f0bd61ad40138182802700247778321073a00141e08e2f0d6a002c80f8368801700fc003c0071dea004c774800b1de6000401d80330c621b8c0bd812680673bcc0038ef5077a000473e803b007a39740398fb9029e3af40bb80b0800f001c01e8e5c800f001c77580131dd2093401d90531f721874013c14d22822002003c00b1de2004c77480091dde09340138e2f063e000473e83f100823fac7e18f890c521a6481e864506760e6c1d08e5d008a1ca455d814d04262ea434d8ee7000e2a741658ee4804f3ffc1c040139de6002477780011cfa00ec01e8e5d00e61b5c77a80131c5e00cc00280651ea23bac300860b0abe0144333861d1dce450404c8a9d009e084c7728ed1003b0634165401380163bc40048eef000239f477680131dd60e74026801c80270ddc009401d873a33aa009c03d18523972005c0011cfa3bcc0098e2f00660194305861d0c0202a41c5905f00163bb401e8e5d00a2009c74d80bd01ee3e2400e817702fa3af477482ed0295009e779800b007a39740288eed000239f40098e2f00660194300860b0c3a417c0bd801d80e6002477783211f9a0dac01d8f89014602c477383bd1dea1b6429f8ee5003a0f0a009c00b002600ec5b6400b80123bbc7768321004e3bac023800b0d6600e41b583c91f861574274853f0d7e3bd2023ceeb00123bbc0008e7d073a00141e08e2f0d661adc82685eb0f1a3974885822880730024777901f0d6a0b0a005c0091dde23ec00540279dda00247778001004e39f2009ceed00123bbc0008e7d06e6116c0098027881a109c2a380591d35004e77580091dde0de471783810c021954005c1c719d100260008e7d1d86002401c8e5c8013017c76180091dd6000473e803b001602bc1dc83bb1dda3bcc0238ef5030605340a78729012e3af4717801307021cc405281450c020f1c23186d30a7a1262005c0091dd6002c0008e7d0096009c20684271dda3a6c36780599e8a059a013c04b001600040138e2f0e52016425b816b08ee401202cc0271c5e1ca40258001038605ac2428b02804f002477583810c0e17ac02580790076009c058404b9d86000473e8217008f3bb40048eeb0c92417c1c08e2f203e3bcc01f86ce803b0e6c54e40179abe106c31c86a70d9d00260008e7d002e002472e401780160dcc028803b074e025c57083251af20d7436881628017012c72e800b008a005c7798ef1000239f401d8eed081e007404b839b074e3bac367869519d5007600b8ef31de23bb4207800b000239f400e8ebd017e012c72e814d008e3bac02c80828017005c779837d0015005e00b804b1cba017e1d583a906ad005e0008e7d0772007475e804b1cba017c00b8045072238bc2318ab91d85017e76d8eeb0096) (ReplayFast.packedGroup 6 0xbc41e682db1c4e225c47180930449000605b804b011616640758021038a159c02c8c3f000237546f18d5303da000a02cc04b016e022c2eb859901d60e1402c8021038a159c1878119012a007c1cd80d10aba351c0408d6a812b16640e285970356031c6a38d57052a333202cc59901d600840e2856700e2165c2cd8095019e01940898d4701120162045c04b016e01c42eb859906f20e140758021038a025406a85d7070a022a06ac5990b3600ec6ee808911cd025615a8ddd00ca354a025c0b700e2175c2bd85770afe047c18a804b06f214041c280a1012a0ac46ee8dd51bbe043c20780d4812b01c418a80a10af615dc2bf857d01b2377c16481650129012e038811f0ae602dc28584e90256012c253412b8b2e166c3b58c3f1ba604a63988dd4823f175c1c280b7061e13a4038857b0aee140429b808b023e04a41bd8891023204ac6258cb519ce360c6f582950f0d04ae098812b1afe1cc4619413198861cc46f3412b84923d7c82986010d4e1a341b59119188d04a62cb859b0ed6314c6c58df11c160924380411f8a1601c412785990b2e166c21c80650dde044c17b837a811702dc18781150e1e0de408d808b023b33b46c58df1197a0a541248446811701c42cb859b0afa00c404590388227239c60040b78bae0e142cc8051016d041e3be8e2080cb166403240c78b32165c0e281ab007630bc08f8119018d03662eb857d062a05f40ba80d91bbd039615a803b04d20bf418a40d988f6025205dcb37166614ec59740b78b2e27a204ac5990b2e0852038c11300e100ee2cc8597038a00ea038c599012a0714094811d00e2165c01c81ab050a1ee429181a4807300e46a9409580e202ec04a840d0afa16e422680b6812b02ec04a8675025216642cb85d5089a03940f18225045a03640498236817704742cc85970175025608e85990b2e02ec08e812b003e19d403881290112041c2cc857d089a03946d28ee109261cdc38b82470a760252095c11d0112041c0948071049e16642bd89811b9214dc790812b13620bbc4e4412b811216641678fa11641041e08e812b0112166431d40e5823a01c42bd85770afa041c072412b8b2e296a01cc40d0b32165c2be851f0b7211340888038825301c4093c50b00bd047608e811305fd04762cb8113022f0af46e78599020b041403382ea822715f403881090b72017a068c599034901c62cc859700e2145a066c59701a201fa038c071081a16642bb85970afa146c1bc8433016f043c08a80d48103092c17240718b32165c28d8599004202dc0e2808100e2175c2cb8385019a06ac02c8d46819b008404480cc819f16640e28d651b16314c71081ed006a092c80040cd8b320b5a05bc08100e200842cc8597038a0af44ce80011aa607b4441408180e200842bf8f77194a0ad47d4407180e2020422685990b2e146a038c5770afa079405b801500e2079c08482208103008404081e6818f33343c38c9a8103033c76940659d82119a02fc08100be033455a405f80be031c6cf405f93fa019403380270e2a1b844ff8ba300be2c42063c0c700ca27f403380270e2a1b840bc8baf0662167c7cd8745068e27b414e8e970556344c2c584a2818f01944fe8179098e167c1cc874881031d9c027406580ca044c4fe80c301e20aac3a489ff0102031c4ea411380ca0b3c56c80f105562ad4063c9fd065a430a02fc1b50e910146411805f00a1031606280c681f71224593408b887216fc08d8407011503e618788c8812b0254438404784d63f7c02340919afa156a023c53304d615ac281815706062172004c53d098a0a4400480471c223c8431b809081ef08fc1ca40cf856a07a2013c0cf01ee042415a80270b8e10e42e185a10b3a3dec5ce8c09166a36ac17a83df07c206fc27f84b103c23cfc036828881ef3dec56540d581aa3772050c3bd014103ae28b80990a3103a65bc88bb16b90396226877f05323692071cdaf0185035e06b872681c328bc1678b0c81af0b6c3d340d581be32aa069d0db00d5032e16e80ca8133117c04c40d1836a0ab2067c08d0b8d033622e8098818f275c16689be818b0b3c16a8ab68157084c05540bf890e02fc2c08441037609641958f9f0bc2219205fc5811eb602fa060d0e9047102fe41780d70b5502ee135851e8097012c00c40af813234ca025c2cf009502b622682088153015c024837a814b32ac65685da811f023c38440a383321bda04cc2bb0131020e0fe85710405001e0418007143d020e0da8082813f09ec2d78f611c1a0a6c1e580f5086502662f1837e812f1b5c18b408d808211f40468609011a10ec6a2409585ba004a046c4690081022e3d58030810706c44bc408184ba3fea03fc01314ad01ce16a87ea80cb100c56b405f859e006202ccc071549010600c8033859e013a00cc041147a36f40198a3b0032017c044808a8033010451e8dbd006628ec00c851100b100660208a3d00be36f40448a35101e010401980191475017e0558dbd0066039c51d405980fe28d2020c9f50066145451d4033818602ac02c8a35098e28fc29d80330c7e194439a8baf0a6a03ac50140339b7a010402f8a3d056e3db421c8059146a1b040198a0313ea0a2c22589971bae2872019c0ab147e01640198a3480bf016451a80ab1b7a16fc040853512ce28fa02cc08300be016451e405f946e)))) (q (q (ReplayFast.packedGroup 6 0x1adc2f5802d006e00d460f403781be103c625403580023e72017c02f00be008c35a86b720be17ac1c08fb71e92154401a8187192e044466440358b32166c6e98d5318f61cbc0e28287012622b2017c3050bae10e425c82d51b7900b62cd89971b7a308c61f81111856307c06e818280472dec001401d8876037a001c00300022ecc274801d005a008c61d8d971ae600dc6494023805a00745d98003004600bc01a40379fc6064a017c5d5000216640e2868f0312005411a82871a0613a403586011fc607640174035803a17540008599004607143478189046a00b45d984e9000630cc0ec86610d4e00da016c01d176613a400180010b32175400d81c5046a00b401a8c370072312c346901f0d2100e62cc82870b36311c35488ad1896313c1cd8f31225d00d62ea80010b3207143478015046a0a1c68181ef005f13a40178d7f070218047e6868d1b0500be2cc859b0d5222b46c18d87012644bc07986a7005e327a016c01d0baa00042cc8003003607143478015046a0a1c6818bb309d2166c61d802d1b7236ec35488ad1b7e024c89780f30d4e329c017c60b0aa100b627480010e6236ea00ec0010b3200740e2819b21ba084c3bd8057005a30ec63b82c71b7100b6016801d03361dec02b8599038a084c86e8003005e07bc63782c71afd00be00e90dd03361dec02b802f0b3207141098597007100b600e90dd03361dec02b802f0b3207141098bb30006165c01680350073306c623870907460174625403589d200d40fd8d7e806b13a47e786010c063f34826868d0e12320a016c001187631dc6dc83331f9d007600080231a9e000c6b98c3b006a165c00d82ad176613a42cd801d0426439c0d1818b0c02180c7e68fe30bce31040dc86c304f623b46dd878f0d1a0dac2d883cd06463e8a011c00300362ecc27480010baa008c0168c3320de198400e86a7047200de625912f0d1a0be2016cbb30006006c01184e900021754016801d0472360c87386011f9a44bc3468d870d5235fa016cbb30006006c011803509d241bc7f1860106e1008e27480030045006e016801b185e07bc6a3401b83e2006a016c0011876353c0f68d72803b2ecc27485990b2e000c00082ad003a30ec6a78d730346439c0d585a50c021c147f18c40803b13a42af801d004730bc0fd8d46803b16642cb81ab007a3c8411f8c4d200630ca001c5990b2e145c00e85990b2e008c0e28003185e13f462d855f00fe0ab40e681b11319000e011801d000613f402f85970b3207142748373005a157c6b58e2103e200d40d580371c2610ec3c740378b36214c451402d855a07c46b280390bae165c2cd83850ddd000e2cc802303d20c140e2801d09fa000c274802d1c2638146b5868d0f26235a016c5970482157c03f82ad03e235746ad868d0d4a19ec16d82628047084c00e84e9000216642cb85d50afa008c27e851f18b6157c03f8c3f005a00ec1b98c2f0466314c0668ee1182a0a8c59a808c805b157c1208c4b188e1a34352867b05aa098a011c01d0b32008c27e8e130abe0ab40f88d5d0076028c6fc8c8307460a82011c4fd042600742748599005a008c70280370d1a1a7c353904d0c161c2446b8c8d014635aa011c01d09d2008c3988dd2804700042ea8023053e04c42af824103520a848109023027a38041cd831b050637f2016c0010baa00ec11c86a9005a35ac70d803511ae1e4c897402d8482157c15681f1027a358200ec4e90002175461d84fd1b76372c025805318ee00741198db1031e36d41269023027a010c6dc401d800213a461d8dbb09fa372c0298c770096353c2cc859703d206ac00f803d073600b43988db90d5236fc8978ce50d3e365c81e801c805b000461d80351b76017c274802d06e636e418e868d0d3e1a9c2f4860b067a06cc034402d800230ec6dd805f0b3213a41bd86a91b7e44bc190869f005a23ec20c896f0711014e000804b1a9e16642cb85d500f608e40f481ab003e0e6c10f8af6809700042cc8597007604ec05181c51b7200bc63b8213011d010e3548dbe8077015c09d402d806a13a43c84021800201dc2eb857d1612165c2ea80fb0ef2080403e40038006311c0218c2e800700dc01a8d5a8003017c33a8003016e0ad400083150cbe048c02580530042007c29180408043000c05b82b500020c5432f8cdb02460a4403885d70b3215ec2ea857d01ca00ec01080eb09d207846ea875f0f2e106c6ee8ddf08b60dcc1dc84ab07620cbc016814280a7005402a806d03ca374c61f84e90251012e029813a800700040e78071049e16642cb859b03ce3b844c08cdd0a16000c02580590ae6018450c8a27018600c41e68df70e6602040d587370b2e08da040c1df03e501862cb81b51ad60b3c05d40598096175c1c285990b2e3002025c003049e00040e780710b36181404685c10e3619940f98715213e02dc2cc808903ce142c2cb804b00fe2f845df828d0265012e001824f0002073c03886050baa337404685c10e3619940f981f5006a018405b8981003e166404481e70a16078c0c485d71f6e180c82f85e700960dcc1db80b504ea084c12b81bd048e0b747fd8872809701c407c81071be1000e00081e70a1602dc038824f0bae165c2cd82ad070a1e0c00186050b32022438289070a76240a001c59b00e216642cb85d511da22cc48288f71222) (q (ReplayFast.packedGroup 6 0x3840ee80070112039c00a400f803600440ee80070112009c38a86e10006005c00f81ad16222fec5fa8bab001e04045db4017802e07740038089004e1c547cd86e12182167c001834701c5006e00b801103ba001c04480e7145d005e0ee8007002b005404440118022005a00ac0270e2a1b8412d8b1112fe0742008c01d03ba001c04480270e2a1b845e38dae800f004406b81dd2182000c2998015003a0b3c00d800711f100760ee803f2181001e0ee90c1002a14cc00180070037000481a832d116d001e0ee90c1002a2fb4102800717d5005e45382cf1189005602380e080232c1c1678a2a800f141c02f400380060b3c6d44003901a0b744e24001800e006c21c8011000600042eb85990af615dc2cb85d50afa005408d856b0982145c219850100ca00940fb4007802e006c21c80030bae04542608006802f004400085d5002d006e00e801b0f71007600880308037004400085d50ad600440118e210002370c12080030b32165c1bb8e0b1bfe145c2749022802f15ac3dc40118006005402f81150242046c00d83771096004400e8ced1bfe387c05e80168023005400181210236045400d805f109615f42bb8b910bae12ec008859719e22f6a00dc003002a175400d8599038a01243bd811b0002030408a80b30e3e009402f85770afe1b5c15980348037005400181210036008406f80db002a000c2eb811518e607da010c01100361bf406d805f002a000c00085990b2e17546b283771c1637fc0d582390166045467680bd002e387c36b811d09fa207200dc015003600760018121005d006e02f8015000615dc2be8439022a046c2b9843300ca326a008c01b077a000400e8011004200aa00ec01b005a036c02f8035002a0ad4001806f024214dc2498717077a166c36b80b102ee2dfc0818037003a3c3201bc0011be2370c1858d3e806b000c0378015022a048400085970cee1d1c04b402d802a000c08a8023002a00d465e801b0926166c29b85d70aee15f438b84c1086623ca011c0230029006e00a8003003600b4090805f0b36000c2cc85770b2e15f408a811b172232f403281130ade19a2017c11b197900b601780030bae036c0b88c29002a000c090802f01b6053400d859b0a6e00042cc802d006e370c69f899703061914327861d07820cdc601890d0bed00be00a80030242005401a805f0036166c29b8001005a00bc01b8dc31a7e265c00c80dd10da03dc2fb40378b360fc44cb402f806a166c00185770b2e15f465e8019022a2e44065402d8b3600b44cb802f003a32ca01ac11b000500be1bb8002805b000c1bb8dfe80470484001401b802a000c2eb81210975005601a805f000f000c1bb8dd306f237746ea80011b62175c2bb85970b3617542be8319132e0fc4052810f0866336c3c18caf082609445af4003800e000c0be83030afa00bc056805e8007008c01780150afe165c0018ca50059000e00080231b6a00546bd823d1886006c001855d060a034c1324023805e00542bf8ca500020c5c011402f800600042ea856b00be001c0178035000e000c00085d5002a15dc2bf8597066a0c5c0bd82b3022d00d62b9805e806300042ea856a8057175c2bc807500f2029c04340238b32165c082401580be001c24980030aba00042cc859b0baa15ac285820b0a6e07945728233002a00ac0118c2f1a9e352c11d869105ca417c1cd83631cb5008e2cc8597004500be2b980a0805b0af46e7402383561c5c01e401b800235ec0f78db4800f001c01180030aba017c00d802d19da0dcc67a8ce2805b006c001805f0aba00b41b9811901fd00b600d8003004615746ee8111197a0f1c45f85508037001c0118c230c2a314a003c0f5086e008c00180010baa15ac2cc8007038a082c00d802d0b2e03ba016c5990c3203d429b802d0bee019c01380010baa1c6c3968be6805b15dc2bf82e10566019a00dc001000617542b58599000e0714109820b004614dc2ae85970b36006c62b8dc71c1e363c11e81ef03f6017c33e802f09da00b414988ec805f16642cd85a30b821c54370871711de0abc483401b8836000c2ae80011b76312c6c1823d03de3e2a003c023000600042ea856b0a6e16642cb8007005e006c27e8ae5046600c40d5803d199e106c6dd81f1189500c66b3841b1ab900be00085d50ad614dc2ae85d70b32165c2cd81270a3600b401788ed11660b9c2d684c50526238c48883ed0dd61964279841b1b8e359c11e81b70cf900be00085d50ad614dc09385970b32146c016859b0a8a170438d864b005e23ac47784c5199e106c279402f8b32049c2a285970a3600b405c802f04021c6400085450b821c5484f85d50ad6175c055888d1e9a0cc4048809c805f000438c80ab111a076c470402d8b3222ac16e87b3161623f2003c003024e165c01180010b32166c00388f511ee2294472854505ba1d443d788dd05b6076c44440078002165c2cc851b0046175400d8ae5046600b41b980071a9e352c6ae8d5b0d22407c36740078b32001a016c0010341008e00180010bae15dc2cb859b0afa10e425c802301ea10c47e4850b0f0601940168d531ace006c20881e715ca0a7c04d8db31ab900b621c85770afa008c07a84310b36175c25c8597000600047e480310b320714143837b015222b413380930195008e2eb8439097200bc62b8c230046) (ReplayFast.packedGroup 5 0x162c37c8004802b001403380270e2a1b8458884e303a20cc410382d500be036c3c5801716e5002e03380010036080400280ed002a0014000801b0402002c01387150dc241141988baf00c6030a00dc00b004e1c543708005035a138c1988d131a65005601387150dc2138c19880051622002c0e8820709b61fa2005c0270e2a1b840028001003e06b42718331001641140e880db040d002e01387150dc2000400f8007835a03f2002c06709b2009c38a86e1213e001c00480150016006c041810d025e0a3400289c28037002c00080c4801700240138715213e1b8400d8083066e07f4097856d051a002a00dc001003e000401387150dc200540d6810a802f000400f40158012001c01387131e3e1c547cd8001002a005c2cf801b003a0b345a688f1058209ca00ec2cd1695006e0138715066e04040054017802a2e0c00a8001004e1c5437084d9175e0b34074401587d2009c38a86e100020112004cd450022265a003c0270e2a1b8400481ad1622001c39d400980be00041008b0b000e1364028400781ce000a000c0070012001c00a800100ce009c38a86e1002d002600480158002019c013871b000609bc694400780ce000400380270e2a1b8400a801b178e34a200dc001000e019c01387150dc2000c29a84d90f5a2c444b3827e802f2c443f440158002001c03380270e2a1b8415681b516221632004c00100e6001a000c0030e0e000c0038067004e1c5404980db040e06b400a8000800f019c013871b000614d40618007027e019c06180030a6a004c4b380270186000c38a86e1175e0cc40e881ad1f36131c294805a800f019c01387150dc207440d68f9b0186000c2638baf066214a46994003803a07a404480270e2a1b8458881ad175e0cc40018f9b003e001c05582db164a00242d3400783d2022401387150dc22c4426c904f05a63364020800303d2022401387150dc22c440d6801f0a5a2ebc1988491076a001c34185a712d23cd41dc866f05fa2244820400383d2022401387131e3e1c547cd86e105220c1400b801b003a131c58881ad003e3dbc2cf853b0bfa09cc478902d092606541be85e50796119482b8002803b005c83a401b802e252c1678012802f07a404480270e2a0b6c370816f03a100261be81ff1135001602881e9028216fc05f8109089216f431e85d90ba6001424587811a060a1c5cf8125004a00241808cba802b174c2e8897d178a05b2008cb0b00bd001e2968006801f11744c980ae8003000450440098002155a003c0010bb5000e02f80070006264c004800701322d92003c009000e04b2004c2cd05aa2712003c1dd2182001c044800f0012))) (q (ReplayFast.packedGroup 3 0x7e2da8000803b001c32e401b86fe000200bc00714b900560038ac08027117c00040118a260002007c2b90001001e003805e801700040078018800f026400040038a1a00060038001059e000a003c00100220062000c237000e000400c82cf0099001e00380110381001e000801101e2002c0038d288017189c0094007865a00446994001800e0004064400780220102002c0050032226c0088084800b0b3c01480038022013a000c067004e1c5437080010006001c100400380ce009c38a86e1000a000c247800b002e074410380db002a08bc0b84017835a005c39d8067004e1c543708005175e405c02f400b8016) (q (ReplayFast.packedGroup 2 0x4c00284c508da07541e6800d09c21b7c16a801d003e027a006c46d079a0f441e981d5036a16bc13d84c506720fbc14782070cfe1a1c3758ebb001a0f5480886d9032d005e23e801908fa00ca007c2d5002d0006007800100420102000c0010035005e1678016800f001c48040018bc60002010c45d0001) (ReplayFast.packedGroup 1 0x17c000800b0006001a000c0050012000400582cf00290026008805e800b0b540054001802e002400580050002003a002c00b00be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36586 : (runProg 6 (evenMask 217) (s36586,get4 s36586 0) p36586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h28 h30 h36 h39 h40 h48 h64 h76 h80 h84 h87 h90 h93 h99 h104 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s36586 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4965 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,(R Z5364 u90 90),Z1038,Z1038⟩,⟨Z2177,(R Z5841 u48 48),Z2177,Z2177⟩,⟨Z3351,Z6618,Z3351,Z3351⟩⟩,⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z5059 u84 84) u93 93),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u57 Z1250 57),(R (R Z5447 u36 36) u48 48),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2380 126),Z6070,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3564,Z7117,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5176 u48 48) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5557 u93 93),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2665 u99 99),Z6242,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3825,(R Z7672 u99 99),Z3825,Z3825⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),Z5290,(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1877,(R Z5647 u117 117),Z1877,Z1877⟩,⟨(R u121 Z2954 121),Z6420,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4981,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,(R Z5385 u90 90),Z1103,Z1103⟩,⟨Z2212,Z5960,Z2212,Z2212⟩,⟨Z3388,Z6698,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5077 u84 84) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1373,(R Z5488 u48 48),Z1373,Z1373⟩,⟨Z2429,Z6120,Z2429,Z2429⟩,⟨Z3645,Z7240,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z592 76),(R Z5198 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1672 1),(R Z5574 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,(R Z6294 u80 80),Z2735,Z2735⟩,Z3866⟩,⟨⟨(R u65 Z849 65),(R Z5312 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R (R Z5701 u36 36) u127 127),Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z6464,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5004,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2269,(R Z5992 u28 28),Z2269,Z2269⟩,⟨Z3446,Z6888,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5103 u36 36) u84 84) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1449 30),(R Z5515 u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6166,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3712,(R Z7399 u80 80),Z3712,Z3712⟩⟩,⟨⟨Z632,(R Z5225 u93 93),Z632,Z632⟩,⟨Z1739,(R Z5592 u36 36),Z1739,Z1739⟩,⟨Z2834,(R Z6336 u80 80),Z2834,Z2834⟩,(R Z4124 u84 84)⟩,⟨⟨Z909,(R (R Z5330 u90 90) u93 93),Z909,Z909⟩,⟨(R (R u40 (R (R (R Z2052 u8 8) u36 36) u39 39) 40) u48 48),(R Z5779 u117 117),(R (R u40 (R (R (R Z2052 u8 8) u36 36) u39 39) 40) u48 48),(R (R u40 (R (R (R Z2052 u8 8) u36 36) u39 39) 40) u48 48)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6512,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4924⟩⟩,⟨⟨⟨Z141,Z5034,Z141,Z141⟩,⟨(R Z1205 u8 8),(R Z5420 u93 93),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2289,Z6032,Z2289,Z2289⟩,⟨Z3506,(R Z6972 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5141 u48 48) u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1553,(R Z5534 u93 93),Z1553,Z1553⟩,⟨(R (R Z2584 u52 52) u58 58),Z6200,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3776,Z7561,Z3776,Z3776⟩⟩,⟨⟨Z683,(R Z5247 u36 36),Z683,Z683⟩,⟨Z1762,Z5619,Z1762,Z1762⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6378,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨Z958,(R Z5346 u90 90),Z958,Z958⟩,⟨(R u121 Z2123 121),Z5804,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6560 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4944 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4969 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1047 u5 5),(R Z5371 u90 90),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2187,(R (R Z5846 u48 48) u127 127),Z2187,Z2187⟩,⟨Z3357,(R Z6632 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z287,(R Z5064 u84 84),Z287,Z287⟩,⟨(R (R Z1282 u90 90) u93 93),Z5459,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2388 126),Z6086,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3579,(R Z7145 u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5183 u84 84) u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u30 Z1609 30),(R Z5561 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u116 Z2697 116),Z6252,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3830,(R Z7717 u99 99),Z3830,Z3830⟩⟩,⟨⟨Z811,(R (R Z5297 u48 48) u127 127),Z811,Z811⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R Z5662 u36 36) u127 127),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z2958 121),Z6428,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4548⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4986,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1109,(R (R Z5390 u48 48) u90 90),Z1109,Z1109⟩,⟨Z2228,Z5968,Z2228,Z2228⟩,⟨Z3415,Z6713,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5081 u48 48) u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,(R Z5498 u127 127),Z1384,Z1384⟩,⟨Z2438,Z6128,Z2438,Z2438⟩,⟨Z3661,(R (R Z7250 u28 28) u99 99),Z3661,Z3661⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5202 u90 90),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u65 Z1695 65),(R Z5579 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6304 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3881⟩,⟨⟨(R u65 Z856 65),(R Z5316 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1959,(R Z5725 u48 48),Z1959,Z1959⟩,⟨(R u57 Z3030 57),Z6480,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4909 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5011 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),(R (R Z5408 u90 90) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2275 76),Z6000,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3471,Z6892,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5110 u84 84) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1458,(R Z5519 u93 93),Z1458,Z1458⟩,⟨(R u57 Z2515 57),(R Z6174 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3729,(R Z7443 u80 80),Z3729,Z3729⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5231 u93 93) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1746,(R Z5601 u48 48),Z1746,Z1746⟩,⟨(R Z2848 u39 39),Z6352,(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z4194⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5334 u90 90) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u40 (R (R Z2056 u8 8) u36 36) 40) u48 48),(R (R Z5785 u117 117) u127 127),(R (R u40 (R (R Z2056 u8 8) u36 36) 40) u48 48),(R (R u40 (R (R Z2056 u8 8) u36 36) 40) u48 48)⟩,⟨(R u116 Z3105 116),Z6524,(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4929⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),(R (R Z5038 u48 48) u117 117),(R (R (R Z165 u3 3) u12 12) u36 36),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨Z1222,(R (R Z5424 u48 48) u93 93),Z1222,Z1222⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6044 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3519,Z6991,Z3519,Z3519⟩⟩,⟨⟨Z473,(R Z5151 u84 84),Z473,Z473⟩,⟨Z1558,(R (R Z5541 u93 93) u127 127),Z1558,Z1558⟩,⟨Z2613,(R Z6208 u99 99),Z2613,Z2613⟩,⟨Z3784,(R Z7588 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5257 u36 36) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),(R Z5628 u117 117),(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,⟨(R u116 Z2917 116),Z6392,(R u116 Z2917 116),(R u116 Z2917 116)⟩,Z4346⟩,⟨⟨(R Z969 u87 87),(R Z5350 u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2131,(R Z5817 u48 48),Z2131,Z2131⟩,⟨Z3319,Z6572,Z3319,Z3319⟩,(R (R Z4948 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4973 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5376 u90 90),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2196,(R (R Z5851 u48 48) u127 127),Z2196,Z2196⟩,⟨Z3375,(R Z6644 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z291,(R Z5068 u84 84),Z291,Z291⟩,⟨Z1341,Z5473,Z1341,Z1341⟩,⟨(R u126 Z2394 126),Z6102,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3613,(R Z7191 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5188 u84 84) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5565 u93 93) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 Z2704 116),Z6260,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3854,(R Z7744 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z821 1),(R Z5302 u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1919,(R (R Z5683 u36 36) u117 117),Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z6440,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4630⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4990 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1123 u94 94),(R Z5395 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2238,Z5976,Z2238,Z2238⟩,⟨Z3424,(R Z6829 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5085 u84 84) u90 90),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1391,(R (R Z5505 u117 117) u127 127),Z1391,Z1391⟩,⟨(R Z2451 u127 127),Z6136,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3689,Z7271,Z3689,Z3689⟩⟩,⟨⟨Z606,(R Z5206 u90 90),Z606,Z606⟩,⟨Z1712,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1712,Z1712⟩,⟨(R u126 Z2815 126),(R Z6314 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3886⟩,⟨⟨Z875,(R Z5321 u90 90),Z875,Z875⟩,⟨(R Z1971 u104 104),(R Z5746 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3034 57),(R Z6494 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4914 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5017 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1187,(R (R Z5412 u90 90) u117 117),Z1187,Z1187⟩,⟨Z2279,Z6008,Z2279,Z2279⟩,⟨Z3477,Z6897,Z3477,Z3477⟩⟩,⟨⟨(R u65 Z424 65),(R Z5117 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5523 u36 36) u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2535 121),Z6182,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3738,(R Z7491 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z654,Z5236,Z654,Z654⟩,⟨Z1753,Z5608,Z1753,Z1753⟩,⟨(R (R Z2872 u117 117) u127 127),Z6360,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4254 u90 90)⟩,⟨⟨Z919,(R (R Z5338 u90 90) u93 93),Z919,Z919⟩,⟨(R u57 Z2091 57),Z5793,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3197 126),(R Z6536 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5044,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5429 u93 93),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2325,Z6052,Z2325,Z2325⟩,⟨Z3525,Z7012,Z3525,Z3525⟩⟩,⟨⟨Z484,(R Z5157 u84 84),Z484,Z484⟩,⟨Z1568,(R Z5548 u93 93),Z1568,Z1568⟩,⟨Z2633,Z6222,Z2633,Z2633⟩,⟨Z3801,(R Z7593 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5275,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5633 u48 48),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u57 Z2945 57),Z6404,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4362⟩,⟨⟨Z982,(R (R Z5354 u36 36) u90 90),Z982,Z982⟩,⟨Z2151,(R Z5821 u48 48),Z2151,Z2151⟩,⟨Z3323,Z6586,Z3323,Z3323⟩,(R Z4952 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4977 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1079,(R Z5380 u90 90),Z1079,Z1079⟩,⟨Z2206,(R Z5868 u127 127),Z2206,Z2206⟩,⟨Z3382,Z6664,Z3382,Z3382⟩⟩,⟨⟨Z296,(R (R Z5072 u84 84) u127 127),Z296,Z296⟩,⟨(R Z1364 u28 28),Z5482,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2425 u15 15) u39 39) u48 48),(R Z6112 u80 80),(R (R (R Z2425 u15 15) u39 39) u48 48),(R (R (R Z2425 u15 15) u39 39) u48 48)⟩,⟨Z3635,Z7206,Z3635,Z3635⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5194 u90 90) u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5569 u48 48) u93 93),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6278,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,⟨Z3861,Z7850,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z840 65),(R Z5308 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1923 u117 117),(R (R Z5690 u36 36) u48 48),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6452,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4644⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4995 u36 36) u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1128 u94 94),(R (R (R Z5399 u48 48) u90 90) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2242,Z5984,Z2242,Z2242⟩,⟨Z3430,Z6884,Z3430,Z3430⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5093 u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u76 Z1430 76),(R Z5511 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6146,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3694,Z7308,Z3694,Z3694⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5221 u127 127),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1732,(R Z5587 u36 36),Z1732,Z1732⟩,⟨Z2826,(R (R Z6324 u80 80) u99 99),Z2826,Z2826⟩,(R Z4068 u93 93)⟩,⟨⟨Z885,(R (R Z5326 u90 90) u127 127),Z885,Z885⟩,⟨(R u71 Z2018 71),(R Z5768 u48 48),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3058 121),Z6502,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4920 u84 84) u127 127)⟩⟩,⟨⟨⟨Z87,Z5027,Z87,Z87⟩,⟨Z1195,(R (R Z5416 u90 90) u127 127),Z1195,Z1195⟩,⟨(R u76 Z2284 76),Z6020,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3500,Z6916,Z3500,Z3500⟩⟩,⟨⟨Z436,(R (R Z5126 u84 84) u127 127),Z436,Z436⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R (R Z5528 u36 36) u93 93) u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2560,Z6192,Z2560,Z2560⟩,⟨Z3756,Z7503,Z3756,Z3756⟩⟩,⟨⟨Z663,Z5241,Z663,Z663⟩,⟨Z1758,(R Z5613 u117 117),Z1758,Z1758⟩,⟨(R (R Z2876 u87 87) u127 127),Z6368,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R (R Z4266 u36 36) u90 90)⟩,⟨⟨(R Z940 u3 3),(R Z5342 u90 90),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u121 Z2115 121),(R Z5799 u48 48),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3207 126),(R Z6546 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4940 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5051 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,Z5437,Z1235,Z1235⟩,⟨Z2342,Z6060,Z2342,Z2342⟩,⟨Z3548,Z7083,Z3548,Z3548⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R Z5165 u48 48) u84 84),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R Z1578 u15 15),(R (R Z5552 u48 48) u93 93),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u116 Z2643 116),(R Z6234 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3818,(R Z7633 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R u71 Z748 71),Z5279,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 Z1864 116),(R Z5642 u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2950 121),(R Z6412 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4396 u48 48) u93 93)⟩,⟨⟨Z1023,(R (R (R Z5359 u36 36) u90 90) u117 117),Z1023,Z1023⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5831 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3333,(R Z6602 u99 99),Z3333,Z3333⟩,Z4958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4966 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1041,(R (R Z5366 u48 48) u90 90),Z1041,Z1041⟩,⟨Z2183,(R (R Z5842 u48 48) u127 127),Z2183,Z2183⟩,⟨Z3352,Z6620,Z3352,Z3352⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R Z5060 u84 84),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u57 Z1251 57),Z5455,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2382 126),(R Z6074 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3568,(R Z7121 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5179 u84 84) u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5558 u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u116 Z2693 116),Z6244,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3827,Z7684,Z3827,Z3827⟩⟩,⟨⟨(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R Z5291 u127 127),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48)⟩,⟨Z1879,(R (R Z5649 u117 117) u127 127),Z1879,Z1879⟩,⟨(R u121 Z2955 121),(R Z6422 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4983,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R (R Z5386 u90 90) u117 117),Z1105,Z1105⟩,⟨Z2213,Z5962,Z2213,Z2213⟩,⟨Z3390,Z6700,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5078 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1375,(R (R Z5490 u48 48) u117 117),Z1375,Z1375⟩,⟨Z2431,Z6122,Z2431,Z2431⟩,⟨Z3647,(R Z7241 u99 99),Z3647,Z3647⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5199 u90 90),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u1 Z1675 1),(R (R Z5576 u93 93) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2738,(R Z6296 u80 80),Z2738,Z2738⟩,Z3868⟩,⟨⟨(R u65 Z851 65),(R (R Z5313 u90 90) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1937 40),(R (R (R Z5704 u36 36) u117 117) u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z3021 57),(R Z6468 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5005 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R Z5405 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2272 76),Z5994,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3449,Z6889,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z5106 u84 84) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u30 Z1450 30),(R Z5516 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2507,Z6168,Z2507,Z2507⟩,⟨Z3713,(R (R Z7413 u28 28) u80 80),Z3713,Z3713⟩⟩,⟨⟨(R Z646 u93 93),(R Z5227 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1740,(R Z5595 u36 36),Z1740,Z1740⟩,⟨Z2836,(R Z6340 u80 80),Z2836,Z2836⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5331 u90 90) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 (R (R (R Z2053 u8 8) u36 36) u39 39) 40),Z5780,(R u40 (R (R (R Z2053 u8 8) u36 36) u39 39) 40),(R u40 (R (R (R Z2053 u8 8) u36 36) u39 39) 40)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6518,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4925 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z5035 u127 127),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R Z1206 u8 8),(R Z5421 u93 93),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨Z2295,Z6034,Z2295,Z2295⟩,⟨Z3509,Z6976,Z3509,Z3509⟩⟩,⟨⟨(R Z462 u12 12),(R Z5146 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1554,(R (R Z5535 u48 48) u93 93),Z1554,Z1554⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6202,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3778,Z7563,Z3778,Z3778⟩⟩,⟨⟨Z685,(R Z5248 u36 36),Z685,Z685⟩,⟨Z1763,(R Z5621 u117 117),Z1763,Z1763⟩,⟨(R u116 Z2905 116),Z6380,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4306 u90 90)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5347 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u121 Z2125 121),(R Z5807 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6566 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4945 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4970 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1049 u5 5),(R (R Z5372 u90 90) u127 127),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2188,(R (R Z5847 u48 48) u117 117),Z2188,Z2188⟩,⟨Z3359,(R Z6638 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z288,(R Z5065 u84 84),Z288,Z288⟩,⟨(R u30 Z1293 30),(R Z5460 u117 117),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u126 Z2390 126),Z6092,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3609,Z7148,Z3609,Z3609⟩⟩,⟨⟨Z531,(R Z5184 u84 84),Z531,Z531⟩,⟨Z1614,(R (R Z5562 u93 93) u117 117),Z1614,Z1614⟩,⟨(R u116 Z2698 116),(R Z6254 u28 28),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3833,Z7729,Z3833,Z3833⟩⟩,⟨⟨(R u1 Z814 1),(R Z5299 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1895 u5 5) u39 39),(R (R Z5665 u36 36) u48 48),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u121 Z2959 121),Z6434,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4987 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R Z5391 u90 90),Z1114,Z1114⟩,⟨Z2234,(R Z5970 u80 80),Z2234,Z2234⟩,⟨Z3417,(R Z6789 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5082 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1387,(R Z5499 u117 117),Z1387,Z1387⟩,⟨(R Z2448 u127 127),(R Z6130 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3663,(R Z7253 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5203 u90 90),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1703 65),(R (R Z5580 u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2809 126),(R Z6308 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3882⟩,⟨⟨Z859,(R Z5317 u90 90),Z859,Z859⟩,⟨Z1960,(R Z5728 u117 117),Z1960,Z1960⟩,⟨(R u57 Z3031 57),Z6484,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5012,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),(R Z5409 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2276,(R Z6002 u99 99),Z2276,Z2276⟩,⟨Z3472,Z6893,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R (R Z5520 u93 93) u127 127),Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R Z6176 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3732,(R (R Z7449 u28 28) u80 80),Z3732,Z3732⟩⟩,⟨⟨(R Z651 u93 93),(R Z5232 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1749,(R Z5604 u117 117),Z1749,Z1749⟩,⟨(R Z2849 u39 39),Z6354,(R Z2849 u39 39),(R Z2849 u39 39)⟩,(R Z4200 u93 93)⟩,⟨⟨(R Z915 u90 90),(R (R Z5335 u90 90) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2083,(R Z5787 u127 127),Z2083,Z2083⟩,⟨(R u116 Z3117 116),Z6530,(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4930 u48 48)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u36 36),(R Z5040 u48 48),(R (R (R (R Z166 u3 3) u8 8) u12 12) u36 36),(R (R (R (R Z166 u3 3) u8 8) u12 12) u36 36)⟩,⟨Z1223,(R Z5425 u93 93),Z1223,Z1223⟩,⟨(R (R Z2318 u46 46) u61 61),Z6046,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3521,(R Z6993 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z477 76),(R Z5152 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1560,(R (R Z5544 u48 48) u93 93),Z1560,Z1560⟩,⟨Z2625,Z6212,Z2625,Z2625⟩,⟨Z3786,(R Z7589 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5267 u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),Z5629,(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6398,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,Z4350⟩,⟨⟨Z971,(R (R Z5351 u90 90) u127 127),Z971,Z971⟩,⟨Z2136,(R Z5818 u48 48),Z2136,Z2136⟩,⟨Z3320,(R Z6574 u99 99),Z3320,Z3320⟩,(R Z4949 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4974 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z5377 u90 90),Z1076,Z1076⟩,⟨Z2198,(R (R Z5852 u48 48) u127 127),Z2198,Z2198⟩,⟨Z3376,(R Z6650 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z293,(R (R Z5069 u84 84) u117 117),Z293,Z293⟩,⟨Z1353,(R Z5474 u48 48),Z1353,Z1353⟩,⟨Z2401,Z6104,Z2401,Z2401⟩,⟨Z3620,(R (R Z7195 u80 80) u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5566 u48 48) u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2706 116),Z6264,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3858,(R (R Z7750 u28 28) u99 99),Z3858,Z3858⟩⟩,⟨⟨(R u1 Z823 1),Z5304,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1920 u117 117),(R Z5685 u36 36),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),Z6446,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4632⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4991 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1124 u94 94),(R (R Z5396 u90 90) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2239 u99 99),Z5978,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3425,(R Z6844 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5086 u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1393,(R Z5508 u127 127),Z1393,Z1393⟩,⟨(R Z2452 u127 127),Z6138,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3690,(R Z7274 u99 99),Z3690,Z3690⟩⟩,⟨⟨Z609,(R (R Z5207 u90 90) u127 127),Z609,Z609⟩,⟨Z1718,(R Z5584 u93 93),Z1718,Z1718⟩,⟨(R u126 Z2816 126),(R Z6316 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4060 u90 90)⟩,⟨⟨Z877,(R Z5322 u90 90),Z877,Z877⟩,⟨(R Z1974 u104 104),(R Z5754 u48 48),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z3046 121),(R Z6496 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5018,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1189,(R (R Z5413 u90 90) u117 117),Z1189,Z1189⟩,⟨(R u76 Z2281 76),Z6014,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3489,Z6898,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z427 65),(R Z5118 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5524 u36 36) u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u121 Z2541 121),Z6184,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3750,Z7492,Z3750,Z3750⟩⟩,⟨⟨(R u30 Z655 30),Z5238,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1754,(R Z5610 u48 48),Z1754,Z1754⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6362 u28 28),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R (R Z4258 u90 90) u93 93)⟩,⟨⟨Z922,(R (R (R Z5339 u90 90) u93 93) u127 127),Z922,Z922⟩,⟨(R u57 Z2093 57),(R Z5795 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3198 126),(R Z6538 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5046 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R Z5430 u93 93) u127 127),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2332,Z6054,Z2332,Z2332⟩,⟨Z3545,(R Z7018 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5158 u48 48) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1571,(R Z5549 u93 93),Z1571,Z1571⟩,⟨(R Z2634 u52 52),Z6224,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3803,(R Z7594 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u71 Z742 71),(R Z5276 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 Z1858 116),(R (R Z5634 u48 48) u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2946 57),Z6406,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4370 u93 93)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5355 u36 36) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5822 u48 48) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3326,Z6588,Z3326,Z3326⟩,(R Z4954 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4978 u93 93) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R (R Z5381 u90 90) u127 127),Z1082,Z1082⟩,⟨Z2207,Z5954,Z2207,Z2207⟩,⟨Z3384,Z6670,Z3384,Z3384⟩⟩,⟨⟨Z297,(R (R (R Z5074 u84 84) u90 90) u93 93),Z297,Z297⟩,⟨(R Z1365 u28 28),Z5483,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u48 48),Z6114,(R (R (R Z2426 u15 15) u39 39) u48 48),(R (R (R Z2426 u15 15) u39 39) u48 48)⟩,⟨Z3641,(R Z7217 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u76 Z586 76),(R Z5195 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1659,(R (R Z5570 u48 48) u93 93),Z1659,Z1659⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6280,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3862⟩,⟨⟨(R u65 Z843 65),(R (R Z5309 u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R (R Z5691 u36 36) u48 48),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6454 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4997 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R (R Z5400 u48 48) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z5986,Z2245,Z2245⟩,⟨Z3441,Z6885,Z3441,Z3441⟩⟩,⟨⟨Z387,(R Z5094 u84 84),Z387,Z387⟩,⟨(R u76 Z1439 76),(R Z5512 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6148,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3696,Z7311,Z3696,Z3696⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R Z5222 u93 93),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R Z1734 u36 36),(R Z5588 u36 36),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2827,(R Z6326 u80 80),Z2827,Z2827⟩,Z4114⟩,⟨⟨Z887,(R (R Z5327 u90 90) u93 93),Z887,Z887⟩,⟨(R u71 Z2019 71),(R Z5771 u48 48),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),(R Z6506 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5029 u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1197,(R (R Z5417 u90 90) u127 127),Z1197,Z1197⟩,⟨(R u76 Z2286 76),Z6026,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3501,Z6920,Z3501,Z3501⟩⟩,⟨⟨Z440,(R (R Z5130 u36 36) u84 84),Z440,Z440⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5529 u36 36) u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2570,(R Z6194 u28 28),Z2570,Z2570⟩,⟨Z3757,(R Z7512 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u30 Z664 30),(R Z5243 u117 117),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1759,Z5614,Z1759,Z1759⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6370,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R (R Z4286 u48 48) u90 90)⟩,⟨⟨(R Z941 u3 3),(R Z5343 u90 90),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u121 Z2117 121),(R Z5800 u48 48),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6548 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R Z4941 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5053 u117 117) u127 127),Z247,Z247⟩,⟨(R u57 Z1239 57),Z5438,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2344,(R Z6062 u28 28),Z2344,Z2344⟩,⟨Z3550,Z7086,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z5171 u84 84) u127 127),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R Z1579 u15 15),(R Z5553 u93 93),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u116 Z2644 116),(R Z6236 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3821,Z7634,Z3821,Z3821⟩⟩,⟨⟨(R u71 Z749 71),(R Z5284 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5643 u117 117),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u121 Z2951 121),Z6414,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4402 u93 93)⟩,⟨⟨Z1025,(R (R Z5360 u36 36) u90 90),Z1025,Z1025⟩,⟨Z2164,(R Z5832 u117 117),Z2164,Z2164⟩,⟨Z3335,(R Z6604 u99 99),Z3335,Z3335⟩,(R Z4959 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4967 u36 36) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1044 u5 5),(R Z5368 u90 90),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2185,(R Z5844 u48 48),Z2185,Z2185⟩,⟨Z3353,Z6626,Z3353,Z3353⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),(R Z5062 u84 84),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u121 Z1276 121),Z5456,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2384 126),(R Z6076 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3572,Z7127,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z525 76),(R Z5181 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1606,(R (R Z5559 u48 48) u93 93),Z1606,Z1606⟩,⟨(R u116 Z2694 116),Z6246,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3828,(R Z7693 u28 28),Z3828,Z3828⟩⟩,⟨⟨(R (R (R Z782 u8 8) u15 15) u48 48),(R Z5292 u48 48),(R (R (R Z782 u8 8) u15 15) u48 48),(R (R (R Z782 u8 8) u15 15) u48 48)⟩,⟨Z1888,(R Z5651 u127 127),Z1888,Z1888⟩,⟨(R u121 Z2956 121),(R Z6424 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4984 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1106,(R Z5387 u90 90),Z1106,Z1106⟩,⟨Z2221,Z5964,Z2221,Z2221⟩,⟨Z3412,Z6706,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5079 u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1379,(R Z5492 u48 48),Z1379,Z1379⟩,⟨Z2432,Z6124,Z2432,Z2432⟩,⟨Z3649,Z7244,Z3649,Z3649⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5200 u90 90),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u65 Z1692 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6300 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3875⟩,⟨⟨(R u65 Z853 65),(R Z5314 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1955,(R Z5710 u48 48),Z1955,Z1955⟩,⟨(R u57 Z3022 57),Z6472,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5007,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),(R Z5406 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2273,Z5996,Z2273,Z2273⟩,⟨Z3469,Z6890,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z5107 u84 84) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u30 Z1452 30),(R (R Z5517 u93 93) u117 117),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u57 Z2509 57),Z6170,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,(R Z7423 u80 80),Z3716,Z3716⟩⟩,⟨⟨Z647,(R (R Z5228 u48 48) u93 93),Z647,Z647⟩,⟨Z1741,(R (R Z5597 u36 36) u127 127),Z1741,Z1741⟩,⟨Z2838,(R Z6348 u80 80),Z2838,Z2838⟩,(R (R Z4134 u84 84) u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5332 u90 90) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R u40 (R (R Z2054 u8 8) u39 39) 40) u48 48),(R Z5782 u127 127),(R (R u40 (R (R Z2054 u8 8) u39 39) 40) u48 48),(R (R u40 (R (R Z2054 u8 8) u39 39) 40) u48 48)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6520,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4926⟩⟩,⟨⟨⟨(R (R (R (R Z163 u3 3) u8 8) u12 12) u36 36),(R Z5036 u48 48),(R (R (R (R Z163 u3 3) u8 8) u12 12) u36 36),(R (R (R (R Z163 u3 3) u8 8) u12 12) u36 36)⟩,⟨(R Z1207 u8 8),(R Z5422 u93 93),(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨Z2306,Z6036,Z2306,Z2306⟩,⟨Z3512,Z6981,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z467 76),(R Z5148 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1555,(R Z5537 u93 93),Z1555,Z1555⟩,⟨(R u116 Z2602 116),Z6204,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3780,(R Z7568 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z687,(R (R Z5251 u36 36) u48 48),Z687,Z687⟩,⟨Z1764,(R Z5625 u48 48),Z1764,Z1764⟩,⟨Z2908,Z6386,Z2908,Z2908⟩,(R Z4308 u90 90)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5348 u90 90) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u121 Z2126 121),(R Z5810 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R Z6568 u28 28),Z3317,Z3317⟩,(R Z4946 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4971 u93 93),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5373 u90 90),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2189,(R (R (R Z5849 u48 48) u117 117) u127 127),Z2189,Z2189⟩,⟨Z3372,(R Z6640 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z289,(R (R Z5066 u48 48) u84 84),Z289,Z289⟩,⟨(R u30 Z1305 30),Z5462,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2391 126),Z6098,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3610,(R Z7154 u99 99),Z3610,Z3610⟩⟩,⟨⟨Z545,(R (R Z5186 u84 84) u127 127),Z545,Z545⟩,⟨(R u30 Z1620 30),(R Z5563 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u116 Z2700 116),(R Z6256 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3835,(R Z7737 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u1 Z817 1),Z5300,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1897 u5 5) u39 39),(R (R Z5673 u36 36) u48 48),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z2960 121),Z6436,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4590⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4988,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,(R (R Z5393 u90 90) u117 117),Z1115,Z1115⟩,⟨(R Z2236 u99 99),(R Z5972 u80 80),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3420,(R Z6796 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5083 u84 84) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1389,Z5500,Z1389,Z1389⟩,⟨Z2449,(R Z6132 u28 28),Z2449,Z2449⟩,⟨Z3666,Z7261,Z3666,Z3666⟩⟩,⟨⟨Z599,(R (R Z5204 u90 90) u117 117),Z599,Z599⟩,⟨(R u65 Z1704 65),(R (R Z5581 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2812 126),(R (R Z6310 u28 28) u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3883⟩,⟨⟨Z864,(R Z5319 u90 90),Z864,Z864⟩,⟨Z1968,(R Z5731 u127 127),Z1968,Z1968⟩,⟨(R u57 Z3032 57),Z6490,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5014 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R Z5410 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2277 76),(R Z6004 u99 99),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3473,(R Z6894 u99 99),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5112 u84 84) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5521 u36 36) u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u57 Z2522 57),Z6178,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3733,(R (R Z7470 u80 80) u99 99),Z3733,Z3733⟩⟩,⟨⟨Z652,(R Z5233 u93 93),Z652,Z652⟩,⟨Z1750,Z5605,Z1750,Z1750⟩,⟨(R Z2850 u39 39),Z6356,(R Z2850 u39 39),(R Z2850 u39 39)⟩,Z4224⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),(R Z5789 u48 48),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3120 u128 128),Z6532,(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4931⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5041 u48 48) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1224,(R Z5426 u93 93),Z1224,Z1224⟩,⟨(R (R Z2320 u46 46) u61 61),Z6048,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3522,(R (R Z6994 u28 28) u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z479 76),(R Z5155 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1564,(R Z5546 u93 93),Z1564,Z1564⟩,⟨Z2629,Z6218,Z2629,Z2629⟩,⟨Z3787,(R (R Z7590 u28 28) u99 99),Z3787,Z3787⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5271,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1789 u3 3) u36 36),(R Z5631 u127 127),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R u57 Z2939 57),Z6400,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4354 u117 117)⟩,⟨⟨Z973,(R (R Z5352 u36 36) u90 90),Z973,Z973⟩,⟨Z2140,(R (R Z5819 u48 48) u117 117),Z2140,Z2140⟩,⟨Z3321,(R Z6576 u99 99),Z3321,Z3321⟩,(R Z4950 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4975 u93 93) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,(R (R Z5378 u90 90) u117 117),Z1077,Z1077⟩,⟨Z2200,Z5860,Z2200,Z2200⟩,⟨Z3378,(R Z6652 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z294,(R Z5070 u84 84),Z294,Z294⟩,⟨Z1358,(R Z5480 u127 127),Z1358,Z1358⟩,⟨Z2413,Z6108,Z2413,Z2413⟩,⟨Z3632,(R Z7198 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5191 u84 84) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5567 u48 48) u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2709 116),(R Z6268 u99 99),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3859,(R (R Z7753 u28 28) u99 99),Z3859,Z3859⟩⟩,⟨⟨(R u1 Z828 1),Z5305,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1921 u117 117),(R (R Z5686 u36 36) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2964 121),Z6448,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4992 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1126 u94 94),(R (R Z5397 u48 48) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2240 u99 99),Z5980,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3427,Z6878,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u76 Z1426 76),(R (R Z5509 u36 36) u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2453 u127 127),(R Z6142 u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3691,(R Z7277 u99 99),Z3691,Z3691⟩⟩,⟨⟨Z618,(R Z5208 u93 93),Z618,Z618⟩,⟨Z1720,(R (R Z5585 u93 93) u127 127),Z1720,Z1720⟩,⟨(R u126 Z2818 126),(R Z6318 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4062⟩,⟨⟨Z879,(R (R Z5323 u90 90) u117 117),Z879,Z879⟩,⟨Z1975,Z5759,Z1975,Z1975⟩,⟨(R u121 Z3047 121),Z6498,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5022 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1191,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1191,Z1191⟩,⟨Z2282,Z6016,Z2282,Z2282⟩,⟨Z3495,Z6900,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5123 u84 84) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R (R Z5525 u36 36) u48 48) u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2542 121),Z6186,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3753,Z7501,Z3753,Z3753⟩⟩,⟨⟨Z657,Z5239,Z657,Z657⟩,⟨Z1755,Z5611,Z1755,Z1755⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z6364 u28 28),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨Z926,(R (R Z5340 u36 36) u90 90),Z926,Z926⟩,⟨(R u57 Z2095 57),(R Z5796 u48 48),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),(R (R Z6542 u28 28) u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4938 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5047 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5432,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2334,Z6056,Z2334,Z2334⟩,⟨Z3546,(R Z7021 u99 99),Z3546,Z3546⟩⟩,⟨⟨Z493,(R Z5159 u84 84),Z493,Z493⟩,⟨(R Z1574 u15 15),(R (R Z5550 u93 93) u127 127),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R Z2635 u52 52),Z6230,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3805,(R Z7596 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u71 Z745 71),Z5277,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1859,(R Z5635 u48 48),Z1859,Z1859⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6408,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4374 u36 36) u93 93)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5356 u36 36) u48 48) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5828 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3328,Z6592,Z3328,Z3328⟩,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4979 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,(R (R Z5383 u48 48) u90 90),Z1088,Z1088⟩,⟨Z2209,Z5956,Z2209,Z2209⟩,⟨Z3385,Z6672,Z3385,Z3385⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u39 39),(R (R Z5075 u84 84) u90 90),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u39 39),(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u39 39)⟩,⟨Z1369,Z5486,Z1369,Z1369⟩,⟨(R (R Z2427 u15 15) u39 39),Z6116,(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3642,Z7227,Z3642,Z3642⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5196 u36 36) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1663 1),(R (R (R Z5571 u48 48) u93 93) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6284,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,Z3863⟩,⟨⟨(R u65 Z845 65),Z5310,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1925 40),(R (R (R Z5692 u36 36) u48 48) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z3018,(R Z6456 u28 28),Z3018,Z3018⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4998 u36 36) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R (R Z5401 u48 48) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z5988,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨Z3443,(R Z6886 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5101 u84 84) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5513 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6154,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3707,(R Z7322 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z5223 u36 36) u93 93),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R Z1735 u36 36),(R Z5589 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2830,(R Z6328 u80 80),Z2830,Z2830⟩,Z4116⟩,⟨⟨Z889,(R (R (R Z5328 u36 36) u90 90) u93 93),Z889,Z889⟩,⟨(R u71 Z2023 71),(R (R Z5773 u48 48) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3060 121),(R Z6508 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4922⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5031,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1200,(R Z5418 u93 93),Z1200,Z1200⟩,⟨(R u76 Z2287 76),Z6028,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3503,(R Z6961 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z459,(R Z5139 u84 84),Z459,Z459⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5530 u36 36) u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6196 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3763,Z7513,Z3763,Z3763⟩⟩,⟨⟨(R u30 Z666 30),Z5244,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1760,(R Z5616 u127 127),Z1760,Z1760⟩,⟨Z2878,(R Z6374 u99 99),Z2878,Z2878⟩,(R (R Z4288 u48 48) u90 90)⟩,⟨⟨(R Z942 u3 3),(R Z5344 u90 90),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u121 Z2119 121),(R (R Z5801 u48 48) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,(R Z6554 u28 28),Z3231,Z3231⟩,(R Z4942 u90 90)⟩⟩,⟨⟨⟨Z267,(R Z5055 u127 127),Z267,Z267⟩,⟨(R u57 Z1244 57),(R Z5439 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2346,(R Z6064 u28 28),Z2346,Z2346⟩,⟨Z3551,(R Z7097 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z5172 u48 48) u84 84),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1585,(R Z5554 u93 93),Z1585,Z1585⟩,⟨(R u116 Z2646 116),Z6238,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3823,(R Z7636 u99 99),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z751 71),(R Z5285 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,Z5644,Z1871,Z1871⟩,⟨(R u121 Z2952 121),Z6416,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4404 u93 93)⟩,⟨⟨Z1027,(R (R Z5361 u36 36) u90 90),Z1027,Z1027⟩,⟨Z2167,(R (R Z5834 u117 117) u127 127),Z2167,Z2167⟩,⟨Z3339,Z6606,Z3339,Z3339⟩,Z4961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4968 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1046 u5 5),(R Z5370 u90 90),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2186,(R Z5845 u48 48),Z2186,Z2186⟩,⟨Z3355,Z6628,Z3355,Z3355⟩⟩,⟨⟨(R Z273 u8 8),(R Z5063 u84 84),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u121 Z1277 121),Z5458,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2386 126),Z6080,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3574,(R Z7129 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z5182 u84 84) u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u30 Z1608 30),(R Z5560 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u116 Z2695 116),Z6248,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3829,(R Z7705 u99 99),Z3829,Z3829⟩⟩,⟨⟨(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R Z5296 u48 48),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5652 u127 127),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z2957 121),Z6426,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4985,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z5388 u90 90),Z1108,Z1108⟩,⟨Z2222,Z5966,Z2222,Z2222⟩,⟨Z3413,Z6708,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5080 u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1381,(R (R Z5493 u48 48) u127 127),Z1381,Z1381⟩,⟨Z2434,Z6126,Z2434,Z2434⟩,⟨Z3651,Z7247,Z3651,Z3651⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5201 u48 48) u90 90),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u65 Z1694 65),(R Z5578 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6302 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3880⟩,⟨⟨(R u65 Z854 65),(R (R Z5315 u36 36) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1957,Z5717,Z1957,Z1957⟩,⟨(R u57 Z3029 57),Z6478,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5008 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1145 7),(R (R Z5407 u90 90) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2274,Z5998,Z2274,Z2274⟩,⟨Z3470,(R Z6891 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5108 u48 48) u84 84) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u30 Z1455 30),(R Z5518 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u57 Z2512 57),Z6172,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3725,(R Z7433 u80 80),Z3725,Z3725⟩⟩,⟨⟨(R Z649 u93 93),(R Z5229 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1743,Z5599,Z1743,Z1743⟩,⟨Z2840,Z6350,Z2840,Z2840⟩,(R Z4192 u90 90)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5333 u48 48) u90 90) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u40 (R (R (R Z2055 u8 8) u36 36) u39 39) 40) u48 48),(R Z5783 u117 117),(R (R u40 (R (R (R Z2055 u8 8) u36 36) u39 39) 40) u48 48),(R (R u40 (R (R (R Z2055 u8 8) u36 36) u39 39) 40) u48 48)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6522,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4927⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u36 36),(R Z5037 u48 48),(R (R (R Z164 u3 3) u8 8) u36 36),(R (R (R Z164 u3 3) u8 8) u36 36)⟩,⟨(R Z1208 u8 8),(R Z5423 u93 93),(R Z1208 u8 8),(R Z1208 u8 8)⟩,⟨Z2310,Z6040,Z2310,Z2310⟩,⟨Z3517,(R Z6985 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5150 u48 48) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1557,(R (R Z5538 u93 93) u117 117),Z1557,Z1557⟩,⟨Z2611,(R Z6206 u99 99),Z2611,Z2611⟩,⟨Z3782,(R Z7578 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z696,(R Z5256 u36 36),Z696,Z696⟩,⟨Z1779,Z5626,Z1779,Z1779⟩,⟨(R u116 Z2911 116),Z6390,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R Z4310 u90 90) u127 127)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5349 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u121 Z2128 121),(R (R Z5813 u117 117) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,Z6570,Z3318,Z3318⟩,(R Z4947 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4972 u48 48) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5375 u48 48) u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2194,(R Z5850 u48 48),Z2194,Z2194⟩,⟨Z3373,(R Z6642 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z290,(R Z5067 u84 84),Z290,Z290⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5463 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2393 126),Z6100,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3611,(R Z7157 u99 99),Z3611,Z3611⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5187 u84 84) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1637,(R Z5564 u93 93),Z1637,Z1637⟩,⟨(R u116 Z2703 116),Z6258,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3840,(R (R Z7741 u28 28) u99 99),Z3840,Z3840⟩⟩,⟨⟨(R u1 Z819 1),Z5301,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1918 u117 117),(R (R Z5680 u36 36) u48 48),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u121 Z2961 121),Z6438,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4624 u48 48)⟩⟩,⟨⟨⟨Z35,Z4989,Z35,Z35⟩,⟨Z1121,(R Z5394 u90 90),Z1121,Z1121⟩,⟨(R Z2237 u99 99),Z5974,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3422,(R Z6808 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1390,(R Z5502 u127 127),Z1390,Z1390⟩,⟨(R Z2450 u127 127),Z6134,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3670,(R Z7265 u99 99),Z3670,Z3670⟩⟩,⟨⟨Z605,(R Z5205 u90 90),Z605,Z605⟩,⟨(R Z1706 u99 99),(R (R Z5582 u93 93) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 Z2813 126),(R (R Z6312 u28 28) u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3884⟩,⟨⟨Z873,(R (R Z5320 u48 48) u90 90),Z873,Z873⟩,⟨Z1969,(R (R Z5734 u48 48) u117 117),Z1969,Z1969⟩,⟨(R u57 Z3033 57),Z6492,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4912 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5016,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R (R Z5411 u90 90) u127 127),Z1182,Z1182⟩,⟨(R u76 Z2278 76),Z6006,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3475,Z6895,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5522 u36 36) u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u57 Z2525 57),Z6180,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3735,Z7489,Z3735,Z3735⟩⟩,⟨⟨Z653,(R (R Z5234 u93 93) u127 127),Z653,Z653⟩,⟨Z1752,(R Z5607 u127 127),Z1752,Z1752⟩,⟨Z2857,Z6358,Z2857,Z2857⟩,Z4248⟩,⟨⟨Z917,(R (R Z5337 u90 90) u93 93),Z917,Z917⟩,⟨(R u57 Z2089 57),(R Z5792 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6534 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4935⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5043 u117 117),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1228,(R (R Z5427 u93 93) u117 117),Z1228,Z1228⟩,⟨Z2323,Z6050,Z2323,Z2323⟩,⟨Z3524,(R Z6997 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5156 u84 84) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1566,(R (R Z5547 u93 93) u117 117),Z1566,Z1566⟩,⟨Z2632,Z6220,Z2632,Z2632⟩,⟨Z3789,(R Z7591 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R Z703 u94 94),Z5272,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),(R Z5632 u48 48),(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,⟨(R u57 Z2941 57),Z6402,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4358⟩,⟨⟨Z976,(R (R Z5353 u36 36) u90 90),Z976,Z976⟩,⟨Z2145,(R Z5820 u48 48),Z2145,Z2145⟩,⟨Z3322,Z6580,Z3322,Z3322⟩,(R (R Z4951 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4976 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 Z1078 30),(R Z5379 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2204,(R Z5863 u117 117),Z2204,Z2204⟩,⟨Z3380,Z6660,Z3380,Z3380⟩⟩,⟨⟨Z295,(R Z5071 u84 84),Z295,Z295⟩,⟨(R Z1363 u28 28),(R Z5481 u48 48),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2423 u15 15) u39 39) u48 48),(R Z6110 u80 80),(R (R (R Z2423 u15 15) u39 39) u48 48),(R (R (R Z2423 u15 15) u39 39) u48 48)⟩,⟨Z3633,Z7203,Z3633,Z3633⟩⟩,⟨⟨(R u76 Z581 76),(R Z5193 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z5568 u48 48) u93 93) u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6272,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3860,(R Z7765 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z833,(R Z5306 u127 127),Z833,Z833⟩,⟨(R Z1922 u117 117),(R (R (R Z5689 u36 36) u48 48) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6450,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4640⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4994 u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1127 u94 94),(R (R Z5398 u48 48) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2241 u99 99),Z5982,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3428,Z6880,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z366 71),(R Z5091 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1427,(R Z5510 u93 93),Z1427,Z1427⟩,⟨Z2481,(R Z6144 u99 99),Z2481,Z2481⟩,⟨Z3692,Z7289,Z3692,Z3692⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5214,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1729,(R (R Z5586 u93 93) u127 127),Z1729,Z1729⟩,⟨Z2825,(R (R Z6322 u80 80) u99 99),Z2825,Z2825⟩,(R Z4066 u93 93)⟩,⟨⟨Z882,(R Z5324 u90 90),Z882,Z882⟩,⟨(R Z1976 u104 104),(R Z5764 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z3048 121),Z6500,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5023,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R Z5415 u90 90),Z1193,Z1193⟩,⟨(R u76 Z2283 76),Z6018,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3498,Z6906,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z431 65),(R Z5124 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5526 u36 36) u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2548 121),Z6188,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3754,(R Z7502 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u30 Z658 30),(R Z5240 u48 48),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1756,Z5612,Z1756,Z1756⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6366,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R Z4262 u90 90)⟩,⟨⟨(R Z938 u3 3),(R Z5341 u90 90),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u121 Z2112 121),(R (R Z5798 u48 48) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3205 126),(R (R Z6544 u28 28) u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5050 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5435,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2336,Z6058,Z2336,Z2336⟩,⟨Z3547,Z7042,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5163 u84 84),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R Z1577 u15 15),(R Z5551 u93 93),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u116 Z2640 116),Z6232,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3806,Z7627,Z3806,Z3806⟩⟩,⟨⟨(R u71 Z746 71),(R Z5278 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 Z1860 116),(R Z5636 u48 48),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2949 121),(R Z6410 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4394 u48 48) u93 93)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5357 u36 36) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5829,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3331,Z6600,Z3331,Z3331⟩,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4980,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 Z1093 30),(R Z5384 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2210,Z5958,Z2210,Z2210⟩,⟨Z3386,Z6690,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5076 u36 36) u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1372,(R Z5487 u127 127),Z1372,Z1372⟩,⟨Z2428,Z6118,Z2428,Z2428⟩,⟨Z3644,Z7237,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z588 76),(R Z5197 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1666 1),(R (R Z5573 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6292,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,Z3864⟩,⟨⟨(R u65 Z847 65),(R Z5311 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 Z1928 40),(R (R Z5698 u36 36) u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z3019 57),Z6460,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4720 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5001 u36 36) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),(R (R (R Z5402 u48 48) u90 90) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R Z5990 u28 28),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3445,Z6887,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5102 u84 84) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1448 30),(R (R Z5514 u48 48) u93 93),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6160,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3708,(R Z7358 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z626,(R Z5224 u93 93),Z626,Z626⟩,⟨(R Z1736 u36 36),(R (R Z5591 u36 36) u48 48),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2832,(R Z6334 u80 80),Z2832,Z2832⟩,(R Z4118 u127 127)⟩,⟨⟨Z897,(R (R Z5329 u90 90) u93 93),Z897,Z897⟩,⟨(R (R Z2024 u99 99) u104 104),Z5776,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3071,Z6510,Z3071,Z3071⟩,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5033,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1203 u8 8),(R (R Z5419 u36 36) u93 93),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u76 Z2288 76),Z6030,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3505,Z6971,Z3505,Z3505⟩⟩,⟨⟨Z460,(R Z5140 u84 84),Z460,Z460⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5531 u36 36) u93 93) u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6198,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3775,(R Z7527 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u30 Z669 30),(R Z5246 u127 127),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1761,(R Z5618 u48 48),Z1761,Z1761⟩,⟨(R u40 Z2888 40),(R Z6376 u99 99),(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R (R Z4298 u90 90) u117 117)⟩,⟨⟨(R Z943 u3 3),(R (R Z5345 u48 48) u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u121 Z2121 121),Z5802,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6558 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4943 u90 90)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z5057 u84 84) u90 90),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u57 Z1248 57),Z5441,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2377 126),Z6068,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3563,Z7107,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5174 u48 48) u84 84) u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5555 u93 93) u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u116 Z2648 116),Z6240,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3824,Z7639,Z3824,Z3824⟩⟩,⟨⟨(R Z754 u80 80),(R Z5288 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1876,(R Z5646 u127 127),Z1876,Z1876⟩,⟨(R u121 Z2953 121),Z6418,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨Z1032,(R (R (R Z5362 u36 36) u90 90) u127 127),Z1032,Z1032⟩,⟨Z2171,(R Z5836 u127 127),Z2171,Z2171⟩,⟨Z3341,Z6614,Z3341,Z3341⟩,(R Z4962 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36586 ok36586)
