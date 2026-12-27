import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38902 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15301927012) (lf 882790193923620890) (lf 155653)) (node (lf 103915728511141) (lf 16643981370) (lf 103915728511141) (lf 103915728511141)) (node (lf 48934106587159) (lf 138001997799494) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826975096895) (lf 1103500668712976446) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 95118293082253) (lf 1035951068658057312) (lf 6494019616045590200356) (lf 95118293082253)) (node (lf 136352328261814) (lf 1116992771199549494) (lf 136352328261814) (lf 136352328261814)) (node (lf 139652943691934) (lf 1130512367516958732) (lf 139652943691934) (lf 139652943691934)) (node (lf 3293473) (lf 7453178234893030866952) (lf 3293473) (lf 3293473))) (node (node (lf 12416376969) (lf 94563771711528) (lf 891813892698193962) (lf 12416376969)) (node (lf 6778560579) (lf 7114276922) (lf 6778560579) (lf 6778560579)) (node (lf 15504023753) (lf 1130493676758532122) (lf 15504023753) (lf 15504023753)) (node (lf 3359063) (lf 7453151215494289850380) (lf 3359063) (lf 3359063))) (node (node (lf 12013838499) (lf 123156845821996) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 116554273046612) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056439) (lf 134702523793446) (lf 2056439) (lf 2056439)) (node (lf 85771235426332) (lf 7231817312605183361044) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 1335435) (lf 1144014369970962486) (lf 7453277323980437848090) (lf 1335435)) (node (lf 167130062790700) (lf 126457259802696) (lf 167130062790700) (lf 167130062790700)) (node (lf 66526426882133) (lf 1103472077786349576) (lf 66526426882133) (lf 66526426882133)) (node (lf 3219847) (lf 1103500669518282826) (lf 3219847) (lf 3219847))) (node (node (lf 1695903) (lf 900805692213231644) (lf 909828290805055524) (lf 1695903)) (node (lf 1432179870104240182) (lf 900819988146356278) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 7181492323) (lf 1103473178103300116) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 7969732104954111623176) (lf 3522861) (lf 3522861))) (node (node (lf 50031738707987) (lf 17046683688) (lf 7969876242132420296752) (lf 50031738707987)) (node (lf 56629748359235) (lf 8412616123096857378880) (lf 56629748359235) (lf 56629748359235)) (node (lf 109412288176133265261609034) (lf 1103500666297057306) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391845) (lf 7453178237092054122508) (lf 3391845) (lf 3391845))) (node (node (lf 125355399856260) (lf 864785693569187884) (lf 125355399856260) (lf 125355399856260)) (node (lf 909391) (lf 126450683035734) (lf 909391) (lf 909391)) (node (lf 2007253) (lf 1103512761730449446) (lf 2007253) (lf 2007253)) (node (lf 85771235967004) (lf 7305649324896429572116) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 9463472261) (lf 1008916277022687304) (lf 909817289648668704) (lf 9463472261)) (node (lf 30239992635415) (lf 868438) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272265) (lf 1130512367248523272) (lf 15101272265) (lf 15101272265)) (node (lf 3326217) (lf 6493884492663606050824) (lf 3326217) (lf 3326217))) (node (node (lf 10403111059) (lf 819740900128636956) (lf 8781623046772594769956) (lf 10403111059)) (node (lf 175926223028256) (lf 9371972910223507357750) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789605) (lf 1130525562193559572) (lf 15369789605) (lf 15369789605)) (node (lf 3244351) (lf 7305703361494888349704) (lf 3244351) (lf 3244351))) (node (node (lf 103914386186389) (lf 109958276907048) (lf 999906881764573252) (lf 103914386186389)) (node (lf 1035937878814244998) (lf 8486511185782886891584) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438324303) (lf 138001997414432) (lf 69826438324303) (lf 69826438324303)) (node (lf 3342703) (lf 6272640659568023879692) (lf 3342703) (lf 3342703))) (node (node (lf 22542605918217) (lf 94565114265644) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510207049) (lf 123152416637018) (lf 6510207049) (lf 6510207049)) (node (lf 17114783927) (lf 138001058758704) (lf 17114783927) (lf 17114783927)) (node (lf 126452897726504) (lf 8191264177221939052564) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 145140366778372) (lf 125353386082390) (lf 891820483057057824) (lf 145140366778372)) (node (lf 101717107859607) (lf 136354743648356) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034775) (lf 1130485979237498892) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 8191020976244990836744) (lf 3162391) (lf 3162391))) (node (node (lf 954848892909928580) (lf 9371846795140289593372) (lf 7305793449980110340134) (lf 954848892909928580)) (node (lf 6644392003) (lf 109957203165242) (lf 6644392003) (lf 6644392003)) (node (lf 13208400242012120989734) (lf 1103486372377247766) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490121) (lf 8191246156226359771144) (lf 3490121) (lf 3490121))) (node (node (lf 14966841503) (lf 139646433148968) (lf 7969903271426765963326) (lf 14966841503)) (node (lf 13490512069) (lf 1035937872303800392) (lf 13490512069) (lf 13490512069)) (node (lf 958515) (lf 1130507971080994852) (lf 958515) (lf 958515)) (node (lf 3187075) (lf 7305793435686459179020) (lf 3187075) (lf 3187075))) (node (node (lf 1417261) (lf 12214550582) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623764) (lf 9371981940512506298464) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2089211) (lf 134703463465030) (lf 2089211) (lf 2089211)) (node (lf 1144008872412823596) (lf 7453250300183650320406) (lf 1144008872412823596) (lf 1144008872412823596))))) (node (node (node (node (lf 548883) (lf 1138794) (lf 6272631660065350516762) (lf 548883)) (node (lf 103915460010125) (lf 12885639232) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641470535) (lf 138004682154094) (lf 52232641470535) (lf 52232641470535)) (node (lf 14093884496544902398014) (lf 1103490773510832196) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 774698310208405636) (lf 1144037459983581280) (lf 7305676355290286866468) (lf 774698310208405636)) (node (lf 32439015923739) (lf 864791189785149494) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338081) (lf 1130514566540247052) (lf 6510338081) (lf 6510338081)) (node (lf 3211559) (lf 792708304429383688) (lf 3211559) (lf 3211559))) (node (node (lf 14563844233) (lf 12214255656) (lf 7453367404769078444074) (lf 14563844233)) (node (lf 6778691653) (lf 123152416636986) (lf 6778691653) (lf 6778691653)) (node (lf 2040037) (lf 1130496975293464602) (lf 2040037) (lf 2040037)) (node (lf 3342681) (lf 5682272791614206427148) (lf 3342681) (lf 3342681))) (node (node (lf 15235080355) (lf 136350985551916) (lf 15235080355) (lf 15235080355)) (node (lf 13624688778) (lf 1144030862041071700) (lf 13624688778) (lf 13624688778)) (node (lf 2056419) (lf 1103489671985922086) (lf 2056419) (lf 2056419)) (node (lf 10470121500) (lf 738671705165398036) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1597603) (lf 126452897726522) (lf 7305793443383040573466) (lf 1597603)) (node (lf 11879686289) (lf 14227783764) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332425) (lf 1130494775062216712) (lf 53332287332425) (lf 53332287332425)) (node (lf 3285391) (lf 1130534361910591562) (lf 3285391) (lf 3285391))) (node (node (lf 11879456905) (lf 8264916049926136627228) (lf 7453340379872779288612) (lf 11879456905)) (node (lf 106115691372703) (lf 100061598629942) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789603) (lf 1103478675661520916) (lf 15369789603) (lf 15369789603)) (node (lf 3260721) (lf 7305658325498614562824) (lf 3260721) (lf 3260721))) (node (node (lf 1270064576834265106) (lf 1144014369366392872) (lf 8191264192615101841456) (lf 1270064576834265106)) (node (lf 47834057990211) (lf 8265096213702441074752) (lf 47834057990211) (lf 47834057990211)) (node (lf 7315742821) (lf 134701180551200) (lf 7315742821) (lf 7315742821)) (node (lf 3539301) (lf 765688905285763084) (lf 3539301) (lf 3539301))) (node (node (lf 56628540153895) (lf 8412616112101741101100) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 1026943867054456918) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 1130507971483648042) (lf 8121147479) (lf 8121147479)) (node (lf 94567328481320) (lf 828753600833699860) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 10000375941) (lf 1117002668079775816) (lf 891803990382395424) (lf 10000375941)) (node (lf 65424633159703) (lf 15301640282) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905995) (lf 1130514566271811592) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260685) (lf 5534689829625983565832) (lf 3260685) (lf 3260685))) (node (node (lf 14161240211) (lf 85767947239452) (lf 828759099599880230) (lf 14161240211)) (node (lf 106115691389105) (lf 1144014369366818870) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074083391570215076) (lf 1130488178931875862) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 891813890416492552) (lf 3408193) (lf 3408193))) (node (node (lf 121506572181645) (lf 116554273030184) (lf 999907981276201030) (lf 121506572181645)) (node (lf 4899528773) (lf 9371981922920320254016) (lf 4899528773) (lf 4899528773)) (node (lf 1648386740300070990) (lf 138003205521440) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3424627) (lf 828755799320117260) (lf 3424627) (lf 3424627))) (node (node (lf 1333091880732508168) (lf 1026915280154820652) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5839167571) (lf 1117018059967332442) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583256) (lf 909823889604427824) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 139647037456424) (lf 747680004065984534) (lf 139647037456424) (lf 139647037456424)))) (node (node (node (lf 13490004101) (lf 136348502523990) (lf 909835981346619424) (lf 13490004101)) (node (lf 100617327796375) (lf 139653412798566) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909938767) (lf 137998104789004) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293463) (lf 6051207670890045292552) (lf 3293463) (lf 3293463))) (node (node (lf 152837887811602) (lf 1008892084881145884) (lf 7969885243834116915238) (lf 152837887811602)) (node (lf 14161584323) (lf 109958276907066) (lf 14161584323) (lf 14161584323)) (node (lf 16577847527) (lf 1103490770423824406) (lf 16577847527) (lf 16577847527)) (node (lf 3457357) (lf 8191327221019652587528) (lf 3457357) (lf 3457357))) (node (node (lf 158336117121052) (lf 139646433181736) (lf 8191246189211708604484) (lf 158336117121052)) (node (lf 13490512009) (lf 1117002666804461640) (lf 13490512009) (lf 13490512009)) (node (lf 974899) (lf 1130512369127571492) (lf 974899) (lf 974899)) (node (lf 3416479) (lf 7969885229540465754124) (lf 3416479) (lf 3416479))) (node (node (lf 24741897609229) (lf 12214681654) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 1117019159479009382) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056413) (lf 111063023444042) (lf 2056413) (lf 2056413)) (node (lf 1105978) (lf 7453340372176197894166) (lf 1105978) (lf 1105978))))) (node (node (node (node (lf 1138821) (lf 100064886734902) (lf 6272640667264605274138) (lf 1138821)) (node (lf 8707655931444491223180) (lf 12885770304) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 65427317907479) (lf 1103463281693196296) (lf 65427317907479) (lf 65427317907479)) (node (lf 140203773386943) (lf 1130525565414785092) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1187979) (lf 126453166194790) (lf 828759099465662500) (lf 1187979)) (node (lf 12953559197) (lf 864791191127326774) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095064) (lf 1130534357749841932) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457321) (lf 909801896485847048) (lf 3457321) (lf 3457321))) (node (node (lf 118757323341960) (lf 14227767336) (lf 8781559999676346351658) (lf 118757323341960)) (node (lf 1026937276696404162) (lf 126450951569466) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136354878750920) (lf 1103486372645683226) (lf 136354878750920) (lf 136354878750920)) (node (lf 3473755) (lf 6051225687487578062860) (lf 3473755) (lf 3473755))) (node (node (lf 55528357437477) (lf 864785690750566444) (lf 55528357437477) (lf 55528357437477)) (node (lf 614413) (lf 9150593983432754987092) (lf 614413) (lf 614413)) (node (lf 1859763) (lf 909818392046288934) (lf 1859763) (lf 1859763)) (node (lf 954848891969896476) (lf 855765297221861396) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1409359877) (lf 105562176667712) (lf 8191264180520473935898) (lf 1409359877)) (node (lf 3691405347) (lf 126458065109076) (lf 3691405347) (lf 3691405347)) (node (lf 12691792317210438565960) (lf 1130500272620437512) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3514795) (lf 1103512765488545886) (lf 3514795) (lf 3514795))) (node (node (lf 1812111379) (lf 105563585773596) (lf 7969876235535350530084) (lf 1812111379)) (node (lf 105565935550622) (lf 1144014369366655030) (lf 105565935550622) (lf 105565935550622)) (node (lf 59930162520133) (lf 1130507970007253012) (lf 59930162520133) (lf 59930162520133)) (node (lf 3424567) (lf 8781397851398063046664) (lf 3424567) (lf 3424567))) (node (node (lf 86871821664394) (lf 6040272936) (lf 891817192172601406) (lf 86871821664394)) (node (lf 12027664488512367419458) (lf 1008911876090413120) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 7315693613) (lf 138000118136864) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 891789696731185164) (lf 3457383) (lf 3457383))) (node (node (lf 1324114369164140578) (lf 954857684774584364) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14966972619) (lf 1035953265466703958) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 909820591069544490) (lf 8523800631) (lf 8523800631)) (node (lf 9328607272) (lf 7969759133148945661972) (lf 9328607272) (lf 9328607272)))) (node (node (node (lf 13221666949) (lf 1008922873824018516) (lf 891809487940616224) (lf 13221666949)) (node (lf 11437512780695877238806) (lf 17046683738) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696389844703002698) (lf 1130525561388253192) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244303) (lf 6124985639985762959368) (lf 3244303) (lf 3244303))) (node (node (lf 1243008891726479364) (lf 864776896402423836) (lf 855785095410728998) (lf 1243008891726479364)) (node (lf 106115624304816) (lf 105559156588602) (lf 106115624304816) (lf 106115624304816)) (node (lf 56631493189671) (lf 1130493676490096662) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457347) (lf 7231979435594699227144) (lf 3457347) (lf 3457347))) (node (node (lf 990895282651873420) (lf 116555346772008) (lf 1071967774337515594) (lf 990895282651873420)) (node (lf 4899528713) (lf 954873078205808712) (lf 4899528713) (lf 4899528713)) (node (lf 140203773452495) (lf 1103473179177041956) (lf 140203773452495) (lf 140203773452495)) (node (lf 3252619) (lf 7453277316283856453644) (lf 3252619) (lf 3252619))) (node (node (lf 58827831877675) (lf 1116987273641803820) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839151123) (lf 1144040757645852762) (lf 5839151123) (lf 5839151123)) (node (lf 16712130745) (lf 1103500667773452336) (lf 16712130745) (lf 16712130745)) (node (lf 94567328596012) (lf 6272631657866327261206) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 1269899) (lf 126452897726554) (lf 999910174259494944) (lf 1269899)) (node (lf 9076653869361651925142) (lf 864791188308705334) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913288357382577635406) (lf 1130494775330652172) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3244315) (lf 7231799291609604079624) (lf 3244315) (lf 3244315))) (node (node (lf 10671546515) (lf 1144000075715526684) (lf 8191264187117543702566) (lf 10671546515)) (node (lf 15235342531) (lf 1144030862041055290) (lf 15235342531) (lf 15235342531)) (node (lf 16577781927) (lf 1130522263792844822) (lf 16577781927) (lf 16577781927)) (node (lf 3244369) (lf 6051198665889813790732) (lf 3244369) (lf 3244369))) (node (node (lf 2617548835) (lf 136347495776296) (lf 8191327255104513048646) (lf 2617548835)) (node (lf 14564270217) (lf 9150593976835685220424) (lf 14564270217) (lf 14564270217)) (node (lf 811059) (lf 1103503965503078436) (lf 811059) (lf 811059)) (node (lf 3539325) (lf 8191327223218675843084) (lf 3539325) (lf 3539325))) (node (node (lf 59926672416781) (lf 13422362682) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510599237781) (lf 137998105485324) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007229) (lf 138003608961118) (lf 2007229) (lf 2007229)) (node (lf 14228185172) (lf 7969903249436533407766) (lf 14228185172) (lf 14228185172))))) (node (node (node (node (lf 1204359) (lf 100064886997046) (lf 828755800259641370) (lf 1204359)) (node (lf 1450033) (lf 13422477384) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215052822) (lf 1103466580228128776) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1148555359906676926) (lf 1103500669249847366) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1302667) (lf 139647305891946) (lf 7969786163542802956324) (lf 1302667)) (node (lf 35738356244535) (lf 900819987072614454) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101296856) (lf 1130488178797658132) (lf 15101296856) (lf 15101296856)) (node (lf 3244331) (lf 828752500516749320) (lf 3244331) (lf 3244331))) (node (node (lf 1269787) (lf 15301640232) (lf 972878686393663536) (lf 1269787)) (node (lf 1026937276495052932) (lf 1144050653250650170) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076801099) (lf 1130512368456482842) (lf 61030076801099) (lf 61030076801099)) (node (lf 3440993) (lf 828747003226963980) (lf 3440993) (lf 3440993))) (node (node (lf 125905692565637) (lf 94565114003500) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 9150621005030519259220) (lf 1695823) (lf 1695823)) (node (lf 958565) (lf 1103500667102363686) (lf 958565) (lf 958565)) (node (lf 85771235835932) (lf 972858889278324756) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 2483134469) (lf 1144019867529101376) (lf 765702099425329184) (lf 2483134469)) (node (lf 100067571941522) (lf 737366) (lf 100067571941522) (lf 100067571941522)) (node (lf 136904298930389) (lf 1130507969201946632) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211529) (lf 5682227753418909384712) (lf 3211529) (lf 3211529))) (node (node (lf 5570256915) (lf 125354795368476) (lf 8781541981979301953572) (lf 5570256915)) (node (lf 139650796011678) (lf 1144014369366687798) (lf 139650796011678) (lf 139650796011678)) (node (lf 13134604253569890156580) (lf 1130512368053829652) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440955) (lf 7453250292487068925960) (lf 3440955) (lf 3440955))) (node (node (lf 15944730714125) (lf 1116998268757737512) (lf 1071961177267748926) (lf 15944730714125)) (node (lf 113812943986883) (lf 105560230543424) (lf 113812943986883) (lf 113812943986883)) (node (lf 15906676909) (lf 134702925594656) (lf 15906676909) (lf 15906676909)) (node (lf 3441003) (lf 7231862344203410636812) (lf 3441003) (lf 3441003))) (node (node (lf 1035927981061849222) (lf 94564040491052) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040845519) (lf 1117019159478976598) (lf 16040845519) (lf 16040845519)) (node (lf 17114800375) (lf 1130522265135022122) (lf 17114800375) (lf 17114800375)) (node (lf 9060401192) (lf 7305793440084505690132) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 1368199) (lf 1117009264881107028) (lf 118759604551712) (lf 1368199)) (node (lf 101717107957911) (lf 136354475212896) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101304989) (lf 1103463281961631756) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 7231790284410349322248) (lf 3178773) (lf 3178773))) (node (node (lf 117108525670547) (lf 900805693421453340) (lf 972878685722574886) (lf 117108525670547)) (node (lf 4765294659) (lf 105560230330426) (lf 4765294659) (lf 4765294659)) (node (lf 65427854647335) (lf 1130496975025029142) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260743) (lf 7969876220142187741192) (lf 3260743) (lf 3260743))) (node (node (lf 12819095707) (lf 123151745466408) (lf 7453367415764194721854) (lf 12819095707)) (node (lf 48933166948361) (lf 9371900862525073948744) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958065) (lf 1130500274499485732) (lf 1958065) (lf 1958065)) (node (lf 3449251) (lf 909828289194442764) (lf 3449251) (lf 3449251))) (node (node (lf 1342130966965346338) (lf 105565330604086) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 116562394103954) (lf 8486529217773582450784) (lf 116562394103954) (lf 116562394103954)) (node (lf 1040507) (lf 1130534360165761072) (lf 1040507) (lf 1040507)) (node (lf 1035922481624170540) (lf 7453232285785140805654) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 3020005381) (lf 136348770959450) (lf 7305658340891777351716) (lf 3020005381)) (node (lf 12953526455) (lf 100061598400566) (lf 12953526455) (lf 12953526455)) (node (lf 123160269275294) (lf 138001058463756) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178785) (lf 8191029983444245594120) (lf 3178785) (lf 3178785))) (node (node (lf 819742003734659206) (lf 1116978477548781596) (lf 7453277332776530870314) (lf 819742003734659206)) (node (lf 1613893) (lf 139646433148986) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 1130534358420930582) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391829) (lf 828743704692031500) (lf 3391829) (lf 3391829))) (node (node (lf 3422904355) (lf 109962706092076) (lf 3422904355) (lf 3422904355)) (node (lf 7181295691) (lf 9371972920119112007752) (lf 7181295691) (lf 7181295691)) (node (lf 2056437) (lf 1130496976098770982) (lf 2056437) (lf 2056437)) (node (lf 3441023) (lf 6125012668180596998164) (lf 3441023) (lf 3441023))) (node (node (lf 97318390292645) (lf 15033172026) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 137999850315814) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1126034063100707004) (lf 1130512370872401982) (lf 1126034063100707004) (lf 1126034063100707004)) (node (lf 1106010) (lf 747682203089240090) (lf 1106010) (lf 1106010)))))) (node (node (node (node (node (lf 286725) (lf 15301959780) (lf 891797393312579610) (lf 286725)) (node (lf 97318390243469) (lf 109964048269376) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 138002266234954) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826438225983) (lf 1130522266477199422) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 95118293049477) (lf 123154631311456) (lf 828755800930730020) (lf 95118293049477)) (node (lf 34638576115755) (lf 1144014369366425654) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843297) (lf 909804098395127820) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 738665108095631368) (lf 3326241) (lf 3326241))) (node (node (lf 14563860617) (lf 94564040146984) (lf 909828291207708714) (lf 14563860617)) (node (lf 5704851525) (lf 136347495645242) (lf 5704851525) (lf 5704851525)) (node (lf 2040039) (lf 1103473178505953306) (lf 2040039) (lf 2040039)) (node (lf 3424599) (lf 7969660049559096819724) (lf 3424599) (lf 3424599))) (node (node (lf 15235063971) (lf 125355869110316) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 1008922871206690900) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023651) (lf 101166210834470) (lf 2023651) (lf 2023651)) (node (lf 774704906874748956) (lf 7305604288900155785236) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 1597579) (lf 9328869434) (lf 909828290133966874) (lf 1597579)) (node (lf 167130062790696) (lf 13422641224) (lf 167130062790696) (lf 167130062790696)) (node (lf 53332287348809) (lf 1130493675550572552) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 1130522267282505802) (lf 3227907) (lf 3227907))) (node (node (lf 927828394321723526) (lf 1116978477548240924) (lf 972878685588357156) (lf 927828394321723526)) (node (lf 1432213955031851066) (lf 9150485880549023481910) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 6913024067) (lf 1130494775867523092) (lf 6913024067) (lf 6913024067)) (node (lf 3178801) (lf 828753600028393480) (lf 3178801) (lf 3178801))) (node (node (lf 1270046982634954770) (lf 900819985864507432) (lf 7453376415266868084784) (lf 1270046982634954770)) (node (lf 47834058006599) (lf 9150485886046581620800) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288176133265261609002) (lf 1130522264061280282) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424613) (lf 7969687071156861091852) (lf 3424613) (lf 3424613))) (node (node (lf 125355869642884) (lf 9371810775139363586092) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 7114276950) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 1130534359494672422) (lf 2023543) (lf 2023543)) (node (lf 1116978478555529244) (lf 7453223277486374420500) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 10000343173) (lf 1026930675263766600) (lf 792724797103849504) (lf 10000343173)) (node (lf 34638307581975) (lf 16643981398) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 909801899371872264) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 7231754255613330292744) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 819740901202378780) (lf 828755801064947750) (lf 12013723795)) (node (lf 175926222913568) (lf 1035927976967716918) (lf 175926222913568) (lf 175926222913568)) (node (lf 15906676933) (lf 1103512760522489876) (lf 15906676933) (lf 15906676933)) (node (lf 3277119) (lf 7453277314084833198088) (lf 3277119) (lf 3277119))) (node (node (lf 103914386186381) (lf 1117002666804314152) (lf 1071964475802632260) (lf 103914386186381)) (node (lf 1035941177416278150) (lf 9150593972437638709312) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826438291535) (lf 134703730999328) (lf 69826438291535) (lf 69826438291535)) (node (lf 3482023) (lf 828753600296828940) (lf 3482023) (lf 3482023))) (node (node (lf 26940786663433) (lf 1144008871808548908) (lf 26940786663433) (lf 26940786663433)) (node (lf 794697) (lf 1117015860944044122) (lf 794697) (lf 794697)) (node (lf 16577781943) (lf 1130507971886301232) (lf 16577781943) (lf 16577781943)) (node (lf 126453166161960) (lf 693636808134836246) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 1188989886728839172) (lf 126452897726550) (lf 909834881834975264) (lf 1188989886728839172)) (node (lf 135802102669479) (lf 139653278580836) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690034767) (lf 1103466580496564236) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211543) (lf 8781316786604770230280) (lf 3211543) (lf 3211543))) (node (node (lf 1237015) (lf 954848888949997596) (lf 7453367402570055188518) (lf 1237015)) (node (lf 97322144410151951708749891) (lf 1008916274136809530) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16040911075) (lf 1130507970141470742) (lf 16040911075) (lf 16040911075)) (node (lf 3195211) (lf 7969903241739952013320) (lf 3195211) (lf 3195211))) (node (node (lf 999903581552459926) (lf 123151745499176) (lf 8191327250706466537534) (lf 999903581552459926)) (node (lf 110514274869385) (lf 1144024264971305032) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007735) (lf 1103489671851704356) (lf 1007735) (lf 1007735)) (node (lf 3219847) (lf 7453367388276404027404) (lf 3219847) (lf 3219847))) (node (node (lf 26941055131685) (lf 123157516910646) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974708232082422267924) (lf 9372063005305799114848) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007725) (lf 138001998348358) (lf 1007725) (lf 1007725)) (node (lf 1144008872681259052) (lf 7305703369191469744150) (lf 1144008872681259052) (lf 1144008872681259052))))) (node (node (node (node (lf 548899) (lf 16644104312) (lf 6493992588950267789338) (lf 548899)) (node (lf 130303739076749) (lf 123158187999296) (lf 130303739076749) (lf 130303739076749)) (node (lf 47834326425623) (lf 1103458883646619656) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310388959) (lf 1130512371275055172) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 774704907479523466) (lf 1035953267949748324) (lf 7453250307880231714852) (lf 774704907479523466)) (node (lf 11585104751532957909034) (lf 864791190053584950) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510288929) (lf 1103500665357533196) (lf 6510288929) (lf 6510288929)) (node (lf 3227943) (lf 101164196823048) (lf 3227943) (lf 3227943))) (node (node (lf 14564139157) (lf 475176) (lf 7453376411968333201450) (lf 14564139157)) (node (lf 117111478853827) (lf 1117015860944044090) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876169) (lf 1130500273828397082) (lf 1876169) (lf 1876169)) (node (lf 3359067) (lf 7231799293808627335180) (lf 3359067) (lf 3359067))) (node (node (lf 12013887651) (lf 139649520484396) (lf 12013887651) (lf 12013887651)) (node (lf 113263322349706) (lf 1008922871206723668) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056403) (lf 1130511269750145062) (lf 2056403) (lf 2056403)) (node (lf 819740903416971292) (lf 747678904554356756) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 7158066364012550996100) (lf 126453166161978) (lf 7453367395972985421850) (lf 7158066364012550996100)) (node (lf 12953460881) (lf 14227816532) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769429) (lf 1103475376321282056) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 1103503968992739416) (lf 3318163) (lf 3318163))) (node (node (lf 96766755176584) (lf 774704904928591900) (lf 7969849213937586257956) (lf 96766755176584)) (node (lf 140200686117047) (lf 1008906378532274230) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007331) (lf 1130500273425743892) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 7453232278088559411208) (lf 3309873) (lf 3309873))) (node (node (lf 711654513434574986) (lf 109955995090984) (lf 8781560002974881234992) (lf 711654513434574986)) (node (lf 56630151012419) (lf 9150539929242110165056) (lf 56630151012419) (lf 56630151012419)) (node (lf 893035) (lf 137999715434528) (lf 893035) (lf 893035)) (node (lf 3359079) (lf 101164465258508) (lf 3359079) (lf 3359079))) (node (node (lf 1324087979945549858) (lf 900814490588217388) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 7449731143) (lf 123152416637014) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 1130511270018580522) (lf 8121147447) (lf 8121147447)) (node (lf 1105960) (lf 7305658332095684329492) (lf 1105960) (lf 1105960)))) (node (node (node (lf 11074117765) (lf 1144024265575612488) (lf 909818389160312864) (lf 11074117765)) (node (lf 11437260579116744491030) (lf 15435874394) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909905947) (lf 1103500665089097736) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 5682263782215928414216) (lf 3293453) (lf 3293453))) (node (node (lf 7748434236364146507923) (lf 1116978477548388380) (lf 7305703377987562766374) (lf 7748434236364146507923)) (node (lf 106115557171377) (lf 900825483422728250) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 134700240994326) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 909828288926007304) (lf 3440961) (lf 3440961))) (node (node (lf 846763051944411276) (lf 1008922871206674472) (lf 1071965575314260038) (lf 846763051944411276)) (node (lf 48933166964805) (lf 1116998268758081600) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718439) (lf 134705073340448) (lf 17114718439) (lf 17114718439)) (node (lf 3473779) (lf 7453250294686092181516) (lf 3473779) (lf 3473779))) (node (node (lf 1333091880732491784) (lf 9150611975841031946284) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6107603027) (lf 1144039658134208602) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 1103492971191943216) (lf 206716307161204) (lf 206716307161204)) (node (lf 11543830572) (lf 891795194289324054) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 13490069641) (lf 136348770959446) (lf 972886377069330464) (lf 13490069641)) (node (lf 105015642742935) (lf 16643981418) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451415) (lf 1103472078054785036) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326231) (lf 6124994647185017716744) (lf 3326231) (lf 3326231))) (node (node (lf 1252047979033059346) (lf 1035913683048022044) (lf 8191246172719034187814) (lf 1252047979033059346)) (node (lf 15235326147) (lf 1117002666804314170) (lf 15235326147) (lf 15235326147)) (node (lf 16040911047) (lf 1130512368188047382) (lf 16040911047) (lf 16040911047)) (node (lf 3490125) (lf 5534689831825006821388) (lf 3490125) (lf 3490125))) (node (node (lf 1297089473536073756) (lf 1026943867054456872) (lf 8781541999571487998020) (lf 1297089473536073756)) (node (lf 14564270277) (lf 1144024264971337800) (lf 14564270277) (lf 14564270277)) (node (lf 1007715) (lf 1103492970386636836) (lf 1007715) (lf 1007715)) (node (lf 3441021) (lf 7969903243938975268876) (lf 3441021) (lf 3441021))) (node (node (lf 59926403964941) (lf 136351656640566) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330785989) (lf 9372063008604333998182) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056381) (lf 138002266783818) (lf 2056381) (lf 2056381)) (node (lf 1138746) (lf 7305793441184017317910) (lf 1138746) (lf 1138746))))) (node (node (node (node (lf 1204357) (lf 900819990092513334) (lf 828753601236353050) (lf 1204357)) (node (lf 8707709976289488486540) (lf 136352327729216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 65426780905495) (lf 1130484879457419272) (lf 65426780905495) (lf 65426780905495)) (node (lf 1148555360443678942) (lf 1103512763743715396) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1187975) (lf 1117019160485757030) (lf 7231916400593078714404) (lf 1187975)) (node (lf 12684992669) (lf 9371810780636921724982) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095064) (lf 1103464382010146836) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522857) (lf 972852292208558088) (lf 3522857) (lf 3522857))) (node (node (lf 118759605059732) (lf 704552) (lf 855785096081817648) (lf 118759605059732)) (node (lf 954873085387358340) (lf 1144040757645852730) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030211084363) (lf 1130507970409906202) (lf 61030211084363) (lf 61030211084363)) (node (lf 3277151) (lf 6125012663782550487052) (lf 3277151) (lf 3277151))) (node (node (lf 10773096719422698307588) (lf 900814488306401324) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7315480589) (lf 9371954912317672259668) (lf 7315480589) (lf 7315480589)) (node (lf 1728691) (lf 1103492970520854566) (lf 1728691) (lf 1728691)) (node (lf 954848892238331932) (lf 882786895388737556) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 2483101701) (lf 1035933476472012864) (lf 8781559990880253329434) (lf 2483101701)) (node (lf 3691405331) (lf 14227947604) (lf 3691405331) (lf 3691405331)) (node (lf 12691900403601495457864) (lf 134702523547656) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3547567) (lf 1130534363252768862) (lf 3547567) (lf 3547567))) (node (node (lf 1812127763) (lf 109961632350236) (lf 7453376408669798318116) (lf 1812127763)) (node (lf 139650863194294) (lf 1008906378532306998) (lf 139650863194294) (lf 139650863194294)) (node (lf 13134604257418382426180) (lf 1103489670777962516) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522871) (lf 6494019600652427411464) (lf 3522871) (lf 3522871))) (node (node (lf 1286173) (lf 7114014760) (lf 909831590682116158) (lf 1286173)) (node (lf 12027736546106405347394) (lf 105560230510656) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 892973) (lf 138000520839200) (lf 892973) (lf 892973)) (node (lf 3539303) (lf 909804095509102604) (lf 3539303) (lf 3539303))) (node (node (lf 127005875298467) (lf 8412670155297269645356) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714443) (lf 125351439925334) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 909820591472197674) (lf 7986798679) (lf 7986798679)) (node (lf 109960223064104) (lf 7453277320681902964756) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 13221798021) (lf 1008922874092453972) (lf 909823886718533664) (lf 13221798021)) (node (lf 11437512784544503480342) (lf 125359358771296) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12765696389844703002650) (lf 1103512759717183496) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260687) (lf 6493920521460625080328) (lf 3260687) (lf 3260687))) (node (node (lf 10182981046450943836164) (lf 864776897476165660) (lf 882806693175001126) (lf 10182981046450943836164)) (node (lf 106115624272048) (lf 1008911876090232890) (lf 106115624272048) (lf 106115624272048)) (node (lf 65428391780423) (lf 1103473178237517846) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162439) (lf 7305766411889671651336) (lf 3162439) (lf 3162439))) (node (node (lf 8117414155484147122316) (lf 1117009263874179112) (lf 1071975470918910040) (lf 8117414155484147122316)) (node (lf 48933166964745) (lf 8265096218100487585864) (lf 48933166964745) (lf 48933166964745)) (node (lf 139654017630414) (lf 1130494776941264932) (lf 139654017630414) (lf 139654017630414)) (node (lf 3375481) (lf 7969786150348663422988) (lf 3375481) (lf 3375481))) (node (node (lf 1342104577746755618) (lf 1144008871808679980) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 6107586627) (lf 136347495776346) (lf 6107586627) (lf 6107586627)) (node (lf 16711884985) (lf 1130522265537675312) (lf 16711884985) (lf 16711884985)) (node (lf 94567328858156) (lf 828752501456273430) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 1400971) (lf 126453166162010) (lf 1071967769371164704) (lf 1400971)) (node (lf 9076626847213796245654) (lf 900819985864540214) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862863) (lf 1130496974353940492) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277083) (lf 7305586267904576503816) (lf 3277083) (lf 3277083))) (node (node (lf 12282159251) (lf 9150593952646429409308) (lf 8781559997477323096102) (lf 12282159251)) (node (lf 14161633475) (lf 6040502330) (lf 14161633475) (lf 14161633475)) (node (lf 15503777959) (lf 1103503964563554326) (lf 15503777959) (lf 15503777959)) (node (lf 3260753) (lf 6124985642184786214924) (lf 3260753) (lf 3260753))) (node (node (lf 2885984291) (lf 139646433312808) (lf 8191327257303536304202) (lf 2885984291)) (node (lf 972888033719779464) (lf 9371954905720602493000) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 679987) (lf 1130525563267301412) (lf 679987) (lf 679987)) (node (lf 3359103) (lf 5682272796012252938260) (lf 3359103) (lf 3359103))) (node (node (lf 59926403915789) (lf 14227767354) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311307415701) (lf 137998776573974) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941725) (lf 134706147819630) (lf 1941725) (lf 1941725)) (node (lf 14228217940) (lf 8781559988681230073878) (lf 14228217940) (lf 14228217940))))) (node (node (node (node (lf 1335431) (lf 1008906381149601846) (lf 7453250302382673575962) (lf 1335431)) (node (lf 35737416605737) (lf 13422510152) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777753) (lf 1130488177992351752) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 1103503967784779846) (lf 3162371) (lf 3162371))) (node (node (lf 1695883) (lf 1144050653854679160) (lf 855785095276511268) (lf 1695883)) (node (lf 69823350956091) (lf 8265042165009354391606) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 137998641659924) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 7231862342004387381256) (lf 3260715) (lf 3260715))) (node (node (lf 32437539397651) (lf 15435874344) (lf 7453340386469849055280) (lf 32437539397651)) (node (lf 1026937276696404100) (lf 7822320312737077985344) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61030076801067) (lf 909811794976522266) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490145) (lf 7010456379322219577356) (lf 3490145) (lf 3490145))) (node (node (lf 94569074278532) (lf 864785692495446060) (lf 94569074278532) (lf 94569074278532)) (node (lf 647243) (lf 1117009263874359380) (lf 647243) (lf 647243)) (node (lf 958549) (lf 1130522264866586662) (lf 958549) (lf 958549)) (node (lf 1008892087498440732) (lf 6125057704176870785044) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 2483200005) (lf 109960223178824) (lf 792723697592205344) (lf 2483200005)) (node (lf 1499191) (lf 15033172054) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 1103489669972656136) (lf 15101272277) (lf 15101272277)) (node (lf 3227913) (lf 630578716770140168) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 10469851164) (lf 7969903257133114802212) (lf 10134659219)) (node (lf 1581121) (lf 8412724203990356328502) (lf 1581121) (lf 1581121)) (node (lf 107598678076771388835266596) (lf 1103492969312894996) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473723) (lf 7969759126551875895304) (lf 3473723) (lf 3473723))) (node (node (lf 18143888187405) (lf 954873077803057192) (lf 891820490707484740) (lf 18143888187405)) (node (lf 127007486189767) (lf 1116998268757950528) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 138001460477984) (lf 1957999) (lf 1957999)) (node (lf 3457387) (lf 7305649320498383061004) (lf 3457387) (lf 3457387))) (node (node (lf 126456052375686) (lf 1116987273641639980) (lf 126456052375686) (lf 126456052375686)) (node (lf 1071978770998051014) (lf 1144040757645852758) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130791) (lf 1130525563669954602) (lf 16712130791) (lf 16712130791)) (node (lf 9328869416) (lf 7453367392674450538516) (lf 9328869416) (lf 9328869416)))) (node (node (node (lf 1630343) (lf 9060434006) (lf 909831583300042784) (lf 1630343)) (node (lf 105015777091751) (lf 139653010145376) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 666609718919331852) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 7305577260705321746440) (lf 3195157) (lf 3195157))) (node (node (lf 10537312389) (lf 8265042150715703230492) (lf 999900283486847014) (lf 10537312389)) (node (lf 5033730115) (lf 1144019866924613690) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 1130500273559961622) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293511) (lf 8191237149027105013768) (lf 3293511) (lf 3293511))) (node (node (lf 14966579355) (lf 125351037157416) (lf 7969876249829001691198) (lf 14966579355)) (node (lf 5973286921) (lf 109957203279944) (lf 5973286921) (lf 5973286921)) (node (lf 1941681) (lf 134702523777060) (lf 1941681) (lf 1941681)) (node (lf 3473785) (lf 972878683977744396) (lf 3473785) (lf 3473785))) (node (node (lf 11544125578) (lf 109963377180726) (lf 11544125578) (lf 11544125578)) (node (lf 1744981) (lf 1026943867457142880) (lf 1744981) (lf 1744981)) (node (lf 1007723) (lf 134702926594110) (lf 1007723) (lf 1007723)) (node (lf 94567328989228) (lf 7969741119849947774998) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 3020136461) (lf 139647037456474) (lf 7453232293481722200100) (lf 3020136461)) (node (lf 136902151184567) (lf 1026920777309962294) (lf 136902151184567) (lf 136902151184567)) (node (lf 139653010940062) (lf 1130507969470382092) (lf 139653010940062) (lf 139653010940062)) (node (lf 3211553) (lf 693629111553441800) (lf 3211553) (lf 3211553))) (node (node (lf 10134659209) (lf 1144000075715657756) (lf 7969786166841337839658) (lf 10134659209)) (node (lf 4899512387) (lf 123151745499194) (lf 4899512387) (lf 4899512387)) (node (lf 9076870067985174806694) (lf 134700509429786) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424597) (lf 7010429357724455305228) (lf 3424597) (lf 3424597))) (node (node (lf 6644129827) (lf 116559775957036) (lf 6644129827) (lf 6644129827)) (node (lf 6107521091) (lf 9150620998433449492552) (lf 6107521091) (lf 6107521091)) (node (lf 2007267) (lf 1103478676869480486) (lf 2007267) (lf 2007267)) (node (lf 3473791) (lf 6272586620770541846548) (lf 3473791) (lf 3473791))) (node (node (lf 103915728511147) (lf 15301640250) (lf 103915728511147) (lf 103915728511147)) (node (lf 9002984002601856041108) (lf 138000118751274) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089087) (lf 909831586185822270) (lf 2089087) (lf 2089087)) (node (lf 1138778) (lf 765696601867157530) (lf 1138778) (lf 1138778)))))) (node (node (node (node (node (lf 548869) (lf 15436144742) (lf 909811792090497050) (lf 548869)) (node (lf 103915728511117) (lf 116561118134336) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775720983) (lf 134704670924888) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529118) (lf 1130525565012131902) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6346382602072256233604) (lf 1117015861950873696) (lf 7010528450110397169700) (lf 6346382602072256233604)) (node (lf 34638576115739) (lf 7379562420672666271798) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510338137) (lf 1103492968776024076) (lf 6510338137) (lf 6510338137)) (node (lf 3195173) (lf 747672307484590088) (lf 3195173) (lf 3195173))) (node (node (lf 14564139159) (lf 94565113888808) (lf 999900283755282474) (lf 14564139159)) (node (lf 6778593349) (lf 139646433181754) (lf 6778593349) (lf 6778593349)) (node (lf 1892553) (lf 1130494776270176282) (lf 1892553) (lf 1892553)) (node (lf 3490135) (lf 8191020978444014092300) (lf 3490135) (lf 3490135))) (node (node (lf 11476983971) (lf 126455380754476) (lf 11476983971) (lf 11476983971)) (node (lf 12175328519692063694914) (lf 116555346788436) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2023635) (lf 138001058676774) (lf 2023635) (lf 2023635)) (node (lf 774704907143184412) (lf 7453178241490100633620) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1335443) (lf 123154631229498) (lf 999900282681540634) (lf 1335443)) (node (lf 106114751766673) (lf 136352864600136) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769431) (lf 1103473177297993736) (lf 66526963769431) (lf 66526963769431)) (node (lf 3252619) (lf 1130525565817438282) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 94568469331996) (lf 1071957877390688292) (lf 9731940489)) (node (lf 1432213955031851062) (lf 9371846809433940754486) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 6913024035) (lf 1103475377126588436) (lf 6913024035) (lf 6913024035)) (node (lf 3211569) (lf 7010510420318724866056) (lf 3211569) (lf 3211569))) (node (node (lf 1270064574820999186) (lf 100061329932328) (lf 7969885249331675054128) (lf 1270064574820999186)) (node (lf 56630151028807) (lf 9371846814931498893376) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288167125515646877738) (lf 1130525562596212762) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457381) (lf 738667307118886924) (lf 3457381) (lf 3457381))) (node (node (lf 1368103) (lf 7822320301741961707564) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 136347495645270) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 1130500274902138922) (lf 8523817079) (lf 8523817079)) (node (lf 1116978478823964700) (lf 7969732111551181389844) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 11074084997) (lf 1026930675532202056) (lf 101166210138144) (lf 11074084997)) (node (lf 65425170161703) (lf 17046683734) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885001) (lf 1103492968507588616) (lf 16711885001) (lf 16711885001)) (node (lf 3195149) (lf 7305541231908302716936) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 9371765730346996776988) (lf 7453250308979743342630) (lf 14161207443)) (node (lf 106115691421881) (lf 9150620988537844842550) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906676901) (lf 1130534358286712852) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 7969786148149640167432) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230797) (lf 1144024264971190312) (lf 909835988728627270) (lf 121506572230797)) (node (lf 1035941177349128326) (lf 1026926275271098432) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1648378493627318350) (lf 138002265882656) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3359091) (lf 7305658327697637818380) (lf 3359091) (lf 3359091))) (node (node (lf 26940786647049) (lf 1008900881645305900) (lf 26940786647049) (lf 26940786647049)) (node (lf 184724396556360) (lf 1144037459110920282) (lf 184724396556360) (lf 184724396556360)) (node (lf 1144050661371723958) (lf 1103490772168654896) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 9329000488) (lf 828747003898052630) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 1188989886728839172) (lf 126453166162006) (lf 972885277557686304) (lf 1188989886728839172)) (node (lf 135802102669463) (lf 15435907174) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701915) (lf 1130488178260787212) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 5682272789415183171592) (lf 3227927) (lf 3227927))) (node (node (lf 47832446984211) (lf 9150539909450900865052) (lf 8191237165519779430438) (lf 47832446984211)) (node (lf 13356277955) (lf 1026930672914726970) (lf 13356277955) (lf 13356277955)) (node (lf 15504007367) (lf 1103489670912180246) (lf 15504007367) (lf 15504007367)) (node (lf 3293515) (lf 8191264170624869285896) (lf 3293515) (lf 3293515))) (node (node (lf 53330676293661) (lf 7114276904) (lf 7453376426261984362564) (lf 53330676293661)) (node (lf 14564270279) (lf 1008916274136957000) (lf 14564270279) (lf 14564270279)) (node (lf 974947) (lf 1130511269615927332) (lf 974947) (lf 974947)) (node (lf 3375485) (lf 7969876222341210996748) (lf 3375485) (lf 3375485))) (node (node (lf 26941055131661) (lf 125356540198966) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308434414017740820) (lf 1117018059967381604) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 208915397509228) (lf 111063023394890) (lf 208915397509228) (lf 208915397509228)) (node (lf 12214919222) (lf 7453277321781414592534) (lf 12214919222) (lf 12214919222))))) (node (node (node (node (lf 1161964990027153412) (lf 16644137080) (lf 7453223280784909303834) (lf 1161964990027153412)) (node (lf 6936768500368374268044) (lf 125357211287616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 65427317907527) (lf 1130480481410842632) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204310388927) (lf 1103492972534120516) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 774704907278172292) (lf 125353654567012) (lf 7969759141945038684196) (lf 774704907278172292)) (node (lf 11585104751532957909018) (lf 8412580088802280210486) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457315872) (lf 1103503963892465676) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260711) (lf 882780298318970888) (lf 3260711) (lf 3260711))) (node (node (lf 14564139145) (lf 12885426216) (lf 7969903260431649685546) (lf 14564139145)) (node (lf 125908377182403) (lf 1144037459110920250) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711983305) (lf 134702523695130) (lf 16711983305) (lf 16711983305)) (node (lf 3391835) (lf 7305586270103599759372) (lf 3391835) (lf 3391835))) (node (node (lf 15235113123) (lf 7379517379178834346028) (lf 15235113123) (lf 15235113123)) (node (lf 614469) (lf 1026937269984641108) (lf 614469) (lf 614469)) (node (lf 2056371) (lf 1103490771497566246) (lf 2056371) (lf 2056371)) (node (lf 85771235573788) (lf 765693303332274196) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1089541) (lf 9329000506) (lf 7453376403172240179226) (lf 1089541)) (node (lf 105564995944592) (lf 123159530176596) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426865737) (lf 1130496974085505032) (lf 66526426865737) (lf 66526426865737)) (node (lf 3350935) (lf 1103512765085892696) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 9150359765465805717532) (lf 7305793448880598712356) (lf 1204243)) (node (lf 140200686117023) (lf 1035927976699150390) (lf 140200686117023) (lf 140200686117023)) (node (lf 1035953273856082082) (lf 134702523645972) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359031) (lf 7969741112153366380552) (lf 3359031) (lf 3359031))) (node (node (lf 86871888846986) (lf 116553870164008) (lf 8191327243009885143088) (lf 86871888846986)) (node (lf 56630687883331) (lf 9371900858127027437632) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315742765) (lf 137999849668640) (lf 7315742765) (lf 7315742765)) (node (lf 3408231) (lf 855760899175350284) (lf 3408231) (lf 3408231))) (node (node (lf 1324114368224616482) (lf 9150485875051465343020) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 7449862223) (lf 1117015860944044118) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 1103490771766001706) (lf 8523800679) (lf 8523800679)) (node (lf 1138728) (lf 7453232284685629177876) (lf 1138728) (lf 1138728)))) (node (node (node (lf 13221601413) (lf 116557292945492) (lf 909820588183601184) (lf 13221601413)) (node (lf 11437512784544503578662) (lf 868442) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 1130522262853320712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 666607513789169672) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 1144000075715264540) (lf 7453277330577507614758) (lf 1220629)) (node (lf 869299194305118384) (lf 954868679756480570) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029808365639) (lf 137998775877654) (lf 61029808365639) (lf 61029808365639)) (node (lf 3522881) (lf 972878683709308936) (lf 3522881) (lf 3522881))) (node (node (lf 990878240020267148) (lf 1026937269984591912) (lf 972888582535184458) (lf 990878240020267148)) (node (lf 40136939708425) (lf 1144019866924957760) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 138003608223776) (lf 16040911055) (lf 16040911055)) (node (lf 3506547) (lf 7969759128750899150860) (lf 3506547) (lf 3506547))) (node (node (lf 1400875) (lf 9150620983040286703660) (lf 1400875) (lf 1400875)) (node (lf 5704933443) (lf 126450951569498) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264583256) (lf 909823890007081008) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 11543863340) (lf 909809593067241494) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 900799099506311300) (lf 139647037456470) (lf 999907975236206624) (lf 900799099506311300)) (node (lf 7010591510958326464662) (lf 17046683754) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913153249393756520526) (lf 1130493675819008012) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3162395) (lf 6272568599774962565128) (lf 3162395) (lf 3162395))) (node (node (lf 152837888065559) (lf 85769021243420) (lf 8781541983078813581350) (lf 152837888065559)) (node (lf 13624729795) (lf 1144024264971190330) (lf 13624729795) (lf 13624729795)) (node (lf 16040911015) (lf 1130514567211335702) (lf 16040911015) (lf 16040911015)) (node (lf 3178833) (lf 5682263784414951669772) (lf 3178833) (lf 3178833))) (node (node (lf 158336117375009) (lf 1117015860944044072) (lf 8191327254005001420868) (lf 158336117375009)) (node (lf 119310502109321) (lf 8412724213885960978504) (lf 119310502109321) (lf 119310502109321)) (node (lf 1007699) (lf 1130514568150859812) (lf 1007699) (lf 1007699)) (node (lf 3473789) (lf 8191264172823892541452) (lf 3473789) (lf 3473789))) (node (node (lf 26941055082509) (lf 139650191573046) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 1144050653250650218) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007277) (lf 134704671424600) (lf 2007277) (lf 2007277)) (node (lf 12886007872) (lf 7453367393773962166294) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 1335429) (lf 100064618528822) (lf 7453232287984164061210) (lf 1335429)) (node (lf 8707709974640019669132) (lf 139650862661696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151174) (lf 1103464381204840456) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1148555360443678910) (lf 1130534361507938372) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1302673) (lf 1144040758250029158) (lf 7305703376888051138596) (lf 1302673)) (node (lf 105565801250972) (lf 7822320307239519846454) (lf 105565801250972) (lf 105565801250972)) (node (lf 15101313244) (lf 1130485979774369812) (lf 15101313244) (lf 15101313244)) (node (lf 3162411) (lf 6272631650169745866760) (lf 3162411) (lf 3162411))) (node (node (lf 118759605059720) (lf 737320) (lf 891813893100847152) (lf 118759605059720)) (node (lf 1026930679425286276) (lf 136347495776314) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030211084331) (lf 1103489671180615706) (lf 61030211084331) (lf 61030211084331)) (node (lf 3318163) (lf 6272586616372495335436) (lf 3318163) (lf 3318163))) (node (node (lf 88255274378863047984037892) (lf 94564040261676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565261) (lf 1026937270387376212) (lf 565261) (lf 565261)) (node (lf 9224480056518695862450) (lf 909818392448942118) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 85770967367708) (lf 891794094777696276) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 4630585349) (lf 105562176831552) (lf 8191327230915257237530) (lf 4630585349)) (node (lf 12282388643) (lf 136353669906516) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987498056) (lf 138001058430984) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3383707) (lf 5460866824533992112136) (lf 3383707) (lf 3383707))) (node (node (lf 3422740499) (lf 10469687324) (lf 7969885242734605287460) (lf 3422740499)) (node (lf 139650863194270) (lf 1035927976699183158) (lf 139650863194270) (lf 139650863194270)) (node (lf 13134604257418382426148) (lf 1130511268542185492) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359035) (lf 828755799051681800) (lf 3359035) (lf 3359035))) (node (node (lf 18143888236565) (lf 139646432919592) (lf 972881985465417790) (lf 18143888236565)) (node (lf 12027736550504854519879) (lf 1144019866924793920) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1941733) (lf 16443179040) (lf 1941733) (lf 1941733)) (node (lf 3359083) (lf 972854491231813644) (lf 3359083) (lf 3359083))) (node (node (lf 100066766635142) (lf 954857686116761644) (lf 100066766635142) (lf 100066766635142)) (node (lf 14966972615) (lf 1117018059967332438) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 1130514568553513002) (lf 7986798647) (lf 7986798647)) (node (lf 109960491499560) (lf 909828289731313684) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 1122439) (lf 1026937272333533268) (lf 108863999754272) (lf 1122439)) (node (lf 105015777091763) (lf 126458870415456) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765696388194831515674) (lf 1130534357481406472) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293455) (lf 828743704423596040) (lf 3293455) (lf 3293455))) (node (node (lf 10537312403) (lf 9150449837458353291292) (lf 891813892429758502) (lf 10537312403)) (node (lf 106115490054320) (lf 1026926274868150330) (lf 106115490054320) (lf 106115490054320)) (node (lf 65428391780391) (lf 1130494776001740822) (lf 65428391780391) (lf 65428391780391)) (node (lf 3211591) (lf 7453340364479616499720) (lf 3211591) (lf 3211591))) (node (node (lf 990895282651824268) (lf 1144030862041055272) (lf 1071978769453793374) (lf 990895282651824268)) (node (lf 5973286981) (lf 8412670170690432434248) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 1130496975964553252) (lf 1958125) (lf 1958125)) (node (lf 3408249) (lf 882806691430170636) (lf 3408249) (lf 3408249))) (node (node (lf 1342130966025822242) (lf 9372062976718496792620) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 14295916739) (lf 139646433312858) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521802424) (lf 1103503966308384816) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 1008900883591462956) (lf 828753600967917590) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 1663115) (lf 9329000538) (lf 6272640672762163413028) (lf 1663115)) (node (lf 9076653869361651826838) (lf 954863182198292534) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862815) (lf 1130500272888872972) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293467) (lf 7453160220494521352200) (lf 3293467) (lf 3293467))) (node (node (lf 12282224791) (lf 1026906484061798428) (lf 8191327237512327004198) (lf 12282224791)) (node (lf 15235375299) (lf 123151745466426) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 1130525562327777302) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342673) (lf 6272559594774731063308) (lf 3342673) (lf 3342673))) (node (node (lf 3422855203) (lf 100067101294636) (lf 3422855203) (lf 3422855203)) (node (lf 1663051) (lf 1026930673317609544) (lf 1663051) (lf 1663051)) (node (lf 111830139851395718072385586) (lf 1103512761596231716) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3383707) (lf 7453160227091591118868) (lf 3383707) (lf 3383707))) (node (node (lf 11068532859376786292772) (lf 704570) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510330671253) (lf 137999045009434) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941693) (lf 138004682702958) (lf 1941693) (lf 1941693)) (node (lf 1106006) (lf 8191327228716233981974) (lf 1106006) (lf 1106006))))) (node (node (node (node (lf 1597575) (lf 1026920779927552054) (lf 7969759136447480545306) (lf 1597575)) (node (lf 1369129474381414440) (lf 123158724870216) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 53332287348821) (lf 134699301470216) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 1130525565549002822) (lf 3187075) (lf 3187075))) (node (node (lf 1302663) (lf 10469310492) (lf 882806693040783396) (lf 1302663)) (node (lf 69823350956087) (lf 8412616117599299239990) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 1103472078591655956) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 7305649318299359805448) (lf 3309867) (lf 3309867))) (node (node (lf 50029725442067) (lf 868392) (lf 7305793455477668479024) (lf 50029725442067)) (node (lf 1630279) (lf 900825484362317888) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 909811795379175450) (lf 61030076604459) (lf 61030076604459)) (node (lf 3514795) (lf 7231817308207136849932) (lf 3514795) (lf 3514795))) (node (node (lf 125355869642914) (lf 8412580083304722071596) (lf 125355869642914) (lf 125355869642914)) (node (lf 647239) (lf 9372062998708729348180) (lf 647239) (lf 647239)) (node (lf 2040053) (lf 1103503965637296166) (lf 2040053) (lf 2040053)) (node (lf 1026906486276390940) (lf 6493992585651732906004) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 4630683653) (lf 109960491614280) (lf 882795691481792544) (lf 4630683653)) (node (lf 34638307680295) (lf 15301640278) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368585) (lf 1130511267736879112) (lf 14564368585) (lf 14564368585)) (node (lf 3260681) (lf 6051162634893771505672) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 136349911810076) (lf 8781559996377811468324) (lf 10403094675)) (node (lf 35738356162593) (lf 9150593966940080570422) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604257418382180388) (lf 1130514567077117972) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3522875) (lf 828759097586614280) (lf 3522875) (lf 3522875))) (node (node (lf 1279038238836817932) (lf 109957203165224) (lf 909834889216999492) (lf 1279038238836817932)) (node (lf 927851487757353094) (lf 1144019866924826688) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 69826438324327) (lf 134703328296992) (lf 69826438324327) (lf 69826438324327)) (node (lf 3285391) (lf 7453223273088327909388) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981061849222) (lf 1144008871808516140) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 647241) (lf 136347495776342) (lf 647241) (lf 647241)) (node (lf 16712130743) (lf 1130534359763107882) (lf 16712130743) (lf 16712130743)) (node (lf 123154362794024) (lf 7969876226739257507860) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 1122313) (lf 123154362794070) (lf 972881979022753824) (lf 1122313)) (node (lf 105015777091735) (lf 126459138850916) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160135106716) (lf 1130484879725854732) (lf 123160135106716) (lf 123160135106716)) (node (lf 3227925) (lf 7453151213295266594824) (lf 3227925) (lf 3227925))) (node (node (lf 14295474325) (lf 8412616103305648078876) (lf 1071957877524906022) (lf 14295474325)) (node (lf 5033746499) (lf 954873077803057210) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219110) (lf 134702523662358) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342663) (lf 7453376393276635529224) (lf 3342663) (lf 3342663))) (node (node (lf 12819095703) (lf 7114244136) (lf 7453376422963449479230) (lf 12819095703)) (node (lf 12101460469257547055112) (lf 1008916274136924232) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15973843120) (lf 138001058660388) (lf 15973843120) (lf 15973843120)) (node (lf 3506553) (lf 7305766414088694906892) (lf 3506553) (lf 3506553))) (node (node (lf 94569476931722) (lf 116560447045686) (lf 94569476931722) (lf 94569476931722)) (node (lf 48933972254741) (lf 9371972933313251541088) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007707) (lf 138001461477438) (lf 1007707) (lf 1007707)) (node (lf 1116987274648551468) (lf 8191102048734865047574) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 1206988891270258692) (lf 139647305891930) (lf 7969741127546529169444) (lf 1206988891270258692)) (node (lf 16711622839) (lf 1035927976698921014) (lf 16711622839) (lf 16711622839)) (node (lf 1144037465621381278) (lf 1103489670241091596) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244321) (lf 6272586614173472079880) (lf 3244321) (lf 3244321))) (node (node (lf 12416376981) (lf 9372062967922403770396) (lf 855785095679164458) (lf 12416376981)) (node (lf 46734143692867) (lf 125351037190202) (lf 46734143692867) (lf 46734143692867)) (node (lf 1892581) (lf 137999044313114) (lf 1892581) (lf 1892581)) (node (lf 3473749) (lf 7231790286609372577804) (lf 3473749) (lf 3473749))) (node (node (lf 11208532131) (lf 11543429164) (lf 11208532131) (lf 11208532131)) (node (lf 7181262915) (lf 1117002666804592712) (lf 7181262915) (lf 7181262915)) (node (lf 2007251) (lf 1130500274633703462) (lf 2007251) (lf 2007251)) (node (lf 3506559) (lf 828747003763834900) (lf 3506559) (lf 3506559))) (node (node (lf 97318390292621) (lf 15435874362) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 138001460928574) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975227999) (lf 909831586588475454) (lf 69826975227999) (lf 69826975227999)) (node (lf 15033491552) (lf 101165404782618) (lf 15033491552) (lf 15033491552)))))) (node (node (node (node (node (lf 286739) (lf 1106026) (lf 972862187813208090) (lf 286739)) (node (lf 130304007577741) (lf 12885606464) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 138003608412254) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529086) (lf 1130534361105285182) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 702640716170477700) (lf 1144037459715145824) (lf 7231889378995314442276) (lf 702640716170477700)) (node (lf 34638576050203) (lf 7822284278442500816950) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 909804098797781004) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162407) (lf 765686706262507528) (lf 3162407) (lf 3162407))) (node (node (lf 12416360585) (lf 1144008871808172072) (lf 7453340383171314171946) (lf 12416360585)) (node (lf 55531042054213) (lf 1035951066443415610) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711999689) (lf 1103475377529241626) (lf 16711999689) (lf 16711999689)) (node (lf 3277145) (lf 8781316788803793485836) (lf 3277145) (lf 3277145))) (node (node (lf 12013854883) (lf 11543593004) (lf 12013854883) (lf 12013854883)) (node (lf 13826089098) (lf 1117009263874195540) (lf 13826089098) (lf 13826089098)) (node (lf 2023603) (lf 1130507971215212582) (lf 2023603) (lf 2023603)) (node (lf 10470088732) (lf 7969687075554907602964) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1597587) (lf 125353654517818) (lf 7453340374375221149722) (lf 1597587)) (node (lf 12953460909) (lf 139651399532616) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882121) (lf 747672313188892680) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260675) (lf 1103512764146368586) (lf 3260675) (lf 3260675))) (node (node (lf 11879456909) (lf 774704903854850076) (lf 7305766427282834440228) (lf 11879456909)) (node (lf 1432213954964701238) (lf 9371900852629469298742) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 15369789635) (lf 1130496974890811412) (lf 15369789635) (lf 15369789635)) (node (lf 3244337) (lf 7231871349203642138632) (lf 3244337) (lf 3244337))) (node (node (lf 1270064576834273307) (lf 100061598367784) (lf 7969903263730184568880) (lf 1270064576834273307)) (node (lf 56630687899719) (lf 954868679890862144) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941613) (lf 1130534358689366042) (lf 1941613) (lf 1941613)) (node (lf 3506533) (lf 747674506507845644) (lf 3506533) (lf 3506533))) (node (node (lf 30239321546787) (lf 900814489246040108) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449731147) (lf 139646433181782) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 138001058709546) (lf 8121147495) (lf 8121147495)) (node (lf 1144000076588236828) (lf 6494001592850987663380) (lf 1144000076588236828) (lf 1144000076588236828)))) (node (node (node (lf 13221568645) (lf 1035937874518523976) (lf 882796790993436704) (lf 13221568645)) (node (lf 65425170161687) (lf 15033172058) (lf 65425170161687) (lf 65425170161687)) (node (lf 1117015867454554312) (lf 909801899774525448) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244301) (lf 7453115184498247565320) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 900805692213379100) (lf 7969759143044550311974) (lf 12013756563)) (node (lf 106115691421873) (lf 9371981917422762115126) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369543845) (lf 1103466581167652886) (lf 15369543845) (lf 15369543845)) (node (lf 3375425) (lf 882806691161735176) (lf 3375425) (lf 3375425))) (node (node (lf 103914386137229) (lf 116554004594728) (lf 972886383511928902) (lf 103914386137229)) (node (lf 1646665) (lf 9371972915721065496640) (lf 1646665) (lf 1646665)) (node (lf 1648386740300103758) (lf 134704670638112) (lf 1648386740300103758) (lf 1648386740300103758)) (node (lf 3391859) (lf 7453232280287582666764) (lf 3391859) (lf 3391859))) (node (node (lf 1333091880732508196) (lf 9150593961442522431532) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1728595) (lf 125351439925338) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1130512369932877872) (lf 2039929) (lf 2039929)) (node (lf 136348770959400) (lf 7453178242589612261398) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 145140367032329) (lf 9329000534) (lf 999906875724562464) (lf 145140367032329)) (node (lf 105015642841239) (lf 136354877866086) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701911) (lf 134699569905676) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 675614713043927048) (lf 3277079) (lf 3277079))) (node (node (lf 152835740327954) (lf 1116978477548617756) (lf 7453376409769309945894) (lf 152835740327954)) (node (lf 13624713411) (lf 1035937872303685690) (lf 13624713411) (lf 13624713411)) (node (lf 15504007335) (lf 1130511268676403222) (lf 15504007335) (lf 15504007335)) (node (lf 3342667) (lf 8781559980984648679432) (lf 3342667) (lf 3342667))) (node (node (lf 158333969637404) (lf 136347495645224) (lf 7969885260326791331908) (lf 158333969637404)) (node (lf 119310502125705) (lf 1026930672914874440) (lf 119310502125705) (lf 119310502125705)) (node (lf 974931) (lf 1103490771363348516) (lf 974931) (lf 974931)) (node (lf 3391869) (lf 7453376395475658784780) (lf 3391869) (lf 3391869))) (node (node (lf 59926672416811) (lf 126456051843126) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311307530437) (lf 1144039658134257764) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056429) (lf 134703731900490) (lf 2056429) (lf 2056429)) (node (lf 12214951990) (lf 909828289865531414) (lf 12214951990) (lf 12214951990))))) (node (node (node (node (lf 1106053) (lf 17046757502) (lf 7969732114849716273178) (lf 1106053)) (node (lf 8707709976289488486564) (lf 126456722931776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232641372183) (lf 666607519493423112) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310257855) (lf 1103500669115629636) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2211918) (lf 1144039659006836836) (lf 8781415881189735350308) (lf 2211918)) (node (lf 12953559213) (lf 8486367065097252634678) (lf 12953559213) (lf 12953559213)) (node (lf 123710025212121) (lf 1130525561656688652) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309863) (lf 891787497707929608) (lf 3309863) (lf 3309863))) (node (node (lf 101165137297544) (lf 13422362664) (lf 8191264189316566958122) (lf 101165137297544)) (node (lf 125908377182341) (lf 1144039658134208570) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040009) (lf 138001058578458) (lf 2040009) (lf 2040009)) (node (lf 3440987) (lf 7453160222693544607756) (lf 3440987) (lf 3440987))) (node (node (lf 1351717) (lf 9150404810258172526636) (lf 1351717) (lf 1351717)) (node (lf 893003) (lf 1117009263874228308) (lf 893003) (lf 893003)) (node (lf 1859795) (lf 1130512369261789222) (lf 1859795) (lf 1859795)) (node (lf 900805696709787676) (lf 101165002129428) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 872488965) (lf 136348770959418) (lf 7969903251635556663322) (lf 872488965)) (node (lf 3959873587) (lf 125358553464916) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 1103478674856214536) (lf 66526963769417) (lf 66526963769417)) (node (lf 3449251) (lf 1130534362850115672) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 100066027552796) (lf 7453367401470543560740) (lf 1543675923)) (node (lf 140200551833759) (lf 1116992771199778870) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 138001058529300) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 8191102041038283653128) (lf 3408183) (lf 3408183))) (node (node (lf 85772310036618) (lf 5771837480) (lf 882809992917844030) (lf 85772310036618)) (node (lf 56630687948871) (lf 105559156768832) (lf 56630687948871) (lf 56630687948871)) (node (lf 893029) (lf 134701583253536) (lf 893029) (lf 893029)) (node (lf 3424615) (lf 882782497342226444) (lf 3424615) (lf 3424615))) (node (node (lf 1324114369164148775) (lf 9371846803936382615596) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 13893198023) (lf 1144037459110920278) (lf 13893198023) (lf 13893198023)) (node (lf 8523800663) (lf 1130512369530224682) (lf 8523800663) (lf 8523800663)) (node (lf 100064886702120) (lf 7453250299084138692628) (lf 100064886702120) (lf 100064886702120)))) (node (node (node (lf 11074183301) (lf 116557561413716) (lf 972870983906312224) (lf 11074183301)) (node (lf 11437512784544503578646) (lf 16643981402) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 50033349713947) (lf 1103503963624030216) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 6051198663690790535176) (lf 3211535) (lf 3211535))) (node (node (lf 46731190509587) (lf 7379562406379015110684) (lf 7969786164642314584102) (lf 46731190509587)) (node (lf 106115624304824) (lf 105558888153146) (lf 106115624304824) (lf 106115624304824)) (node (lf 61029808365607) (lf 1103472078725873686) (lf 61029808365607) (lf 61029808365607)) (node (lf 3547567) (lf 1071957875511640072) (lf 3547567) (lf 3547567))) (node (node (lf 990895282651873428) (lf 1035944469373550632) (lf 999910180299456586) (lf 990895282651873428)) (node (lf 5973286983) (lf 954873077937373256) (lf 5973286983) (lf 5973286983)) (node (lf 17114718415) (lf 138004682096672) (lf 17114718415) (lf 17114718415)) (node (lf 3539315) (lf 7305703363693911605260) (lf 3539315) (lf 3539315))) (node (node (lf 32438613270563) (lf 9371981911925203976236) (lf 32438613270563) (lf 32438613270563)) (node (lf 6107619411) (lf 1117019159478976602) (lf 6107619411) (lf 6107619411)) (node (lf 206716307144792) (lf 1130514568956166192) (lf 206716307144792) (lf 206716307144792)) (node (lf 819749699509993516) (lf 999881586956828694) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 1155211) (lf 123154631229530) (lf 972888576092618784) (lf 1155211)) (node (lf 9076653869361651925158) (lf 139654620758136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913288357932669026382) (lf 1103473177566429196) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3195163) (lf 6493929528659879837704) (lf 3195163) (lf 3195163))) (node (node (lf 1252047979033059346) (lf 1116978477548650524) (lf 7969903258232626429990) (lf 1252047979033059346)) (node (lf 14161600707) (lf 1117009263874179130) (lf 14161600707) (lf 14161600707)) (node (lf 16577781959) (lf 1103500666028621846) (lf 16577781959) (lf 16577781959)) (node (lf 3211601) (lf 666609712812425228) (lf 3211601) (lf 3211601))) (node (node (lf 1335331) (lf 1144039658134208552) (lf 8191264204709729747014) (lf 1335331)) (node (lf 13490495625) (lf 8486511190180933402696) (lf 13490495625) (lf 13490495625)) (node (lf 811091) (lf 1103500666968145956) (lf 811091) (lf 811091)) (node (lf 3506557) (lf 8781559983183671934988) (lf 3506557) (lf 3506557))) (node (node (lf 59926672416805) (lf 12885426234) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510599237829) (lf 137997837049864) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007261) (lf 134705074077790) (lf 2007261) (lf 2007261)) (node (lf 13422878792) (lf 8191246163922941165590) (lf 13422878792) (lf 13422878792))))) (node (node (node (node (lf 1597573) (lf 100064886964278) (lf 6494019610548032061466) (lf 1597573)) (node (lf 8707709976289488437388) (lf 116561655005256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215151126) (lf 1130485978969063432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1148555360443547838) (lf 1130514570432561222) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1695889) (lf 136348770959466) (lf 7453277329477995986980) (lf 1695889)) (node (lf 1564735) (lf 900819986804178998) (lf 1564735) (lf 1564735)) (node (lf 15101313240) (lf 1103466581033435156) (lf 15101313240) (lf 15101313240)) (node (lf 3195179) (lf 6493992579054663139336) (lf 3195179) (lf 3195179))) (node (node (lf 118759605043336) (lf 15033172008) (lf 909828291610361904) (lf 118759605043336)) (node (lf 8412670170696942895236) (lf 139646433312826) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930564976683) (lf 1130511268944838682) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342687) (lf 6493947545257412608012) (lf 3342687) (lf 3342687))) (node (node (lf 125905692565667) (lf 1035922479140782124) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495254454881517580) (lf 9150611997831264501844) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 991349) (lf 1130514568285077542) (lf 991349) (lf 991349)) (node (lf 85771235803164) (lf 909808493555613716) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 1409392645) (lf 1116998269764829248) (lf 747687700647411744) (lf 1409392645)) (node (lf 12282388627) (lf 139652204838996) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493385) (lf 1103486371437723656) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178761) (lf 5534653800828964536328) (lf 3178761) (lf 3178761))) (node (node (lf 3422773267) (lf 10469720092) (lf 8191246171619522560036) (lf 3422773267)) (node (lf 1144019871287656606) (lf 1116992771199811638) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 13134568224772871192612) (lf 1103490770289606676) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3391803) (lf 7010528434717234380808) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236557) (lf 105559156588584) (lf 999903583229689918) (lf 18143888236557)) (node (lf 12027736550504854511682) (lf 1008911876090445888) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941677) (lf 16845832224) (lf 1941677) (lf 1941677)) (node (lf 3391851) (lf 6272631652368769122316) (lf 3391851) (lf 3391851))) (node (node (lf 126455045701766) (lf 9150539918246993887276) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040714439) (lf 1144039658134208598) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 1103500667370799146) (lf 7986667575) (lf 7986667575)) (node (lf 116557292929064) (lf 7453340371076686266388) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 1237127) (lf 1035944471588290644) (lf 111063023042592) (lf 1237127)) (node (lf 101717107957927) (lf 15033253984) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305045) (lf 666609718516678668) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 7010429355525432049672) (lf 3326223) (lf 3326223))) (node (node (lf 14295408787) (lf 7822320292945868685340) (lf 909828290939273254) (lf 14295408787)) (node (lf 1597507) (lf 1035933474257109050) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 1103475377260806166) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 7305793433487435923464) (lf 3227975) (lf 3227975))) (node (node (lf 10671579287) (lf 6040502312) (lf 7305793463174249873470) (lf 10671579287)) (node (lf 4899512329) (lf 9150539933640156676168) (lf 4899512329) (lf 4899512329)) (node (lf 16040960177) (lf 1103478676735262756) (lf 16040960177) (lf 16040960177)) (node (lf 3424633) (lf 891813890684928012) (lf 3424633) (lf 3424633))) (node (node (lf 1342130966965354539) (lf 12214288438) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14295916691) (lf 1144050653250650202) (lf 14295916691) (lf 14295916691)) (node (lf 2056315) (lf 1130525564072607792) (lf 2056315) (lf 2056315)) (node (lf 1008900883859898412) (lf 7305658333195195957270) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 1155085) (lf 136348502523994) (lf 828753601907441700) (lf 1155085)) (node (lf 9076653868811560468630) (lf 100061329965110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139653010940110) (lf 134702523580428) (lf 139653010940110) (lf 139653010940110)) (node (lf 3522845) (lf 7969669054559328321544) (lf 3522845) (lf 3522845))) (node (node (lf 100615985488019) (lf 1035913683316555804) (lf 828759099868315690) (lf 100615985488019)) (node (lf 8338874188302428700867) (lf 136347495612474) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 1103512760656707606) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375445) (lf 6493920523659648335884) (lf 3375445) (lf 3375445))) (node (node (lf 2886000675) (lf 105564659515436) (lf 2886000675) (lf 2886000675)) (node (lf 6107553867) (lf 9150611991234194735176) (lf 6107553867) (lf 6107553867)) (node (lf 2023669) (lf 1130534359360454692) (lf 2023669) (lf 2023669)) (node (lf 3408255) (lf 6051225691885624573972) (lf 3408255) (lf 3408255))) (node (node (lf 11068532857727317475340) (lf 737338) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002018649834406084) (lf 137999716098084) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1810621) (lf 1130511271360757822) (lf 1810621) (lf 1810621)) (node (lf 1138774) (lf 738675003700281370) (lf 1138774) (lf 1138774))))) (node (node (node (node (lf 1204363) (lf 100064887128118) (lf 828759098794573850) (lf 1204363)) (node (lf 167129056116776) (lf 125357748158536) (lf 167129056116776) (lf 167129056116776)) (node (lf 48934106603593) (lf 137997836353544) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 1130534361642156102) (lf 3195139) (lf 3195139))) (node (node (lf 1695879) (lf 85765799608348) (lf 891813892295540772) (lf 1695879)) (node (lf 69823216705591) (lf 8486403093894271664182) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181475939) (lf 1130493676355878932) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 7453223270889304653832) (lf 3326251) (lf 3326251))) (node (node (lf 50031738724379) (lf 16643981352) (lf 7453367408067613327408) (lf 50031738724379)) (node (lf 43435608825923) (lf 8265042170506912530496) (lf 43435608825923) (lf 43435608825923)) (node (lf 58830516477995) (lf 1130514567479771162) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375461) (lf 7305604284502109274124) (lf 3375461) (lf 3375461))) (node (node (lf 1026915284114751620) (lf 8486367059599694495788) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 778319) (lf 125351037190230) (lf 778319) (lf 778319)) (node (lf 2007269) (lf 1130525563401519142) (lf 2007269) (lf 2007269)) (node (lf 1035913685531148316) (lf 7231862348601457147924) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 4630814725) (lf 1008916276754251848) (lf 891802890870751264) (lf 4630814725)) (node (lf 34638307680279) (lf 15435874390) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711885013) (lf 1103490769484300296) (lf 16711885013) (lf 16711885013)) (node (lf 3293449) (lf 6272523563778688778248) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 139648446742556) (lf 8191327236412815376420) (lf 12013707411)) (node (lf 175926223028272) (lf 9371954895824997842998) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789637) (lf 1103500665894404116) (lf 15369789637) (lf 15369789637)) (node (lf 3211583) (lf 7231916385199915925512) (lf 3211583) (lf 3211583))) (node (node (lf 86322065875085) (lf 1026930672914726952) (lf 972885284000301124) (lf 86322065875085)) (node (lf 8486430125394151096454) (lf 8412724209487914467392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076833871) (lf 134703462531104) (lf 61030076833871) (lf 61030076833871)) (node (lf 3309935) (lf 7969732107153134878732) (lf 3309935) (lf 3309935))) (node (node (lf 26940786663461) (lf 1008900880974168108) (lf 26940786663461) (lf 26940786663461)) (node (lf 794703) (lf 1144050653250650198) (lf 794703) (lf 794703)) (node (lf 17114783975) (lf 134702523875376) (lf 17114783975) (lf 17114783975)) (node (lf 125353654517800) (lf 7969885233938512265236) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 145138219294724) (lf 123154631229526) (lf 999903577189629984) (lf 145138219294724)) (node (lf 135802505339063) (lf 15301689444) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826911) (lf 1103464381473275916) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 7969660047360073564168) (lf 3277077) (lf 3277077))) (node (node (lf 14295408773) (lf 9150485866255372320796) (lf 7453340380972290916390) (lf 14295408773)) (node (lf 5570650179) (lf 109956934729786) (lf 5570650179) (lf 5570650179)) (node (lf 13208400238163494748198) (lf 138001058545686) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457353) (lf 7969885227341442498568) (lf 3457353) (lf 3457353))) (node (node (lf 14966579351) (lf 136347495612456) (lf 7969885257028256448574) (lf 14966579351)) (node (lf 119310502125765) (lf 1026930672914841672) (lf 119310502125765) (lf 119310502125765)) (node (lf 974965) (lf 1103486373316771876) (lf 974965) (lf 974965)) (node (lf 3539321) (lf 7453340366678639755276) (lf 3539321) (lf 3539321))) (node (node (lf 11476942986) (lf 12214517814) (lf 11476942986) (lf 11476942986)) (node (lf 12544308436063486623812) (lf 9150621011627589025888) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007675) (lf 134703329247300) (lf 1007675) (lf 1007675)) (node (lf 1116987274916986924) (lf 828755799991205910) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 95117487743109) (lf 1026943869403299936) (lf 8191102056431446442020) (lf 95117487743109)) (node (lf 16711688377) (lf 100062672142390) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621381278) (lf 1103490769752735756) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277089) (lf 7305604282303086018568) (lf 3277089) (lf 3277089))) (node (node (lf 14563860629) (lf 954857684640038952) (lf 882806693443436586) (lf 14563860629)) (node (lf 5704818755) (lf 126450683035706) (lf 5704818755) (lf 5704818755)) (node (lf 16711999717) (lf 1103472078994309146) (lf 16711999717) (lf 16711999717)) (node (lf 3490133) (lf 7305577262904345001996) (lf 3490133) (lf 3490133))) (node (node (lf 11476967587) (lf 11543461932) (lf 11476967587) (lf 11476967587)) (node (lf 7181393995) (lf 9372062992111659581512) (lf 7181393995) (lf 7181393995)) (node (lf 2007219) (lf 101166210785318) (lf 2007219) (lf 2007219)) (node (lf 3539327) (lf 7010456383720266088468) (lf 3539327) (lf 3539327))) (node (node (lf 95119232770189) (lf 868410) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834291348) (lf 138001863581764) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826975227967) (lf 1130514569895690302) (lf 69826975227967) (lf 69826975227967)) (node (lf 15033524320) (lf 855768595756744730) (lf 15033524320) (lf 15033524320)))))))
set_option maxRecDepth 524288 in
private def p38902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x179c10c820f249e48bc03781df0036482c1cc89cf01460584719524f8bc2023c908865105761894159868b047606aa8fad22f0a0207842f081ff040636f46ec924f02c205740ac8e3319f2349c6a789cf011e1944312868b23ea368c9299211242a495e15d823b0565494e0e18c551bea494c310525580de021a482c9050d0d494e0838d4f026a33128fac05902fa47d40da52518ec21a1a927d22f0a02080c2f585e105720ad4926c27905a948be6488d4f249a05840ae81591c6633e46938137245d493628092490bc2487415a524b8ec619ba924c5eb0bce491e1098217248701cc921520b8a0217ac2f385e10122025415a82252416084c922c217248705fc0ef520b8a0202542f082b5044a376415d87e103c217ac05282d518aa096c6d181c3241549061d88480a47f1d84369523d8ec6193a280c5011be948ee30e92398cf205a2310c0b30c411e362f585e900de01c40a887a103a21e3291bc5e1056a028c91ac2bb073248ce0b3808f241a19e2918c0710259481e903813700de32424dec58d0b02015c02c8273137914062f085011bb20b2415a922b812a08b2913c61d0c6e017a280d2171b7a14040f18d7703ca3244025806f1a9e48ac62a92270266021404a87e1025a08ec12e825b1a4e33e46d180b3244b05dc9125227a44e05840ae81591c6633e4693922f939e48b6059808f0c43193432786510c3a188431286790cde19940b4812508c203a2913c5e105720ad412d82bb244e368a915c04b00de17ac2f480a5033602140128107029e48a60ac91f8a44f070c0b3867f0c521aa411152258386039c911c1ab0cce1cf4346522181ce017c904c661120b1d8431b49018ec6196a280d2091bea0b246ec8905120214042f0819d1aee06fc6d1825b0571482648285e10569241648287d3012a05840ae81591c6633e49048e29237e387c20789b8a43f1dd43a2521d859237d290bc07303b5468603a91a0920f18ac3474905813202840b081591c66349c481c44d242d24062f08907120624140b089011c6524162f089050569486e3bb92198ed21cda482cdf5057624143d489030592376490883990702485e1c38e2883471a3c047862b0ca906760ce8015034548560bb81aa9153120471945018a0226f44545213818204c2908c21d241f023c351920d8ec21932905c21d0d461874326808f07360e744e652099a4e353c90385eb0bd211344538151029e01240445207826604d409b8cc5192248160248084939f0ea41d289cd9c3e46fc71449bd8bc2027415c48a98a02178415982b902c2056471988a918aa26f46fa82c91bb2070c0e28da30c5e35da4dec5e1120e240c480c46b120122a66fa8d4f1a4e38cc2f585e9021a041c7178493198a053c243813511511f862f087dd812a0ae2317c17d0369140631785010ba637d231ac05902fa06da317c50b0c6a17844ea89d10a02175c14b89ad0fba315427e89cd094216b43f0872f0c5e1de430347e186a2136a3eec7dd0fc217ac2f089ce8c6b140420d85e10bae0a5c90186350b5226f24e7c06d021a025405489af85aa0ad23f0c5e70b1215e40228047099118d614b85d70a02106c90185e10a1626bc4e987e10bce17243a986350e5613f44e784a109b60d4462a83490aba3854054804700d9480e2d2860723fb46042e445018a0214248fe89d0a403016c1728340a3ff005c014819aa3fb14042858e2f0bc226b44ea84fd139a16b425091fd0ef218bc397834f09b547f62f089d50bae0a5c30351fb8c0e47ce3b986350ecb1d942f24501a3e614028fcc0710261140614b8500a3ef0ed4240450199f238bc60485e10bae460c4e991f7135e14044e784a10b4e172c3a986350e56136c20389bca3ef178471784271379460e2d29182a3eb096c6fa51f384ba37d28f8c5e10aa6028415a46b38a961852319c6330d6547be0c381890b293f6e0d48fdaa3db16e48f5c43f23d3167413f85d48c6318c43ae51e78b4e17228f2c5a5239d1c6638c91e38c5e1d5c2e451e18eae18bc36582bea3bf16cc1938414a3bb16f42ce827d0ba9476e2de859d04f617528ecc1830055475e31a86c6a3ab05fc025819ea3a716c430446ad8eea1ab28e8c0dd029d473e2ec86088e931d242ba46fb8eb21bea8e6c5e10b721852385c7750e15472e20a86f70e031dd438051c98456028a2aac5550bf1471e14885f8a38b16c414e824ca387166c20f83c907bd47060098027062546fe03a83af05da0e2a8dec21f23771a1c3b086a2a373025404b8478a36f0ed40af8478a36b178414785f8a367016c19e51b1800a00041ce834f080e0cc407491af8db246b639e8666a3570cfc272c4e509de16528d4c15f08ee170407c51a78136027c01544bd8b3212f48d2c5e50e461d643b541838302060c2ca51a380b60ebc19e51a187620e2a8cfc3b9014546762ce85b90ba9466e2f08b16a3330154054806ca32f01541b7806ca32b1b4c8c9c7610dd946462f4849888f731242268c5088ef11ec0508476a31f179415f87670ed21b228c6c5dd06fe14ac228918b8bca1c2c8c4c7750ec9461e2cb85cb096a46163aa87218ed21c8222ac5dd06fe11528c1c5cb0c0e46063a9917f8eea1dca8bec5970b5617328bdc3d507ae00aa8bcc5df045e0a6414541bd830a06f28bbc5dd08c20f3c22851758352071a2e4c5970b91) (ReplayFast.packedGroup 6 0x17842028d2523af126423b48bba6ba342c2f585e9019a053c687933504f222ec98192bd1a02029c037823b26c2475c1308cc9241608b497c8d0903c2199c0b9935ea3af4cd46878279123a34148eb81c10202306a9b0d35d1a1617ac2f480cd029e343c99a827911764c0c95e8d01014e08ec12d825d1a0a3324116817125f207840fe86671a124d7e39e869b03a94d762f585e9019a053c45d8cfd0bd617a4066814f266a343c13c930300de4d7450882bd1a2609740888041014a021a9aec0cd260633f499a8d0f04762474082810d1992306c97c81c5038619846808d050ec2012c12d817d0d46344c0cd82bd26b7078411052bd80de4af29acc5eb0bd2053c44b88f926064af6053820325794d5e99686ca8c5b18b437a5355890611da9a9ccf50c0633e29a8c20301114d3e2e5934d8bca1d543b48766a6971d0c34881c6a6931d0c348520d811e48340305347802601049a2c155025d4cd64f489ff266a178414f8a6ca68717ac08382cea68317ac07e82ce8c6318c437f5335a66a27fa99cc5eb0bd2025499c822ca67f178416482b2a66b4cd44f4533d8b4a172a99dc071026204b42f585e9004a004c05e933903352eae243840508be124c5d553398406055299bc4f303751c363b4870ca66b4ccc2eb933723a64cd43bb5337949a11ac52053358ed21adc98053338bc229b2998d2750d314cbe13c8270a65b1d643ab532b8caa023a994cd132426338a993c279059d4c969098d0e8efb1c1438e877c8df31da437c531f871637fa8cdc1df1b512b2615d8ac9263e466a991c5e11332274c14d89a08d1305dc3449214a6432b2456c51d79a0a344c2c68581199209dc1218ac914fd2d361648d0e959317845648299053e2d32564c5e115920a6c54846b5857e475c35a531f853a29fa304c5af08ce182298ecdff074e381a98dc07103b54c660ac82b8a62f4be4664521382ae484a989c07126254c56038802f006231ec6589313817a04fc0975301845e0a7c14652fb8eea1dcc8f2465b8cb61d8c31c52959a12147468f49afa5f64c0410c85eb0bc24a544d7447b88f6306a94ad301043217ac2f080a102b205740b0855305aa4a5427c82b30476378c6f883a919be343c20780b325a94a066dd8daf250248ba988c2dd00194b5e1d483a525ad4c3e2f0815d04ba0ae2986c1c51aa54c2e05292aea61302f4914530789da154a982c09501324812981d303260a317409a8c64a60b04ec09b8c98a607326c67e813918d14c0697d92ff26014bf62f092fca60314ec14b89890b2e175c2f0918313154bfe2f0827f04fa0aca93dc5e124f6154a97ec2b904f20ad297dc2191ac918a631492f6a5f3039c05980af19314bde329868d011e150c0d852f583aa4bce047923d0d2d4b7e3b086948c4b36d48df8dae8c3b023c32886250d16193430e86a325bd493e03981db03be07840b7924ea5bf178496f9214a5e305dc26b81b0a5df49c490a52ed8ea21a2a975c0e719b14ba60df81c318454b9e33e92e58ea218ea971c13502cd4b260e192c8a5c314746cb52df84760acc96ec2bb04454b6e3129282a5b30e9c1d592d79b2e46fc6c752d5811e49cc07752d38bc2103c2408d9ea5a31dd435a52cf81420ae2966c075070d4b2e0378088a4f31a5c93c821ea59300c402f52c79b2e135c70b52c58ec61912907d20f043d4b0e6828d1f09ae46fc68c51898aea17948c48744a583193404751f3a3e6182295fc59723e6479290fc4b50aea487c38f52bd8096021295dd2ad255d4ae60bb92970d13075434492b78ec61a5a938d2710d154ad61da9290a56719343b08642a563013404452af80de010404252ad8bd617a4955c0fb029d1b4e017862b00c606b431b800b0c3a1b4c19952a9874e0eac70b526b8dba18b6047862d0cad18ae343868f0c3a18ac31b86db24d54a9e31292a58ca2023a951c08f0c9a194430e86250c6e1b5c935d26b00c54a8604783330ca24a7e3a886d6a53b07fc0ed529b8d0e4a5a94cc16f03bd4a5e0bb81aca52b17ac2f0858d0b0209cc16a82b2a5270b742078336a5231784240528f804a077a946c1ab242a05bc0ef8da4a5170e9c1d592899b9e46fc6e352878a3a0b742268384a42701c49095285a37e3872941c66501cd4a0605680b32452342293fc0b324dd49f602f800101cd49ee1cc926ca4f31d8c3525277a4e6023a937d26f011d49d63a88664a4e71994938c7510ca149be3148652a4db023c32a82210d5718ac355526b800a0cca934c51d19d9499e025819aa4cb14f44c252638ec21982930c04124bf1414036525d8082022292dc03324b3017c929c08f241b483431b522f881e03ba90ec05904b606d28fac73d0ce537d62f585e1012a26ba6b2c5e70ab915e66b28c23069a35a2280c5eb0bce1404917806f23ea15e46fa820f241706140ef4df58af238bc6fa51918576059a717c5e10592096c1594579a3ea35dc917920b0bd2162c2bc8da3243a070462a8df500aa0104036836f06d20dc408081071a9e385470f8e2f07ee33e46629191080e122c1ee8b82a43b47d46bb8da302e248bc037920b0bc2494c6ec921d05720ad411d82c903561a2c3a889bd0ca2028c1cc808ea43b140491781fd1b7a17840b08e33139e023c32886250d16485411d921d056518a6314866701cd494e8fa8d771b4605c428081e10bd6)) (q (ReplayFast.packedGroup 6 0x33b299cc0a1124f178498341a5823204b40ad81592426028404c858d0b0217840d282772746249c6718cf5274e4ecc99c808f18c219343278651005e1d843b187510c86187c3459299038233449b18cd902ee4ea40d8812f099604cc2a9807d19f207443018a82a533026490a81ab253233629d9d213124e4ecc66d4927924e4e8c90981590b1a16040d28277023204b40ad80a1276a070c0e08dc31bae34cc6ac939b0e7a199c33f93af27824e929dad3a3152549f604c92150356488694c8d3095272afc38a868f0356001c0019220924f4e8c0ad80991526249c55f87150d1e48540d592991b752afe31f866924f924a61d689ce924f2a4c9d1921302b216342c081a504ee17844938abf125149c693881ae957f4e8c90981590b1a16040d2827702b617a42358465092a2aaa493ca932746484c0ac858d0b02069413b892695270464096815903824ed454981c12746484c0ac858d0b02069413b8119025a056c0508abf27361cf49e093bf02b64edc9d785591c654f062f08ab9053629e29dfc1c1023204b4050815b2746484c0ac858d0b02069413b8abf27361cf40bb80990a3a4efc1c38e24a77f4e8c90981590b1a16040d282770bc20eb4301808f157219443a8868b0362135c9d793b99a8a46fc6a053af8cfe199c04c80e701da02b4230812f271f04cc0b44abf8bd217849dd93bf0bd217846b98559157e35da549d3c303824e8c90981590b1a16040d2827702b6178454993af27724eec9e0938f1ae54f0e0e093a3242605642c68581034a09dc15d93af27724eec9e08d55044e4c6a9e0c15b0bd217849dfd3631b7615646de8abf892a180c2448abea77b1cf436153bb9a624d8c69553b9a7460464096815b01424e6c39e86670cfe1b0c15293a51a9a180c9dbc5591a9d4e9604c93a4a75f4e8c08c812d02b6056405080991a7635849b18da927361cf4333867f274b039c0b380ad27494e8e08c812d02b24ebc12193a3038607046e193b59ac24e869b18da9014202642ac8e070a3a4e829d7c15924264ebc9cf93b38386484c666815919c60af40ad8cf5274e4ec6047864d0ec21a8c11153afa4264ce4630802f02b633d49d38ccd011e193c3b1861f0c9a1d8433c86370c86046409680950132017c0d393a9025e04cc0b3807d275b0aec9d5c1e104594ea690980a10132009c056838b001a0df46765339a426056c67a93a7011e19343b086790c6e4c4c64a803100be0704668933925794e9e1d283a919da46fc67553a382b2090c98a805f0c6e1d8432693a2a74b04cc09753a382b2056c70280a10132023c1d293a1870e37fa9cfcdc30486336a99cc13324263344666919126714e7604a85eb0bce0854695919104594e6e0bb85e10ca61a3404781b1099614fc2a989cf1c654e662f09318a72f02cc143824302464cc493a8670a72b0b641ce923d801a023c91e861ea7271c5434e4d599ab2490c6d2539184ba4cfa9c6d38d1a4d4d8e0bf9362a71f180c2ac8d76a71b0a1c6de538b8716373a9c4c17f04251b7636286dca70f01bc0fe81daa70b4b642ac8da2a5674acc0475383809607fc0bf819aa7031d8c9bfc64f011d464e04783c52326193232dc65b01a14df605880af1a0a484c66a52f9a5f2039c03880ad025d4dee6d282871b854de6039920aa6ef029c1165371826604dc95e8c78a6c701cc0fc81dca6bb04cc0b3534ba5ce059a90ec17d24394d161438122993f00bc0188c9f18ba4af4655533380fa01849728646a66302cc0734773850e074a365c3cf08c2114a2e6c5e10b991a4602c862e8b9b056415a412d917617343ab9335268a0684909858d0b0204b404e815904ee13f40db412d91764cd402e935d242616342c0812d25fa09da096d3710b9a247499a88bb0d964ccc2f58071025a17a48fc80bd02aa07fc056805d26ba09e49b1933d14221d6c3a1869103c2484c11d81a504b6071c3b98ccd1a6234ec14d80e72662075a3b9d33d0ea61dd43b985970bae0af4994918323ca039c1d69276a67b165c99e45cd8d962fdc45d921326e24ccc0389335123a01742f5858d0b02179c9b1935d0b4a4de413b81a52416085410793130432044420d85cd26961d6a9b8c6cb11764cd448e805d26e24d7413c937726f3056497e53779ac24c8c9ba8d59043628429bac0710bd617a41168095014e04b49b9d1f9017a05529b8c8bb266a1d5c0cd9345a42616342c0802502fa48a413b475780e217ac2f48013009e012c9a246cba6664d8c2cb891d038a22ec99a805d267a1d5c3ac86cb26ba09e44ff8a1126df0a6c15f536d8bd6179c0ef8214a6c722ec99a805d26ba09f4535535da42616342c0810f261209c235bc7690d6d4cbe0b380e7169b49d433e4b338e7a1a6a45dc8bb19322ccc9978c1a9667247499a88bb19322d3467e8d0b0386343c6828279021603f412d8cc91a264d7415e8b32a65f041c6874b4d917632645a6810901f6348c67e8cc9175634948ebc5e90bc2475a5d5c5e917552d3660d9363169a4cba9b4c6d706654cbe9b193350b1a16049b4932ea6d7089c0cd5369a6c622ec9a08c98a6c74d8c45d8c990216343a9b1cd2306b64d8a9b3c2e506794d8e9b18d22a6cb1a7438a864aa6c74d8c030863b0ea21bc42ac8d2707420f142458cfca6c700bc0198c6526c334049afc0a7040608b29aecd230bd2) (q (ReplayFast.packedGroup 6 0x4f746bc828725b24af46a9810b006605cc6cd81d30d321a5c3a887630c76199433d806101d2108c0b652d983c236142f58d7d05a20a049ef8da325b249b29efc0a10bc2140c2a953dd83c24e1c0ff8d7d1aa60714019821d00be4b9435353d9a6c231c40d28d050c8a02640b393510cfe0a1c39e8d790d52077c0ed938702fe07846be8d53038a08729b0c1a51a0a191404c813702ce4d4433f82870e7a35e432481db03c200bc03e535181664f4c09148cd834a028404e85eb0bd2090c689919b01662334099814f02a24d840b3804905a219f433f87510e7a188c31d86650ca603a4047935100c200341a3832305ae0cf46fc5351812a026401993511ac1233612193d88c8b178415d864504760acc466824326c24f669eb81a501c6058c2f093dd08ee120c9ec53dd812a02649edc02d005e021c63d53d9834a344c030863b0ea219f49ec8168a33702640b7817723354f6604a809927ab04d409b8cb1278a31ea9b0c5e104760acc121813327aa05a433e87510c764d849ebc347014202741a883571bf24d9c6fb53d5834a178411d82b301c64d540b153618bd617a40d281510266178411d82b30486344c071816308be0184033803303864d849cf53d38bc219bc3b1867b27974d540b448cd85761784322823b056606942f585e91a0a361c0598299053a36144668133029e048c06e810b0ce219bc5788d9b0ea21d8c332867b01d210740b448cd834a341404a80990bc2233409a8137194631c49e2c049010d191615d81a50c8a4a0c68293310cce1cf43299385a70a023a9d2c02f27494e1696b8d9f02c2361c15e93851af94a0e0d280a101324e8c9418d0b025a4df468093630ab2349c1c39294a6fb07045495283a7464a0c99886610cce1d8439e86370ca61a349be8c751b1600bc0e0805ea747070c549537da662199c39e86610ec2190c941937d27462a4a9d7c4cb0aa54e8e04a81c1045a07849d1809902de000c0ef8c73274b04dc03e53a38ca6023c34680a10bc206c42658553273a14fc97b8bd5162e047c47d539d9b7a4d8c6bb537da662199c39e869b0d1a194c05080950bc205dc04781b1099608b42a981e103aa074c9cd853f050e05847035283812a4a0c99886670e7a194c346869b1526070c0e08d8b270e08b49af81e11aaa05dc2ac81d5011e06c429f8d769b1702842f08d5902ee023c0d8928b0996154c6ec4645857619142f585e9034a05449419331152607040e186650ea219c405981331b160494091844d26c235646eb81cd02c24dea9b0d38726be35cc6aa8161272e3582941ca93034a070c0e093609b1704cc0d285e11b161cf4333867f266203b40b48d1f090646fc23b8d19081e34926c5c63d1b164a0a9b0d3611a15362e2f585e9034a05440508099070e00cc6b68a930386362a941c5eb0bd206940a8805f038607043ab8d6d1b174d7c6e74757814202641c34645834a04cc07180a10132341405993310cce199439e87510ca619c40928645070e365a322c58d0b0211346cf816104ee361c5648381011d069604c858d0b02484c0ac815b034a4e8c322875704ee361c6cf8d2d278e362c6bc931b03be0784012812f02664a0c15e93c11afa4ebc9c3873d18e2192403e5283a78e059c997867f26fa1cf46518649262601f46384757814202642f093cb278a19149d18757011e19449ce875100024a0a9ced3a326f234c40ac8da92796191404a80990c9a19443b087510c8619e433280e7274a02b415d82bd025e3694099822d273a078403e47578c8a4e8c3ab800124dd1d5e32293a301321d5c09793d1815a49ba9e7c653011d1d5e0ac875702664f2c32293a3023204b4047864d0ca2194c9ce87610ea21cf49e686790cca1b0c0f281d101da34cc6e1816908ce0a9a3abc13327961d5c047939d8c8a4e8c2f0864d0ca2194c3b087510e7a19e433280e701da02bc9ce93af02d2119c528539d98d24c4c64d475782664de403b93cd03c207a4047864d0ec219e49ce817d0eae066a9e6d2b300f94f2e32293a302b6056404a80991c0a35349e5808f0c9a19443b087510c8619e433293a501ce0aec15e80ad000202bc6eb812f198208b4099931303c201f464753cb82b64f2471291bf073a38729e4c0a10bc20e8c1d38e1d1c664efe27c85528c8b19140ad823b034a367c9bc8dbb023204b4050809d013206d40149339071638cc949c51d1c4919160d2815901324efc6c38d2d25ae4f1c6c58d792636077c0f0802502fe04bc6a9813326fe1d8c322807d18e24e1c6be82bd038a48426c5c1a525ae4e8c08c812d0142178404786510ea21b5c6c58d970a3a368c2a984cb252613ac6c753c7805e00c463893131945362e0d292d72746028404c91bf0716363c16b82e7081e0cc41a68d8aa77f028404c85e1277e4f161d283ad0752273c2a984f9070e385a9dfd26b277d4f0e15e82228af3028404c805d1ada46fc1c58d6905ae0b9c207857906614efe9df823b27460564050809d013217840da81bb004a00a4097838b026635146ff808f0c9a1d8433c84f302ce385c14e8299081e2be29dfd37904764e8c08c812d013a4efc28e81bb099613cc9498daea77f08ec9d1809d0376132c949933909e6387a9dac34d06654ece26581b6a75312241e253a3a426069466a937919b2046409680a101324ce467c851d070e) (ReplayFast.packedGroup 6 0x18840d28cc90a7e33d404c80a10d1e33640ef8029071633b42268cd502fe33440e085e9199a125424489628d1f188429f8cf5274e335491080a10bc21a3c67c855309961d5c94cc1a303591d5e0e1855919b51a3e3108cd50a7e33d49d39221034a33245f985d70bc21d5c676844d0a3a2f5458085fd0512023c32787630d2e1b8c0ea83850d1b14cc16f82e1231114fe31081a50b1a16042f0816102be09dc6718cc919aa14fc0e181c119b633449b18cd9050e156467c868d03522a0c29e8a7e8d1b18840af8cd50a7e070c66d8559034a33240b08ce3038233449b18cd9050e48842f08a8b0d1a1a3c5894a8b99f216242c081d916221a5c27d8763237e193c67683a7011d1a3e0af862119aa14fc0e18cdb0ab233e40e08cd126c6336405080990a3a1504676808f237e0e2c3288ceb05ae1d441a893688d1b16242c08cf909f614748df8cec8a7f18840af8cd502c2338c2c6858104ee14fc56488cd24420284346868f0e2a19540478381259a33b2346c5e103560a6414e89348a7f18840af8cd524420694664816119c616342c082770142178434681ad099614fc2a98cdb19f2135c67591bf19da0e9c047864d0c9e1d843b186430d2e2a2c66c82870a3a076229fd22119c617ac10c82d1264249f467c853f2761488604c816f02ee077c66c468d8c42057c0b08ce3034a332466a868d0d0e1d84351922104464e7a910c15f0c4206946648cd502c2338c34787150caa023c34587510d821a643258a8b19b205dc14382a303b215042ac8cf8951706940af8cc9199a02640ed938703c24e94630468d8142026494c868f0d161c543a886550d82023c150828719b2077c014838b073633b2310c58d0b02038c3108a8b0d1a488414b827704864bdc54951bb874e0eac9dc41afa37606ba97bc1a519fa07040e182430142178469993bb02ee0a1c54182a10d821b0c3a8873d0d164bdc0d893af1a9d488631092211a7549f605085e10aa6132c0d691bba376088a910c62127b635343468a8b034a33f49d0922124f94f861139216a443028404c85e11a6e0b2469993e11a9e154c26582230d4e1d4434581ad252e48829f1c1df1a614f8669983ad249e187469853a1834a33f40e18d371a664f8499f468d8c42069434693db274233f29edc1611a754e8634682bb151618842f08d4d27b6070c0e093a1056634cc9f0c23b276e0eb493f53a1812a466c6e18d61045a4d8c2ac93a103c236a470383ad25e94f6e310868d1a9a0aec545927d233602cc050809d0bc20e7c047864d0c9e19443b087630ea218dc30f866f0d1606b426585531c0e135c6fc91bf1bfe1134092813327b60b5c00293dd867e0d1c03153db812a02649ed800ca7b31da43a38574a4fb2a2c31085e1056608ec93e53c1872231a293ed27d27171a3c38a866926611a3615d8a8b0c42069467e8243012a4cc4333873d0d1a1a6c93e81c3038234cc9dd822d26fb05dc143928383c2074a6c5c483078932663a8866526612a2e3108d2c919b17849e08299053a2c12354c5e115162cf414f8ad08c8b11ac56746218c8a233431086a9193208ec99f8d8499331914466862102c2367c0d28d052662198463cc7610cf2362a354c8cd02c2191431080a10bc235942a98d9f0bd213ac28284951b1e1224207835116b918860b081a50142026463c862126fa326433e867f0ea21cf4311863b0cca1a2c32986a92506017c0e181a71a16375c059808f001a0e9416b938aa507028400080e92506070c6eb808f074a4b346e75283814202740338347044635646eb9297081e132c1a18dc6993318840b681670266326433087610c6e1a8c941805f005a00bc11180950132021c63a528382c2070c2448dd69933059c0b685e118f208ec15985eb0c420b540b081a51932070c6858dd7026a121c655810b1ba532660b3813302da4df42f08c7904760acc2f5862105aa05840d2809501323264059813701d24a0c6478d730096021a64ccd25090e4a0c69180e9015e042c64c537d8c42069404c81c1194618dc31d87610ea2198433e86a702da059c9be8d0b043a07840f181db1a114df60998161016604d409b80e92506375c6478cc1043a4d860f09304a5071784230846712d1188663c823b02c24cfc6f886211aba328c31d87510cfa362e244816c8c43069468780a101324dc4310808f074a0e1c6f54c7982c2069405093a318f204b49be8d0b1a024d8c684939b0e7a19fc6878167059204cc9414c79a74602cc998932f0cc2199c09981370ec21cf494186370ca61a346518d8b059231e2651c1c10066017a63ccc79257a3572466c645034a233465193a326c2344c6e180b326624cbc3308133026e1d849eb8c7b0c6e018495e80331ac14d864668ca32746191404c85eb152607049b081db27b202cc998932f0cca04cc09b875125061b0416882a1050e31cc95e8d54a7b3069404c81db025a342c68481770ab2349c1d0851d011e4b0c32892ed03614d8665188cd152607049d18645034a17ac2f493611a1634041018151044e4a0a9b0c5eb01664cbc099928325b3089c1684ca3919a038c0d281630c8a34146c380b326624d84997866518e204cc09a875119461b0498293dd1af2366e14382a0919b038c0d281630b1a160413b8645119a34146c380b31b0a4d8463893d9026604d4651930503c2)))) (q (q (ReplayFast.packedGroup 6 0x14fc1ce8cb5011e028404e809925530e2c9fa82e71bed046e08d92a902c24aa40ae862d0a7e38bc1ce808f0ca21d443328cdf01d2103c6f852a9826632d41ce86210c5a381c69d8135026e023c6588c7b0c9e4af498287631ac2078430f8697255132d61ce808f196a4f129a9c5e128262c1409480b326a5504e9c6828719b236ec301840f08e115e60e981d702e635dc6b9851d0af14f161ce86210a7e0694050809d0132500c1c593f505ce345a65ac53f26f20e74310808f0ca61cf438986510ea2199432687610cf232d4a098dbd1a624f149fc8dbb2743180c9d05413996a0e74047864f0ec61a5c33782872826048a9e2ccb50a7e4de41ce808f0ca21d44332864d0ec219e405080991a624fe46dd844d070e36d265ac1a50a7e4de41ce808f0c9e1d8c34b866f0c5a025404e809902664d849e29303282e0a1ca068129000e02c40e98cb503c2013404254179a6204d465353c5a6c20e74047864f0ec61a5c33793c5050e04a4a09c009000e074c0f0835128254f16099853f26f2025404c8d31026e4f146395361826614fc9bc839d011e193c3b186970c5a086408f94172836508c0018033193e3554636936103a5508e1ce9421811e19343b08637283f0d44030541d99b231846689305250705cc941541b826e34c4695817303d2074aa0cc0a1012a02641c38087191211346475417826614fc0d2809d02fa4af40db9303009e505627e81a0a82714fc1ce808f0ca61cf436186510ea21b5c3168095013a0ccca08c4cb281f06ec116823b05760a82a06c08f0ca61cf436186510ea21b5c32787630d2e0d3416c8333099606dc0dd816f0476074c9d682a0a8170aec1165409802a06daa03c5e1160a2be42269405881e33b2a01c53f26f20694a00c12d27ff4a5469353fd8a3a0e129fdc0950132021a9fcc1a50a7e4de4684815f19b24cc49a893f78532059a478c5e10c06113447853f58ca21d4436b82d700520d349d98332a7e708ec0da46578cae023a8c9c48923254d569aa83c4a7e338bc6f853ef9c5e337a9f6d2e50de14fae0bd817927d314cc8c453bf8bc24efa1c1c2870012002c094838303b14f9e9668e16a7c700cc0e2805ea773091c11f9188a67346fc712531f83ce462296bc40f25a94aa629f93791b52028404c803302e600340ea82d70a3a4c7a569d2a91c3e0e8c71449039c0a057c671468d857a0a1c4c8462d9aca188699c853f834a02642f585e90a7e18840ae862d1a0a34b46c38d9f25ae1a341688d7d057a49b40f081db1af21254143848915a51a362ac868c8c5b1a3429f8099120618b46a693e30ab2375c15e927d02de05dc9dc53e38c5a1a3429f81c30ab2375a9dcc1df1b754ed60bb92988c5b4ed405085e10d1a154c265862d27c64a641d283a927714f8e04c816f02ee4f8a913d2270c9918b69da89030d1a15649f393bb0c594f9e05085e10aa602641d283a927ba0af493e816f02ee077c31253dd89d6371a9dac1c3073e18b6346853b27ba18b49da53e58ab2342a9eed3b71a654ed605085e10d1a154c2ac84eb1b8e12249d2c35107894c861438afa920702842f0868d0aa6132c310815d0a7e466c70289cf2532070c48149cf874a0ea46ff91bf1bf1240e2ac8dc28d1b18840ae853f01321a346d18d4f1c0e38cc4e7808f0c9a1d8431b89031b7a077c0bf8ca31aed240e0d28d27139e023c32787630d2e19bc050809501320a1c0bb81d303c2481c48181268d1b18840ae853f034a1a346cf8e051a4a4c846dd8287274a0e9c1d59285a50a38929d2d3211b7605dc0508099011e193c32887630ea21a5c36b81d90a3a38948df838b1c3a0b5c17384d7276a3842990c0a1013a02640ef802902de05fc1c58d731c4a070401983a72532023c26584d70c9a38743b093a68d1b18840ae85eb0bc20eb49d282d10d1a4f7404786510ea21b5c99093e51a5a361c6cb8d7d0c064f9a9f2d3e927ca070c0e08d58a7d317ac0ae82d1013217840b781712336077c6ac86031a6236d49f3c2bd089a2cf29f2c3ad011e19443a8868b0bd6057416892990356135c11d93e90c064f949f38d45089a23329f4c4cb0142027404c8df91b52077c0148344a7cb180c9f382bd27ca23329f3c3ad0bc22cf49d893e5889a373a9eec62102ba0eb40d293dc8d1b18840ae93a5075a069434693dd9a0a344c67e8d0b03864eee15e93b0a74b0eb40d280a101324e940968d052776342494a808f0a3a46fc1c586512586346416b82e70ea2345c36b93b4a7770694050809d0132077c9c39363005205bc6328d01005e070404792990c9a132c26b87611a324e9e31b93dca74b0eb4047864d0ec218dc34693a51a5a328c9dd53a5875a023c32887510dae1a3499086530e7a1c4c32687610c8618840ae8099274e180c9d0844d1b6a076c9c381e1274a32229d3c0991b52076c9c381e1274a31ea9d0c48908dd4da62f08da91b6a180c2268bd0a643028404c8375071600a416b82e703be36ac6bc93210c491a361d6808f0ca61cf4361864f0ec61b8c34b862102ba028404c83870d194c8626b93b48d1b0eb42eb85e125ee361c8cd8bfd1bfe113428e8b0103aa2f541c282890bfa1a3297bc5d70bc2180c1438b05054e2c5c226844b0a3614546cb8c0312c7091411e91888d1f1a3c69d47578a3a2c02347cd45050e14742268b008c43) (ReplayFast.packedGroup 6 0x4d409b8cbd240a322259ec44d18124a0c59e8624981336d41cf80732416077c347816f02fe3302090c11f02424d446048cf5023617849888e0505720ad411d82bb265e35329dcc01d014530265648c08935f078c4d74c09981211349a88121023e046c2f091bb1bfe0ae415a823b05764cbc6a2535182424d449888e05261e37c29d0c391191d4c461438dbb00e6482c94181df1b3e38940b7817f1ae6070401985e107364a6404784cb0c9e154c3b183b70c3e4c4470e5351889a302456492879bfe4c3c6f54c09889a0a1c6048cb500e6482c0ef816f02fe3304941c07303be00a41d9838a9983178470b8d971ada0edc1cf81c10aa6132c94c4c09850e2cf61d4844d15921a3e6da807324161a3a564c07507660e1a347c1df06a2365c0bf8d6d0c5b023c0e080330a7f1944972806286ef38cc2078cf8834b080c933411b8a7e0694050811b06ee34648df93bf280518862fe93e903a90dde1bb85e1167a05840af86210c5a2b248df868f181219bc3b1864f011e4ce498e8287160a2c049a885411a9d3026092812701660a1c671468f8a7e046c9bc8c092506023a316c621167a05841bb811b01421784347862d198246fc98e8287160a2c042a08379139933069668ad28c5b1a3c310811b167a05840af83770c5a0254047864d0c9e1d843b186370cde1a5c3719305198246fc94380b302520a1c6ff93d727fa4d860028060a50f338c676838327f933066fc828719811a3e310853f02362cf40af937918121a3a59ec6210a7e18b408d928706ee06949bc808f167a38bc28093a126c246fc047864f0ec61b8c32687610c6e0ddc9dc93fd1bd54ee6050809d05ae001419e834700c14e8608d8de2a6c314fc9a0d3791b4d2cf6329873d0e26193c3b186e30d2e19bc0b18b3d024e04940049293050e37e470391bf27fa37fa949c6530e7a1c4c6d48d311b764e846de4b3d812a02640998b3d260a4a4c9ea8d3aa52717841438cc1160a2c048df860325254c166a78e07240e0a1c0f08129000e074a59ec5e11b5234c4a0b8dbb1b7a180c237816526822cf2934c2870bae178428e844d089e2c5c0eb81d9180e17fc9f551bb99ea113467645799c6611344e64377823614fc050857902c2057c1bb9269260a2b248df93bf263a0a1c99c935123754ce667c83a719d92b260af8161023614fc9bc8d4127a62b22982d3791b5e4efc604526986ee15e40af8161023614fc9bc80a1011e193c3b1866f0d2e2b248df93bf25064c140918007016607649348cf8a60b15e41bb92830c9a1d8433c81610bc20a1c9e58d3aa50719443a886650c9a1d8433c81610a7e4de46d493f91a612b266758daf1bf202cc9a24377959218841bb91bba376353a1bbc53f26f2046c604811d023e04cc31680a1013a04d409b8377074e4b3465e8c891c2e4af49828d6d03c200cc0b981d30d321d44311863b001a018416b9257868e0cf21bbc3771399302631283a71b792b262bc815f0c42047c099811b0c5a025404c808f0c9a193c32887610ec61d4431b86790d2e19943478cc1237e2b246a78d450a3a075c03d81e1011631a2564c11d023e04cc0af8161023618b429f93790bae178409a813724ae03a499883cf047611dc241816d18122b2428a851b0a3a37fc60193b895930764564800327ae0182604c23b0bae302470389cd1592147c28b93b8a4af325463092bd283933060998d41026a04dc65c8c81257a4c149418d688d1f14fc9bc808f0ca21d44332811b013a36bc66c933104764cda2bcc11b034a14fc2f092870d1e058c047864d0ca21d843a886790cca15e46608cf524ae3532660c5790a7e046c3479287089a33048df8d45245a33b2660c11b1a8248b46754579834a14fc9bc811b250e32d4347816326721404047864f0ec61a5c099811f0af2330470e4579823e04cc29f93790c5a046c9438cb50d1e4ce404786510ea21b5c32787630d2e11349b091bf1a8a33b409a8137197a322495e930503c215e29b0c44d01424f9a99cc62d0a7e06940b18e2f023602849df8de28d1f14fc08d928726f232d40ae8ce7050e023c347864f0ec619bc34b86210246001c0e981d903c24ce470e8e33237e4a4a99cc08f0ca61cf4361811b0c5a025422689cd0c06502c151528781424a1c4948e1d27924ce2943d3bf073e3872347c1330a7e4de408d8cb502ba339c143808f0c9e194c3b1873d0d2e1b0c310868f1c3a38cc660cd4d237e04d409b8e251982323c28e930503c2075a347cce7050e11344e6860305464a1c6a091bf0d1d4a1e2f485e1026a05945868493020a03fc6574ce79bf238148df844d1bfd32d6312844d1b75046e1ce811b278a023a08dccb50c4214fc9bc811b19ce2c0494381611b52381ca09851d1bfd4a1e08d8ce71602178458292870c4206940b185010a7a2bfc282835115c1339e08d9287196a4d84673816127b64d446714ce7873a023c9b08ce68237046c1ce93f5011e4a1c65a862d0a7e193c3b1866f024a02cc9f78ce2a7eb046c1ce808f196a178432687610cf2339c9e593da99cf19443a886650c9a1d8433c92870c5a14fc0d285e102c638bc69b8ce724af059c92b933099cf4a1c1ce853f0142027404c8cf5089a33b41c593f505ce339a943ccb5073a188429f937901c605744818da91c0e023c32787630dc6504c9438dfea827)) (q (ReplayFast.packedGroup 6 0x90c96a41218242258c0f791bf1c3a49a49538e051c6618741d58177180e135c99b9298a54f0a1c8df92a71c6638741d5808f0c9a1d8431b86510ea21b5c9d980590ca61cf4361864f0ec61a5c9f49287099606dc0dd816f0476076429e82a6a7d301d49f453b39c6638741d58d9f09ae4d8419952698242258c71981ef237e38741d592691b754cde0e18dd6a54f46fc1a88e1ca4d346fc70e807506a218b2912cd9f1c6616242c08e1d09f6135626b8b1083df04844b18e331c4a0e9c0f78e0509aa18766cf93f11ac913564b184d51b76301c30e8dd6980f046c2f092250569135608d85e100e6482c6cf81df057205bc0bf823b1ae607040d181aa83df04844b18e33074e023c32787630d2e07bc9bc92691b75133e0ec8007024507be09089631c660e9c047864f0ec61a5c6cf81ef1b761474143817703b107be4b18d9f024238cc1d3808f089e4a9c6eb81c300e6023c32887510d16301c2eb920f03c207740b7817f253206ac6b984d5099e08f40f79188a54f01cc32787630c3e19343b0864312c64e1c0ed81df191e07840b7802f06f701f41bd811d823a00324b1c1211aca048449492a712c64fac9d9808f0ca21d4436b864d0ec21bb4a0591bf0bd21784a0e9407266d4fe603a93f8a817047c047864d0ec219e48df811b2816023c32687610dda19443a886d7280f01d41a883c508c2500a9d9c28727654fe69f49286a76724a404786550e2a1cfc329873d0d8601649d98603054e08ec9fc8548a76724a404786530e7a1b0c32887510dae01648df8e1f280e0a9c11d93b327f3132c0dd53b3811e19443a886d70c9a1d8437693b2a7d704846b2812112524fe4703808f0ca21d4436b864d0ec21bb42c08963237e162427d85e90bc250749f58b1328464cde6a08495266d508e1a884d727df4ea469653eb811e047c9f793eaa83b46fc08d85e1280e504e6fc82b50592378a9f7c64d0ec219e408d93ef2817502c2448d40a7d7046c2f08d8727d60ad29f7c6550e2a1cfc9f7540b8bc237e415a82bb02d635029fcc12112c64a9c14394130c0624a4047864d0ca61d8439e86ed0d860a9c30185e10b0246fc2c484fb162624a49fc85e12816363a9fcc5e106a24fe41e254139b4616048df858909f624a404786510ca61d4439e86d70d86504aa0dc2e70711504e8df8e1f1252501ca0953b9a7720e2aa03c351280d504e2f08b13054e502e0d48934a80f01d4235940386624fa616b8388a54f4a9c9f48962a7d70b246c253e980ea4fa2703c5011c0d4a9e9f58963237e04844948da9254e199408d85e1057208ec9408cd9261e369a9fcc46115f14fae4b1812127ea4faa958c5e115da141495853f5a6f224a404786550e2a1cfc6de86030a92132c958c05900ea4ac40db53eb8242258c03a93eb27d2180c0908929011e195438a873f196a35e49f7c4d70a914fae03a8dbd27d3077c958c0290711489e04786550e2a1cfc2a44cc19c5216242c085e1198118760e1861c998313ec9638b1292c711340908e29089624a408d85e1244e4ac46da808f0c9e194432987630ea21cf434b86650d161b0c4b193db1bfe0ae411d8cc0a7b738a414393d78c064e9e2f485e1092a351499bc4891619258e08d85e11b2e258c6ff82b9056a08ec97b49639b2e05dc60185d7050e180c0e981d9054e14b428d8962a56301cc90581df1b2e006c014816f02fe35b404781c10066193494c876109964e9c9635227889a0484494811b0bc2027c1dd831d244e36d404786510ca61d4439e868b0d864ac467382b9056a08ec97b8d9704b637aa97bd215038637ac1648dcea563113471482870c060a9c11d933725ed489e04d8121089a24a490581df1b2e05fc6b68e11811e0704019922682432b240904825a5ca1a62090c1210bc2154c26588251c4a384495893d587360b7494353d38bc2154c265839b011e193c32887630ea219bc34b86d707064a1c958c4eb1c394a1e1a88332824320940908e24a44b0b246f84e119c4a0e6c9354cc184d64cc48dd4121904a0edc70e8351012e026c1cd81210c5a36ec047864f0ec61a5c1bf838d0722075c7088c8f167b0784958462da416077c6cf817f0c5a35ca29fc53f011d227e0e19298904b330496685e11982154c0908b3d113e113408d85e91bfe4a1c15a91bb016648949a884951a8a122441252258236178415c823b1b9e13b49128d96a6a3472416489bc9983048459e844d0bd20edc1d98e17250e46eca03840f08ca125457a489f889a227c966811b0bc237fc6da82b5073e01cc90581db1b2e089c6e781c3249d227e08c85eb0bd2026c1cc83b31bfe36d490581df1b2e05fc6b681c1249e373c9c38c891a8a054409b889e967b2b2459e9351089a04842f091bb01660e7c047864d0c9e19443b087630ea21bb433786970dae1a2c0918cc10aa6132c9d98e17277e365c12193cb82ee06c2660c39f0136027c04b83b71c2e0d449028cc103a54f1664482130d1b0794346535182422cf4564844d0bc20e7c047864d0ca21d843a886ed0dae4d442a984cb276613ac70b53b3873e0d441e2846106694d46226839f011e19443a886d70c9e1d8c34b866f0c9a1d8431b80570136025c1db8e1706a248140e98cc102464c460008060a40b05bc005817706664ecc6cb4cc182660784045807b1911302609980970136) (q (ReplayFast.packedGroup 6 0xa2428e862117a9382e1c88c7a9ad34ff46d4896987224e1c63d4655a37e37fc16b800505b6018c6fb81c11ac20d84263805306290cee1cc8377023a1784705808f0c9e194c3b1873d0dc61c4c6b491bf12d20ceca0e865528060a1c9fe8b052827180c7125403a6a6180c1e1846ea6a738946dd8bcba70e4e8232ac377023a382c1cc808f283a35a432787630cde194c39e871312d20cec1a386550e2a1cfc32887510d16027c16b8009001604a41a084cb03620a7c2a449698732367c6d1860308de1224696433ba37e193c3b186e3023a17849a99413283a500c3018bd516d60cec5e885b30942142c287852b12d22f2c5eb81c1230d500e1cc809b023a500aa0ec64f0ec619bc04b809b023a27349ce8287071a0e440938e15192204cc0268086a82746fc329873d0e26193c3b186e3023a504c9ce828715e5504e1cc809b023a4df4a01c62d1c4a4ff46dd537d8c0611c29a9c64d0ec218dc9b04d69823a178470e8d8f1c3e180c58282871b5e4d8c6b481c112d1382e1cc83b3076e385c6c7808f0c9e1d8c34b8cd1812e026c1c683911c1632049c3804d1b5e4df40444377823a16242c085e1063a0e741a883770ab213ec9a98e051b0e381c26b808f17a2193432887610ea21bb436b83c508ce33429a9c39d26a6023a9f7d3fd27e14e966bc938718e14d4e2ac86510ea21b5c32687610dda18dc9908351073a4d8494384d727de367a990c5e9092a04747198d4f273a12249904cd1863a0cc419a82d705ba49049638e2886ef0d441ce831d023a16242c085e106ee38146c385591c0e13ec26b808f17a2193432887610ea21bb436b83c508ce0cd264fcc7b270e36a21bbc351073a0c7410c85590776023c326864f0ec21d8c31b866f28060ddc04f811d0232046c2f585e90b1a16049d280f904de03f4030814f0066327a1bbc08f0ca61cf4389864f0ec619bc04d811d02324d4c1bb862d26c6077c2078cd102de507466a54038ca21d4436b809b06a20e74a0154118c9e19443b187510cde1b5c9838330a7e335e49c393eb872231c29f4c09f0b1a16049d280f9020a09ba9d2c09b004a02b405d81df025204941439416a60f047400482dd02520a1c34752fd8bc2046c15a85eb25fa0b520d7c08f24e603a2090c11b0bc20ad415c8553057608ec26584eb27ba363c0e181ae823b04842f0811b023a12028cac39d0bc2154c2659194a48301d41c55195866a46541e2411d8242179c1dc855d0236178408e8121076a504c1cc8121011e31b632687610dda31b2902c2431813147453f4bf99b7a4e1c64841798cde1a5c0bc411d8242178408d92410242046c2f0811d07321202269c06725ce05b208ec11d0242046c2f0808f0c9e1d8c337869709a62fe40bc942297f3134c090811b0bc22fc639b8480926b132c94c81c327b91cde1da83b91c3d134e090811b0bc2120408e808f0c9e1d8c33786970e6e05e426980590a7619443a886d7050e0d4490281d303c235941a8809700b2023c329873d0d8619443a886d70c9a1d8431b936128224a1a0bcc2870bae1784227851d03b220b40eb8b170a66001c0b9817b02f207842ff8123026601ec8c48bf117ee20a6025808c89a71cdc29d831d023a023c32887510d161b5c32787630d2e19bc143811b0b12160427d84d31b2e33049638177253206c4414882b03a6070c14e81e11b9e2b5c8e48d45250e3024004812289a714ec2c0831d0b1213ec14385d7089e14740ec8b1103ae14cc0bb817b02f2134c5fc91888e6f04842f0873727e238a41dc93068e6f4e9408e808f0ca21d44345864f0ec61a5c143812108be175c2f093e91b2e373c0bb81c303b2074c94b852d0942148426c87370ed21ddc3028934a74b023c32687610dda048408d85e127d64fc471483b908fa120c9d253f180b2047404786510ea21b5c32787630d2e0a1c090811b0bc24f54265837f0722502441681d70902078404b83b9011232429f5d3e90ab238a29f4c11d011e193c3b18697050e048408d85e106fe076424081770772368a08ec12127d20472467c2bd119d4fa62f0811b24810476090811b12c64fa4090811b0bc2023c32687610dda04749bc93f118db1784636529d82364a42636c35126a9047694e81212816047463693eaa84747dc70b53eb82424fac08d85e123ee363a9f5c08f00e6046c2f081db03c247dc32687610d46371c0e1821e98db023c32887510d1619343b08637063a31b46cb92c71b9e070c0d68d538006017a636c08f06f635f4039864d0ec218dc0ef817f27c6354a1bdc08f0ca21d4436b93ea823b01cc047812102364d8c9c381db03be07840b7811d256a385c32787630c3e19343b086431ad23204019837a823b023c32787630c3e19343b0864318da00cca0e8d9718e20b7408e541d89ae070494c4c6d8c9e1d8c30f864d0ec2190c6b68c6d05ba00bc08ec11d00f9502e04786510ea21b5c08d85e11b6a35e49f593f1a3ee36ba9f5c4d727a94a76090896302364a749f4d2b515a54a766de80732416368c08d85e1011e19343b08637273a37640e1929d23ee387a94ec35100e6018c017803319224a746bb539d8c9a1d8431b8dbd00e6482c6d18ca327392a4e1218a92a7670e741cd8e16a66f17842758552a4d3363c6d78dc700e6077c0e1816f0359258e2f0811b0c3b0ee424041ef8166) (ReplayFast.packedGroup 6 0x12146038e031bfe0b741c68331126237da59ec3b3077218b49bc8351023a17846d48dbb1b6a023c32694110ec2100c3768db9071a0f146d5893188ce0dac5b5462d8676179c2ae83b90676046c2f0862d057208ec59e8d9f1bae070c04792ef12612cf659e811b0bc218b415c823b056a0aec1d983510676023c32887510dae1a2c63686e325ee365a371c08f0ca21d4436b864f0ec61b8c32687610dda0d4408e82dd27aa0e14265927b03a20f142418af298db373c16e83311b82103c9878cda967b18b419d89318136046c2f082b5057624c40ed81e10766023c32887510dae1a2c59e927b2422132c0e193d51b2d2cf608d85e1057208ec04d8d7d1ab2070494649319b4a35e40e193b08c5b0ee404d83510676047459e8d9f1bae38140e1862d1b760a1c4984b3d8766026c1a8833b167a31b40ef817f0d1e361c6e18d61038600cc29f468f8a760d4408e85d70bc21a3c04782dd0c9a193c43994110ec21d8c20684030dda1b8c1c284a10a560f1429184670e6a2dac3ba850f0ea617245eb4b3d8766025c04d83510676023c32687610dda0f146038d871bfe370c1c8838d0386483c63d8b3d1bed31b61d9811d023636a4047864f28221d8c20784030cde33641c3d3e91b710cee19d8387174f0e641ce83a1073627349df93e6904717841438603160917f628c851323110e1e1c3833b174e17f4717929d1be117f61c38d690236178415a8ba7023a17a422f849515e64d44113887503a21f4a1c3cba70676046c1c385fd124e208c70292b51bf1208e9bc811d0236178424087579c3a36ec71991bf050e1d5c71245fd86760e1c047864f0ec61b8c9bc811d0bae17842ac8c6d17fa36a47038df9237e17f46ff4387974e0cec9bc811d10460e1c047864f0ec61b8c66f8da91c0e38549668dfe99bf193c3b186e306764de408d85e1090204747198dbb254e3854712438786764de494e8e05023a36ec9e98287070e3892411cba706764de402c811d1046023c32787630dc631b46d48e071c2a37fc03a92a898db194c39e871308be0cec9bc811d0bc231b4990482386a2208c8c98d3a90470cec5d385e10aa6132c9bc8351023a464c698808f050e21cc1c3c823070d2e9e19d811b0bc22e9c15c8e2f047609ac04786510ea219949988cde9bc70edc6f14e1585ba4ff2077c33100120b740778cec9ad30cec71793409abb2f042338ba295e717845828afb08ce2bca63cc22701112e9e5d3833b26f2156408e85d70bc2023c32787630dc631e45fe8da91bf2381c8df83b51bfe38142fec51d1ad22c045ea82df05c20a242fe838f231131e619d93790ab2023c329873d0e262e9c08e85e1283a31e4668828716022c1428e853d15fe13cc70e83b11c2d33466dd83b51b5d31e69bc85e118db180c582846f050e12246984ba78ab204740478ba70c9e1d8c3718c6d1c0a381c1d88dff05ba35a2636c33b011e194c39e86c30ca21d4436b864f0ec61a5c3378ba7012e016408e8c6d050e04a40048007250e074c26581e1281d31b69bc8c6d1b752e9e1a885590676047408d808f0ca21d4436b8cd11c0e2e9c63c8ddc974f1784671840f17460cd429e8ba699a30c7422f83bb012e026c19d8059023a17846688287160a5034301941b1c2933469fa833a98f3016413081b5004a03e219ec66f067a04a2603c11d0bc250441438467160921ce32887510dae193c3b1866f27aa4a1c9838dfe8677046c19d8399073a4a44312433b90e60cec08d9291180d21ce439833b0236178415a82c9180e4ad46f14c0799a2046c2f082b5057631e46034cd18236178415a82c91a6d31e60478c790c9921ce439833b0a02046c2f082b50592361408d85e106760ae411d82b505920aec26b808f19a219340e087611a6e357433c937102cd3346938808e90e70cec1db811b0bc20ad41648de307720cec08d85e1056a0b246f88351011e19343b086ed0a764ea49db48719c0e361c2c48581063a135c27d887110e6028a478c22703b5195609b88f0867b02e405b918886770cec19e839925390cf619e8d870676046c2f0865509011b5637683c48cab04741da83b9076237e47038dff09ae0b749ea8d690daa1d8c371433d867a0e741d0839b0ab2273219ec33b0236178419e848086ef01cc051433d867604741da83b90762023c32787630dc60cf46c78d971b460b749f7433d811e193c3b1869707620ed419e835106ed0cf6047864f0ec61a5c1dc83b507620cf41bbccd11c2d0cf6047864f0ec619bc32687610c6e0474a09808f0ca21d4436b939d2816135c9b192a327aa07046b6433b823a0ddc19d8625067a361c6fc805b237e37fc2ac8e07011e193432787610ec618dc3718d6905ae495c32a4625873e0e6c942433d86760ddc08e811b0ab2508c8df808f0c9e1d8c371811d0bc2189419e9403050e2c149a99320a807194c39e8713023a500c9ce433d868e016c16b833c8c4b193c3b1866f0c9a1d8431b811d0c4a504e1439311a62204a29a9d3fd282518968df805b0ca61cf4389811d023617849ce93530c0611bc5b5848512d218946dc835f071a36aaa11c5e11c3a387c3018b0510f60a1c6d7896980e6076c310c22901450cee1bb811d0bae17841cc833b1c0a2ff46fc91bf076e37fc703808f0c9e1d8c33786970dc635a4004800b05be0b8409489691b52))))) (q (q (q (ReplayFast.packedGroup 6 0x249c08e838b242603bc2c6858104ee2492582cd9719da24f60e18a92926f0b741d18071023604c40569213011e193432786510ec21d8c3a886370c3e19943458937127a25a666a92d301d124f6038811b026202f4056921302ee00340188cab192a070c1219214926f01c408d8131017a369465392c91af1249608d92130bc2154c26584810d52373c6cb8ced1c4a070c207824312491aa61d186a88717047405b8d1f124e03bc05b8d0b016e34140e180b7025a17842a9850506a20dfc49e411d81de046c04d809f07320edc1c592130262009405680bd023a371c6758cb9011e193432887610ea218dc33292c901ce4fcc6c7411d8136046c1c58131004a027c08e887389da06da371cca70062507a08ec0ef0716484c2c6858104ee17ac371811c871702dc1dc83b70732347c6928d1906a20b74047864d0ca21d843a886ed0dae0f141988485081e348c66481051a1d03be05b812d023615640778d131c0e01c40989315004e21cc28e8dff237e0e2c6fc8399284121ce43980ef8ab2046c077893726f224c49668736926f03bc05b811b126e25a403a91bf07163464013813092d324dc2ac80ef023624c44b44afd80e2046c09880ad242602dc09683a70a3a2bf24e6c071023604c405692131c662c14494927692d302dc08d8d190e6e016c4b449378ab203bc05b811b126e0dd403a838b004e0b5c17391f91a2e349c961834d07564a8249bc55901de046c498837b863a2b4c05b8d271a0a0dec68f49318bd617a449b4737816e500228dc5810b120c7427d8dbb0da6146a077c399013e026c2ac811b01de1cdc49889cd242604c401280ad036e2d9c8df8ceb17eb023c5e8c1b50ca208ec96d4b6789e60eea498c0ef0ab22d9a39bc09b016e04b408d8737256a0ec4498851d1c2d2d9e1cc809b023627349098131004a02b40ef8aff237e363c6758b3d848649ba57fc399016e04b457f808f0ca21d443328b050a3a365c4668cec960b33e44668da295ff0e6457ecd7919b2090c047927325d5273605b812d1a32349c8df92951a3e258e9c3851587223192077c09f0136156408d85150262009405e80ef036e132c4b183b106a20e643548cbd006248324b1c55912c61452077c09b023604c401281df015a484c2c6858104ee258c1d880ee8c53147466c40ef873202dc09686290da6023c32887510cca03bc26b8cf9119b090c0734629863a16042c484fb0732026c2f086a91c52365c466862919d9258e18e809b023604c40138389077518a60bb82430c522b1a369cdbd09ae35e228dc5e11b7a35e466c860304862b1a28ac351073202dc09685d717ea349c36993791a124a5428d85150762349404786030c9a194432987610ea21cf437686d70e26501c958937d05061036206840923111b4e05b8d2706a20e640968d0509ae1b4c94a83b112c51b4e05b9363270e340463281c10da5258e05b8d271a0a135c18e83990776023c32887510dae4fe249bc071246204c400c80bd126e028a371c0b707720ecc1cc809b02361b8c68f8e251b2e484c0988ced015a090c96b4937814e055249ad23f0c6d21ce05b811b1a2636a40388872926302dc08d8d1910e636ba466c0b70236347c6da8873a51e04c2371c0b706fe04b2354d26b27a91a3e6c38e070b12160427d8df909ae2f32312c2bd15a112de2408e04867b2334354433b8bd6381c6de80732416368c1688d4f03860af449b4223a5163762090c39925064cdc9d9411d919a0b4435440efa5c2368a05bc0b7073a0e841cd862512c6273205bc33b0bce1574077811b0bc202dc15c811d124e096c6f1411d86760474090811b0bc20ae411d83b71b1e070c927808f25de36ba08ecdc7076e4efc09040b781de04742eb85e1016e4de449383b907660edc6008e171c3a37e46d7808f050e193c5808b050ec6145c28f8601067902de077868f044602dc99b8df8816f03bc347853b067604742eb85e1011e193432787610ec618dc337869710e60a1c5808b050dc604a41ab8007017202dc0e981e703c624c457f84a10b5a136c395872d0eea1da438f8747096e15d457e8bf7098e2ffa498c4eb126a363a439c33b01de1a3c04786510ea21a2c11185e1266e154c26592688447047404d83b71b1e37e40e1808f0c9a19443b087510d461a2c907822303c223340ed823b242a36ba347c33b1b8e0edc99b40ef8676179c077855c8c5b180c26b8bd081df03bc1a8811d0bae178429d862d052e154c28284fd0a062dac5b38b690b32460a316c0ef124e0d44316808f0c9a193c3b087630c6e19bc34786e3050e361c0e180668dc70474988468f8676023c32787630cde19343b08637039a04749bd93108c5b18b407783510bc2023c3479283275e21ca347c08f0ca21d44345864f0ec619bc32687610d4618dc08e8d791b52070c0318001000604a40d58299044518b619d8dc31b4a4a0c4b1868f1bad03be19d85e70aba0ecc1dc862d26f20d4408d85e112620ad415c82bb0476096c1358b3d06a20cec04786510ea21b5c33280ef18da37c4371940498db375c2078cda967b0c746dd8db519b20b74940840f0cd61b74198493187660ee43168097013e026c1a8811d167a023c326864f10e61d843b184cb0dda19bca0483c5126238947028391050e323c0938c078266021a498c6510ea21b5c1a8811d0bc2) (ReplayFast.packedGroup 6 0x16342c4858115a613ec22482770e6e117c4548c031b2e33b471492c704862ad456181ef079e4632454d3870b02162427d81cd11522c149f88b1784861b4a582d387039a2a2c57f93f095172a2c55a4aff89ae0e446404a8b86fe2b0a454c39117f11cde135807303be006c9c38559071602a41dd80a288931604135807303be009400d93870b1a11241c5462d8b02162427d80b70bc230a462a8c4108f618b462846d3872231821c5c0b7071631222ffc025003616342c08449820209bc07c438b816e0e44606426b8bc209ac2ac893108920e2c2ff8dff1c0e14743698481063a339c56445ff8b1a160413b85e1050e17fc6cb8ced1c52090c541860323ee38922ffc287063a16342c082770bfe1b4c39b8b010c5214741218da28e6f0c742ff85e109021802369c3b50e6d180622691bb0486367a2ffc2870bc229e453f844d0a3a2fc4719438b8892156449880b7071630e46ff8e070a3a1a3c2268e051bba04348eb438b8b0215642c484fb089224c42c6826b04ee0a1c1c58d9719da38a4963824314f90e2e2248559126216342c0826b04ee0e2a26ac24319d633e431484d487170a1c1c58b0114f214742ff8da287170a1c569838b0bfe05e46d145ff82ee090c6758cf90c52135c54545fd816e30a460b920518a911262ac89310b1a160413582770bc236a46da8d7919b236f41218285063a47dc2f08dbb196a180c55c42859b7a2fec2c485810bae17846d784fb0da629f455a8ac715860a1422785ff0bf90a0e3008283089115e67058dfe87170dfc53f426b84d6156449888a907164ad418e85791bfe339c57ece070a3a2b267028d3b0bd212542448bc08af34ad418e8931050e15e443893d7250921c614383a70dc714740bc8b008af34ad418e85791c66197e2f486e2871716042c484fb0cbe02a42f585e9071637fc6c38df91c0e21c426b851d1622047c95588f6871717841438ac91c523304301838a9593178424089cd850e17844e6851d162e180c91249cd8bd238cc22686e3892a1b8a498d3ff117522a613585590cbe22a4494c1011bd522a62c085590b1209ac32f8737256a13ec4548d871bf2381c26b851d0d1e2c4408f92ad11ed22a61cc8097050e22a4580851d011e193c3b1866f0d2e4c1409348a9850e0e640bc8399012e368c6a78177011e193c3b1866f0d2e074c0f09207024602c407d8cc48e6f0eec18e87371bfe4f6c71247378bd212541cc87371c0a38cc3ab8179a70205e239bc44d0dc634ec70384890a3a2f02371c28710462bec2448d4e8cbf02dc2c48581185230e46248c55050e1474580847b256a13ec26a8c40870f36f42c485811b5e13ec369936884d736d42ac8dbd074e34241358387011d12de9558086870f17842408dbd074e36ec226929284d736d46de83a7011e36f41d380b7185a19443a886d704d6334416e86d306660d3c0818db884d7194c39e87130c9e1d8c3378d31074e36a4301844d08de121c1c3411d86fe0cf208dc44d1be103be39e865e816f03bc08e811b0bc20ae412d82b50bd602dc16a8071023604c40568025246204cc07785e1057209ac02c8931012e0e6491b808f17a2333205bc0ef023a046c2f082b904b602dc687412d8b9a4e641648272823b047497e80ee823b03bc05b811b0b1a16042f082b505720b24992827281df02dc08d811d1a2601c4098802701de0e246ff40ef816e04749948d1300e2046c09880ad0032009409680ef1b0e4de46d4851d1c0e0cec5fa437b8772249a19dc39907464efc6fc40ef81de04746e180b71a2601c408d8131017a32c496486370ec219342f0808f07320e9425b411d81de04745648d64844718dc3b0864d073a023a08ec11d04464de439b8071023604c405680252426178419d8ced06f6023c1cc892907171204712437b80b22f4219dc11d04464de439b8071023604c405e80ad004e0094909837b0bc20cec0478399074a0e9c454433b816e04b49bc80590ca21d44332833b0a3a4fcc975433b8c9a1d8431b8059198a387c0188061068e13cc1a0422381de04741bd86e32426088c582928884470474077837b0dc601c4909811b02620094056838b016e04b44e681cd15fa088c1d3838106752bf698d81e100e2046c09880ad246204cc909808f0c9a19443b087510c8618dc3328afd15fe4f1c03e8c7100be07fc9864afd99b623346be49cd95fa4a744e646e3816e349c39b8d0b1a3e346468283a7011e19343b086370d46070c03986e3004a07744b4c1e1043d1b8e02d8073016e328c02f8d01005a00d40bf802b05ca345a1bdc11d01de02dc096837b26f2146c39b8071023604c405e831d15a61b8c65e803128411b8e047864d0ec219e431b80b7025a01c408d8131017a48c409986e30a3a353c492c2bd02cd18a63148cf88a37373c6d2851d1bb10dee08e837b00e2046c09880ad004a484c2f0838b090204741bd80712426046c0988025015a0e2c18e8ad3011e19443a8866512d20474077837b242601c408d8131015a16342c08277063a2b4c28d892526362bfe0f089378386483a492d39f19b6227e63692d48a370dec0389213023604c401280ad07160c7456989370a3627346e78177258e227a1c5c1df15fd047608e892701de04741c58925242617842a984eb27ba363c49e8cea924b02dc99b8d18889311248c4438b823a)) (q (ReplayFast.packedGroup 6 0x497c022851d1aed180614380a900b20aec1138d9b281e08ec92f8015036913569bc80591b7a0e9c26a8daf115213cc0db44d581521784047864d0ec21bb49aa937900b20d1c1a4806d008e36aa142d379016e31544388c2c82f304849bc81791bfe36a4702844d15fa38141d280b7187234ec1358df90912023c329873d0e2611b4207840319c6040c701417982424de40bc8db5050e38946a285e9092a4e9c2448afb08d62bd20bcc1210ab21954054937900b205e4022817d24be06da0bcc39b0bd212540bc82851c6636ec143851d02e60a8697981d8850b17a424a85e1089a197c6de88f11a6109ae1db93be82f335546b98d2b050e113426a41218242347c0bc8d0b0bd60b4467e8d131a0a0e6c04786530e7a1b0c32687610d460af49e1926d03c209ac90b8d0884d702dc60d8055117607440f282a118ca06a4052926115ad048609081791bfe3594142826a87170154022806c850b0ee405b8c3900aa178494880950aa64984705426b9a76381422685e9092a122452341ef889e46220edc51d1c65074e03985eb0bce49140ed412182f235940e9807303be05fc0ed81e102f207bc6cb8dcf1ada35140df82bd024248420f7c17903a601cc0ef817f02de006c00a85e103de0254050855304d6497c05b8c29183e4ba415e927c84d7006c00a80b724be30c20f7c5e70bd601cc0ed81df02fe085c0b7801b03c202dc09081ef0772028c052838b186107be2f582d10bd209ac1c5849503de34b41428d9e83df1a3c32887510d1617ac168858d0b0207bc13b833d089a18046b981bf035507be347864d0ec21a8c371844d020207ba371cd4d1ae606fc9e1438b816e30a460f92e9057a4842135c5e90bc234cc6eb844d092a122459b8afb05362f120e9c17903a609ac05b8c490bc202842a98095013a17ac1688d4524c2208a135c5e103a602842a98095013a05e42f5858d0b020b44135815f04ee0e2c371828724c202dc6148c31183e305c15e824314e10e2e2c6858103a6027404a80a10bc2154c135815f04ee0e2a135c5eb02f20b4413592610c49074e0bc81d31b6a0a1c6e785eb0bc20b446a282bd0c3a191656885e115b6191471248239b6a373c2f585e727891a3614382bd15b20dfc568462d841e0222312c5eb0bd2179c10981510c4a0a1c3168823089a35343468c8e90472b444ca82bd03ca31a2316cd3318ea375c09b844d119118966d28c731a6236ec09b82bd089a2342135c0b7185a30c460f847b050e18920e9c1d31af20a1c0bc8d7d0bd617841688d2d057a2b44226861d1b3d07be2f5858d0b0209bc166833c83a705e40f785eb0bc20b44135861d014a17f414381770d1e193c3b1866f0d2e074c0f092af0c5a04cc0938123016646ea347c39b011d18b605292ba8bfb17a424a8da51a6236ec142c2bd089a122459b426b8bd605e416885e90bc2054430e85eb0bce084c2f48495050a0a1c9d0844d11922bec568899500f6059463441ef816e30b414385e10c3a18b20bcc1791a3e07bc4b1893083df08649f2417983de026405b826b02f230e42fe868f1b5117f60f781791b0e37fc2ac8e070a3a4c748cd80b71872025404c808f0c9e1d8c34b81d503c249742bc454180824fea0bcc26b03de026405b858d0b0215640bc8c491b2e17f413b8ced048615043478db48a83365c71485e1050e05dc5418a7f0a8214f43abc1a3036117f60bc80b7125231220bcc26b03de02642f585e90b1a16040bc82770bfa4e1c0ef8151115202dc6148c17183e3034121813711860dfc46045fd83de16342c0817904ee156413585fd012a02741c580410bfd195605b85eb0bd2315423d8c51183e208c616938702a21954606417983de057c2ac826b063a026447b80f502f21a3e45481de82f31a3c32f8e330eae0e9c0bc465f889a197a47bc5e9092a02dc2f08c5508f6314460f88f18c0612245e246e3812a027405b85e90bc230b4020847700da1b4e220849887170a14143838b0da6090c9f5468f8bd212542f08d31196a36ec2448ab3178a0a7c57d462d8bd2125405b847b18a2307c26ac48915f50a161c88c7284d707bc2ac8ad304d637fc6c38e071bf2466c16e828519c602cc26a851d1b52327c9b18d61007248f226ac5811b0e15647038df909ae02dc61c858909f617ac2f4868f1622047c47b8ddd070f041c0a742859b0e15647038df909ae16042c484fb0bd617a407189031a761134347851d1b52327c9c3813702a223aa135c58103de15642c484fb013216342f0826b1b2e38a4963828504ee33b41218a7d158e0a1c14d8db511e22a3a142c5e90bc2057c6a284951c4a12243018be084d715642c0858909f62b4c2c6826b04ee0e1c03b93870c5a0a1426a93a5050e1b8a26ac24309aa0a1c66c4285850a0a1c60445fd816e30b414385fc8c5b368c67c938d04860e2e53f837f14f10e1e2c0858909f60e1c9f58b1715fe2a2a1c3c391192109ae0f785590bd616342c0815f0c5a2734135810104de0b3c19e844d179509ae1c38dba83df09ac9c381ef0a2a347a0f7c26b00e6077c05b81ef187222a413581cd03de327c9b18d610072156498e8dff00e6077c0b78df905ba0e2c6718449816648f21c5c0b7089230e20f7c26b00e6077c9c381ef071622a60548737803600542ffc36900d9112613580730bfe077a0f7c55904d6) (q (ReplayFast.packedGroup 6 0x18b491841318bd605e41688121242602dc2f481311892373c6a28ced020e0af40868e2304d6056c7128493080a121c598426b9c46484c6768cbd015e3514918813302ce19f43a8866501d210148eb8e24826305e430093790bd60b440908283020e043419e813102b618bc1358c9b1a92353405784050c9909ae2f484930bfa0af4135462f874a4f22135c07104d604bc09992328bfb17846e98dd7080a121c5988af505362eba135c059004a02b40da823b0c5e039a098c121067a01c409880ad073609ac2fe864d81d218be333873d0ca61a3a2fecd49080a475c6a6426b824248c409981790bd60b449bc8283067a09ac28dc2bd246509ae09085eb0bd248c40aa80a500e204c4056802502f24de49098dd304d6146c5d591d71bad09ae02c826b014606d46e383b90476227a19ec1790242484c2fe83a3267209ac6754283a42602dc6188c17183e0af41418c13015e18bc0ad8c51074a023c32686510ec21d4433c866502da039c074823b08c20cf2317c0b70bc248c409981670cfe1cf4329808f07320e942408c50850702dc6168c3117de17ac2eb85e10bce4c4c05e8c0d042647e40f293231336056c4d189910a2e147c1418c508c03048408c80b70c024ca461c8dff020e32c4057810d1c0618bc918815b1c0a273c322c405035d18be7018d3b0c5b04cc312c68f091648ec32646018242484c0bc80b70c0231246cb8dcf1a8a33b40838243057a32f40ed810d0cc2388c3b08679091605b2300c12102f2484c2c6858104ee17ac168833d02320dfc99a45fda426333466d82bd011e19343b0867902da059c6788487026633d4124c15b2461076e05780e682f305e409081db1bfe377408c9329016e30e430080590152041c65880af021a380c03683471a764de46d4839b0916092499a81b50a3a009470391f904d602840ad8df91c0a103c8ca42498476039c33087610da9076e0bc937900b2048490981190bd616342c085e703b60b3c1389375266a18bc0da82150bfa005401280a700da47e41a3815b1bd6046499a833d070234dc8c98df083b704840bc8059049206d401291f902b6484c08c93350bfa005404a810d0bd2178424a81db1a8a33b47118e25090e10145558af5053e2eba0edc05900da0d1c9bc855903b517f60bc9379016e31242bccc2d0ab2147462a424982f20484909823b0492041c2bc8ced197a02bc07386670e7a194c5d3808e8af305e412480a90242180402c827926ea0784086806d068e4de42f485e1093215641cd925f036e05bc23b932b0e2a1a7439f81db03aa36f46dd86030a8d076e0ed85791a6214749db45798736464a0edc1db1b750dee0138318849305e409080b71892156462a80b726f230b428e83a7011e193c3b1869704924dd40f081d502e6308c1c8935f18190926329873d0d86193c3b1861f016e08ec03882bb054a180c628815b256a04c499d8c41015a02f461182dd182605cc01d800c848302dc61a4179824205e46ff80b7187201c42f585e904824e1c0ef8025025e05540838ddc848304649948d87242616342c08277266a36a428b851f0736023c32887510cca377405b8c3917fa175c083810d1962380c05780e701d209041248401231105e609092130b1a160413b817902324cd403885eb0bd20dec9c3857886f70484909858d0b0209dc2ac85eb0bfa0b3c1bd4601808618021bdc11906f64cd2300c0710bd617a49a345fd82f2041c05480550bfa01040368337015201040388c788bfb17ac2f481552462056c08c9335242601c42f585e90bc2055409780ad0bfa365c6a28e2919da32f47128c890486180c09d88c48bfb18a41cd808f0ca21d4433280e7048635e428e8da28af3077c012812f02aa4d0c083837b823a37aa19bc50f050105e608c9335242601c405b85e11852312460b82430ab2315428e8c2d03be00948fc837f02b62ae43018c50824304849bc81791a3e24c41358d1907460b741bd8d1319fa09ac68c8d0b011e19443a886650dae19343b08679057a02dc60d80590b1a16042fe817d0af206d40db8271099605b40818333066e108c69145fd9a164de46848d0103c613b493d4579816e306c02c817d036a041c080823b262d0dee0bc812126f21564498433b82fa0a1602c887282f30a146ff812102f2359419d8d3b26f209ac6fc808f0ca61cf43898da917fa17a42eb892707721254702844d09122b2457d846d0a2e147c144840c850b17ac0bc82d102424de402c80b70bc20a146248dcf1a8a36d441182bd050e01040528adb15b219141bd8e290a7a497c56b44d582fa0682142c179050a35921c1c095012e1202142c12102f217ac168828526f201642f389270136025c1dc86250bfa0104347864f0ca21d8c3a8866f0d2e1b5c1c184d5036e05f431644d584d6016426584d5068e01b226ac39b066638748c98d40850b4de405b8c2d18621a3460f417982f237fc09080b7187202a402c8579008201b41b7838d1bed05e60bc80b7189202a409085591c524de46da83a1011e0a14054864f0ca61d8c39e86970d861dcc30093aa850b4de46da80b7189201640b78173036e35b4022925e82f304840bc8559050a02a402c84d50caa197c1da85ff06d213cc00b833e8cbf2b4c0474655850e02a402c864f0ca61d8c39e86970d86180411681e103ae1dcc0b78173036e) (ReplayFast.packedGroup 6 0x4cc9ad92ae859b0b347e3824302ee401415e85150ea2112c8114515814a19f434c816703aa04cc0f092ae889719940ed833d820e3e12166c177050e076434c86970ea21d8c332867b05463f9c7e682bd02ce04d40838f748547090c998412da02a431402080a500de301c7ec80b3050e048c33787630cf62494825411d823a04b486f911b204e441c76a8fe9054605dc0e1833d059a3edc0248177038637f46fd813320b60d14651805f00ce42a401a834722b20d448ae838785ca131c18a4345816618dc31d87610ea2198434a867d01d207540b481e7231645da044c06f03c20222166c0b302ee070c01892c90c6e1d8430d8687258200340d6839905ae0cac8ae805b05990a8e0bb81c320b60a8c099833d826201bc0f081e3105242a2166c2cd068a18dc265876125350b3602f8067006a0d1c9b39158854702cc09286710cde1d443b1863b0c9e19ec033808f048f0f040b4412d823a04b486690c51d5640547ec828701660b34123823f067a04a4091904b057a04d47d6838721e2112c34b87630cf61afc0b682a3090617ec23b444b809207640eb816f02e607840cd907a870f02cc6c88d9508960b7c0ec81d702f64c7a16fc6990d2e1d443b186650c9e0b7c074433d850e19cc39e869b03b2075c0b7817303c2499c83d42cd850e4cc433086670cca1d8439e87510c6e0b3434d86c103ae086c6cd42cd957e1c5434e8d5303b104b609682431f8e3f9473a8fe103860a1c0bb81d90d2e1d8c35293c31f9904b60968e8120424e8c7e3412d825a0a1c0bb81d90d321a5c3a887630cca1a2c35f92151b360e1c9988fe4825b0cf487c411d859a04b408e90cd218a3aac80a8f47050e00bc0f281d70d3a1c54325807d072704dc825411d848604747e3412d825a0b341c990cd218a3f647a3828703ca075c64c869887270e4c76190f91fca3d441438177016600bc0ec86990d2e1d443b186230d16193c00681b1011e140616b832b09960e6489184b780b60d121c9c33d050e05dc0ec86990d2e1d443b1868b0d7e48546cd838783860af4748433d9fc24e8c75c42e1a4ea1b0216fc469011d0b3686f911b220e3b547af817703860a0e0f28131a4f20752096d0151d024084790901b03860794344412183b22ccc339411d84863f9473a8fe11e1e070c143817703ca49e40ec411ba22e070c7654087823216342c08087242604b2043c1190bc2021c15993e1010e046c08c933f0242090208dc11d117604642f080870572058499f85eb0bd20544141811b17aa23b498181310212124c6ae411b8232178415c816102350a0e05b847b0505047608c8087267e090408e8121808204642f082b901320acc3f08c78823b0464043933f1a1e021c2f585e90232054408e933f0bc20ae40b082b31b4e12541138121119207444534121824204c66a68137191d04862f08af303a2270c4df84671371047608c85e10572058499f811a810f04642c685810bc2021c139815d056a4f8409081190bc216042c6808704e6057415a829702620474166845f0bd617a40a885d70bc203ec98188fb044e22ac29992bf11f2040c8ed42cd917617ac2f4815101f64c0c08d88ec826316042c68273015201bc02085eb0bd212da08ec1190b021634043827302ba17ac2f4858902a2047495a855909f61404498851d1af234c46398daf026e135c1bf88ea823b14542f585e90232054409085e10b021634043827302ba0ad4098811d059a353208ec5eb0bd2054408e82cd889a1e6407d9302823b36ec08e8c8e826304c49e0426b8d8a1b9a098c1190b021634043827302ba26f409080a901f64c0c91b4121810e090208ec137044e1e343c240878476046414b85eb0bd2175c2f082c9056a02640b0811d026222ec0439363270e485c0ef815103c2005413592ff020e4c0c47688fb11f21134a0c8393257d021e11d81310232178416482b5012a02642f585e9059a04840208107029e021a090c1190bc20b2415a8095045a22ec0b08219052e17ac2f485d70bce054410a804525fe041c9ac93030b2e234c476812128310b3611d81310232178416482b502c2025405b8c2918a230b41d28177045a078497a4283816e307c45d85eb0bd20544606813711d904c608e81190bc20b2415a81610bd617a40989363270e485c0a881e104d6041c97c93030cca1d44338851501660dfc092426b816e306c60f847b184630340598039026e01f4092864302f31d8433641318232178416482b5026204740b08179050609ac9e042838232178416482b50bd617a41c3854084d702842f585e902a2041c97c93030cc2199c3b0873d0cf2194c9cd938502cd05e62f585e91a1234c46dd844d021a041c2498db9029e505c24388e8826302dc2bc411d8232178416482b502c2028404a939104320a5c2eb8cd519922fcc9108cf523760e9411681e10262336408e8b3903aa2f5458086990d3a0a2415f87510e2a1b2434586e50ed206c41c287470b5a0b7c1708574826304649c885e105920ad40b08cc923762fcc6668219052e17ac2f485d7270e0544630813711a204861c9918e823b1784314855309961d5a08cc1311bd604840bc8131023216342c0921304e24cd42f582cd023a3772098c121023202dc3008131265230e46ff8107196202bc0868e0304d6056c702862f0c8909ae0908d3b1bfe)))) (q (q (ReplayFast.packedGroup 6 0x79c86b4345826a00c431741e7852e079c7d6804901fa3f6408590ef0ec207840f1907b068a017c01a90e3104b131c0ce434583c236546c8874506891d866ca8d91043e1d8483d84010c6e017c0338035068e15d61a990e3070e439a200c0b324c64b7c07481d703aa16dc200828902f60934319857490470fcc263878d85ca0c5a1a2c0b30c6e05e40928123039e0d123bac0490119087e0b9803303aa209402f41e79b2a364409a80b10062017c31b86390c7a18fc0bc86cf120219fc355812501a605a41e5846308a21c2c3b281e7043d1db6825808f0eda3d1c0f2813721ae041c7d6814b006e1e0403e864f0c86192403586cf0cfe091c4504771807205cc3b7c07d26ca07523b6d04b00de029486b864f820e04347d690ef026a193c3b5c6cf0ed319e43b3c48b02d1193e3278161073e43c23b1c23b04ba4cc47ec42eb8bca1b3416042e985d60ba42ca4761957e4cc49c991ad03aa18f46a9475980be1d4690493308e9f012c10592ca8e9b078c0b981308e8f04e43a3474b82023f823a4c13301091d1e058851484eb4e2c90a426d84da161c13a4745826602323a1c5d923e51d0602d91aa8e7f0e7c9d4473d8bb2460a39dc05524c117fe02d85fe8e6b0e74943447b8bbe4c0205bc0b708f51cc6027819a8e5f1764901472b8bb2474a392c057235114962ed85248a47176c29145218bb61482228c5dd08a112e62cc84b88977166425d43e38b360f8a1f2c59b07c90f862cd83e08b97165c2e546058bb21812145c5df0515114e2ee8452851b177c14645cf8b2e173a1efc59b07bd181e2ec86068967166425944b58b3212d2391c7590e911c763ac872e8e071d6438146b18eb21ac238dc7590e451b0e3b486c28c471d44311465d8ea21972367c7612581186e3b0861a8d9b1b3c36646bd8d9e1af2350c6cf0d411a4e36786928cef1b3c33b47178e3a1c6a382c71d0e091bfe38e86fe8dd71c7437546e18e3a1b82171c74305c51c563a1873a8e271d0c39846e98e861ba236fc7430dbd1c263a187248c4f1dd431347078eea1cd237ac7750e551b1636287408dcf1b1438b46e58d8a1c22371c6c50de91b5e38a873e8dab1cf438946d18e7a1c1a33fc73d0cfd187e3b1861e8d0b1d8c34245e58ee21792365c76f0bc91b0e3b385e48d831db42f246bf8ed617922bac74f0ae91ace3a685748d4f1d2c2ba46278e8a15d2171c6d105c50036313800c8c47188c006461f8c3e003230dc61b00191a8e22d91d08d3b177436546098bb2182234bc5e10d6518660299196811b01bc04641b580b206d21c4c075071106e602c81b8836f01640db41bb80b206ea0efc07303bd077603981dc8c2f178430c46158bc21852309c5e10c2517562f0861687f316841fc433f80b60cfa07cc05701f102160378084811701bc04544c98b3e13221ffc5a107fd0fee2d083fa87ef16841fb43fd8b420ff2036c05500d90dd62ce85d4825701c4095412f80e204ba1a0c05b06810d0e02d8342810f0dd4043469585da468a347c045233106f602c81bc8d1b02dc62a468b816e3142344c0b718991a1e05b8c488ce702dc6204671816e30f2337c0b7186119b605b8c2c8ccf02dc6144665816e308a330c0b7183d197e05b8c168cab02dc6094653816e306a328c0b71871193e02a811d8732028a047c11d011e437c88d905b204e441c6fe8dfb0c8a3b541e98fb701fa44ca326c67d02cd0f4e0e18177016204d401892c90c6e1d8430d866d0d0e1a54006811b024a4a5c90a81d509460f4c14485b5263d191608091328c77129c17b462fa696017a269c1e10335053634c87510c764b22047c11d011e408486690f9050e05dc0ec869d0e2a19d488b9053023603f47d9411b816204d4091408f829a0474047901b218a3ae482682bd02363ebc07e91028643122c1ad84d2823704d49a592c8811f053408e8645011e3a0480283211f0a03f4811408f82ee015c143808f03b21a5c3b186a50c5e03f482b811b2785191680a904b050e0af42bc8fad01fa435a190c1c3259218ec3a886a72785023e0bb828703b21a5c3b1864f0d321d44345863b0c4602c428a81351d22070c018808f252e0034031839909960b5c1908347067e41a2317ce5d1f2e070c9e14579826a04b40b344cf851e083a0a6c11d099e15e4317414b829a17dc0a5462f8202440a316c62d026e04d4780462d9e6604e47cb4629850e076434e87150c961454000807c8af315e4300c101204515e60bb85790a2a02c42fec10101f63ed22bcc10101f6415c09a8fb4843b0af410e4515850e04860908122899f040486b412d8cfe19ec39e87630d3619bc267411d823a04b486f911b204e441c7f4817720b614547af81e5026e075434e87150c9601f401b8fb70a83041c8994515a2660104052902702ee02cc02a82cd03aa1a643a8866500da04341b480e922c2101c8ae42cd80820294044412d825a408486690f90a2a3f92096c12d059a150480d8fe11e96413415e813705462d340b3454182ee15047e38f0f050e07940ec869d0e2a192c33a8fcd026e01f400081228a8305dc28a8f21200a079415e81d50d2e1d8c35282208a2b05dc14381d908971a643a8866505450b3686290151fb23d1c14380b303ca075c34e87150cea0e4c091412d825a0b3480d8fe1014a0a8c33087610cf21a8c82682bd02ce) (q (ReplayFast.packedGroup 6 0x13ac25b45019b960d1c1ab835106b6447c8919127098e174c28881e709de0f9c0c181a0864302cc19080350062447c7d985010c6e019c1ad810b224d140692886cf252e0e641ce84cb118a448a190c17700be18dc92886cf0c36140494b42cd91a2017a098c11d011e04c48628eb903860b347d780fd1fc241349d1823b009201bc3a2820b07420e7c04a9111221e184415b82bb0642042c88647458d9e496c31b908b00be019c01a834706a20d6c884910b10464432166d01b016200c482681350cb64b22105c871073a016c8854209841608242fc4131859a05dc08e808f0262025c48e81bf03863a7c7408e911322397407e8e750166012c4b181d503c21d144644963a56e258c9bf4991826a02c4464c8c903aa086c0b386790d9e258e1ce83a1073e3b747738ee509d624c6308855291931a644649275047609740738e7492534b443b2492786420d6c15d806711a322ec31b474985ca46ca2bac2e506250bf60148314829b18dc468863e82630b340bb811d00de023c09881bf03863a7c740804b0af223c43a486cf26563b8c33c93930216075472e821b25c504c61668177023a023c14b8575029a3a044938f850092042c817835b091604c403381e10c7a021433f938e829b15d416682fd10520124025814c8aeb15d4802492782ee00c4964874d0c6e18e4806925125be240402581ab252e07540ec85b503c208bc042828d02661ae406886b1015e093a0a6c74d029a04d47d148fb8b3a17e23b5c487080a05a45a680e8859b046c80a411d814a0154037808f059a408408e8107021a414c7d9876b224d04761cf811d02c244a2166c0a500aa01bc04782cd203621c4083810d209a3ebc886876b826a1daa475c6cf247121c61cf811d02c2443a166c041014a21c480a817700da0b340ea92b726fe0e741b4902c90e30104052805500de023c08d857902ee041c08688f90e81100608d817708010bf62bc811b011e0bf447d8095014a042c4758ee30916249c367867910e205b2493c39f07423b94773861105711d2603788f109164cac36793930cf207540b481e10e9123ee047811b0af20bf4024882891e30e641cf839d1dca3b740b0805b01450bf617e80a51cba04d447842fd82ee23ec72e813501620bf474f804b12061d02492c1690edb1db433e49038d364adc8fa867f26fe04940b4839908c6120c772816108f1232634d92b70cfe4dfc0b3839f0742232247dc06f02ee0104086874100aa23e634d92b723ea19fc9bf88f791ee04d40588169024a118c08e8161091645ca47bc399073e3f040b080a291e3025447582b10576234c0b348ed873e3b9c3088ee491d708ec12e82751ce9234e04a86810cf2234635592dd117523267728ee70576230e30882b28af3046c0bb85750386230c2bc48c585ca12da461c1c3037e05dc748904120ae0294020806d020e18641b48f9720c641a4058803d2729230600d819a8aeb046c0bb857505063cca45dc17724a206ac11d82b09153132c25b8f66905302240e745758aea046c04788a920ae1d34820804b01fa3f3413a823b021641bc46081e1259602541ad88bb00ce20a431b48bb81660d6c033863724c605e436780e9024a0e6445d48c182ee4ae40ea84cb0d324adc972937f00ce0e641a38353068641a245dc469074241c48398611090122ae0259254915315d43a690410096046c0bb808f1f2e02c496480310c6e18e492892df120206ac0ea823b03c20344414c133010a1b3c04a82b907420e7c839861120e11d8e172833e8e8302240ea414d829a078c7d180b1259200c432d46b3920203420a6c177043e07540a68fa28c9f010492a4575823605dc2ba85799e663a440f281d52726192c2bc82119e6618b47cb803700f9083610885f5041915e608390568aeb046c0bb8e91014a1006020808902610bf60bb81e30261079e1728361062d073e0bb81308237023c82581e70c9e3aac86b8d951b220a5c08d8f471052079409b802f01fa01f47ec8643080215d208dc64f1d56071483d8d971b26012c08d81e10436073c7d6819d098a02340a381490bf1073e09a80b1006215e40b381cf0cfa19e430d92e50cba0b5c03080d3068e0bf41ed90e302f7131c18b411ba1ae41ec14b874102363eb407e8fd902f615d608590ee82f736546c884010ed1046e83d874121ae36546c880b10aea43bc08285d31fb21d8c454926302f24b7c367933101d2046c09281d50b6e0c8c23483cf051205ec20a87050d6522a686b8763068e00c405886590cf2034c0b483db0906111a453c70b08a11d8e01880610c6e18f4931867f0ec6059c15d82808aeb02c402588a725be07540b788a9068e0d642ba48a9806202c403086391202068406984c707ba438a453c0310c6e196433c806101a610a40b447418096435c6cb8d951b22364c14b8133026a3eb407e8fd90166042c87784010c6e229c001803503aa438c34c92b7098e49d49bf81a101d20e6401280290302101c07090e707da0d843a048a786b60182200d26308024cc2327c64f21ad228603e800303a9193e32781071051227e05986470c9249d433f80e702ce21ce11d887185760ac2414cf4703ca04dc7d680b1006e01f4323876d8cba03423b0c70b08c61142327c06f014a193a0f3d04b011e1db475581e71e8e079409b802f00fa191c972805e83cf) (ReplayFast.packedGroup 6 0x112c1908c43188e3b5474882870a2a18a409681d9017207ac0b4869b256e47d49bf87650ec2049a190c1f108c642a434786450a823fa40598fb7226600dc086832122c2498c074840722ba0d8c1ca915888c705dc3a393970bf9112e03b8177026e18b4748905b050e076434c9275054603ec7e64393823a05dc1c9844b1daa391c7488287272e01bc09681d91cea05a434d92b700ae47d49bf81270732118c772815f0145112e08e8177089604743a681772266416c020810d22c21d0434d867f0ecd1d360bb8515272e02c42fec5fd1eea041c7f3444b9ebe14549cb80b11e1e03ec7804393823a05dc1c98ed51c8e0a1c03781d90d324adc93a937f05460e6473a80570146057c1cf8ee4872705dc1c981330c9d0e4e7af862d050e03ec0ec844b1e1d075e099930b010a3a4402481351cb9047680a90c5023a3aac0eb8f4720960e4c01781f120f61d3403086370c7a1b3c3b7c67f13291d361a3835706a2438c873838780a60e1a0ebd0c50112029c0eb874d09a641ea3a6c17321ae0b24454822c83af2324862901521be1dbc80a90c52096437c464811d1d560a1c09681690e9a18dc04480a703ae01847d6804911a2188c83d48d182e6076495b83c126fd075e05881d70a29232604480a7202a431409992bd20f605cc82581351f5a012404288a983c2156487983a125e921ce007925490530e84367482382c20ac23b8c74d0c6e017c3b7c001000614523a6c28702f24b7c9a2800703b11d2e02492548ceb029c269c04b0c45075e0b78173034a41ea08ed0150112047482590d71e8e04dc05490c503ae437c164822d03c2041c08681011f5a43bc7ec80b1006e1dac03e90f102c2227a0ebc1d7020e3eb20ebc13901620a1c3a3812302de05cc33a907b2726011426981d682430a4c29b8214823b022480a90c52096435c08e812121bd188e10192ca8c3305848cf457982ce21cc998450185b20cc2090c2c9015208b40f0806f26be041c086907b02e602a402a88f903a904761438041020e3eb40588135024205bc0b9907b0406066a044c11d0112445a234c0bb01f11006265833e87a7121c0b441e7a58a19ea044c11d0112440a098c02f026e18ba08dc3b5096d023e1da834281130474811811b02ee02240f281d527261a6c33f8579026e05a41df932a81130474811811d1eb215e408d811d011e02240988eca829b4b9c0b44131826201240e1874d21420f4c04a8927229a053402f8067006a0d4489e9145098e0fcc0f343d3826201240e1882886530b94141c3b5236504c66f28de907a63ed2044c041014a0474044813100da03ec7f3810906d245348d8914482630104052811d026200f4036836f2279022608e840106520104052811b023a022414144018082029408d8177023a100409881bf016201b4850861906d244f49ca9144865303ec7f3428382ee075495b937f07321a6493a80b301d2188c19482d7228a0da48d941319f6a04760478297023a04c4866902121f237246e68f5102ee414c09b81f1212e0a0c761802f039e07840f584691f660674263810b223e449c1ac833d00c111a60bb8137039e07ac0178dcd1b920a5c05883210c361b3c16b8399067a01841a3831f0a010cf631e867f059b463c0b34283820e3d448109053026e3ecc01b80b10642498c0bc86cf024a0a0c07481011fc90a0e1cc8469225205842408611074244aa0f8c1e90ee1073e017876e82630474047811b0262073c80d8f2102ee07940ea869925ca07c474081c3005e017a0f8d01b1e4205dc19e813b006e0b320e7c283039e3d2c01781371b6236cc0e1862f00be18dc31c8179258a240403e81f10bca1af41978faf01fa3f8405993a322f2048a197c0b101a1073e0bb81cf005e23420e7c1c31906321c1e98f0101fa3c3c059874d1e7a0cbc01a8f63098e06740f081ce865f05dc02f863724c64944367861b01d24a5c1cc82d7065e22a2141c2831d721d2c1418f4b1d72208c01b81071f5d208e05982831e9604dc75c8107021a3ebc411910c841701ac245820b11d50a0e0bb8283037e232449289911336234a492c177037e232449289631337079409b81d50d364adc33f937f132b0efc0b449639e7a041c780803d1ec618641b78097021a3dac8d887491ecd23264688e471e7a234c05988c90716025c0868f6b0916258c083862d02d1258e33e867924ea188c36780e905ae0ca48d98f6691930dbc1b48f63272a3d9a141c1771192258c14189919c8e39d401b80fd1cb90a0e0838283006e234a4b1c8c902ee234472388d382023c3a464c1771192234c492c0b31c8e079409b890303a9234e08381770c5a24941418037007a3cf47b1810d1ed6122c8d881691ece0d8c469838a85070a0c780492583c61dc401d8f00919305dc4688e47020e2322468c1370599232605981770c5a0b34780810d1ed6208e2458924859b07943b74131a00a15e4826411ba02a046c862411d811e04743438131219a408487c8ec3059a414a280d1b322450c8632c80d0859b0c847f2815d01fa3ecc0188135059a070484b804b0a02018431e81050cfe1d9c89342cd80620d1415d82cc864305dc05983210382425c0258501104600d488f84c7033a06840f0802903aa4adc9bf8399073a448c438c3612365208e03086370d9e186c1cc839d07420b5c891912b0e8b))) (q (ReplayFast.packedGroup 6 0x4d7c8068ca30c6e1b3c45d839f02c240c2096c177025a04c40e081d71eb24284017821f012e415c09b8395039e44f40f08053098e067c0148275254a4b940308347062909d61d0839d22a245142758361067d087e10f932b279e4e4c33f81d503c208b415d9057026e059a10fc559074245420ebc21f012a0b8c0eb8275005e04dc1de80610ede18f2171c2c926564a9436b927505be0ac415a823b0bf64cc42a385591fe509d61d0855920e5087e164822d03c2075434c92b725ca4dfc0eb802f03e30ef403041d78ab20e847b74131825a05dc0eb81d503e2076414b85df04323d6482b813103d637948c741f182ee075c0ea81e105920b7c116809511760ac431b823b00be09d40178f0e825b07c431e867f043e070409682bb0592428482b935d2579087e0f8863702ee4b7c0ea81e1043e415c18f82e31f690c7e053803a843f07c431b817725be07540f080a7059208b20f8c0a7194604b416484d3214104b6053817726be08b40f0855903aa04b485e40b9801a02e4044811d03e2087c81342cd868e0d441ab902d070e40aa10fd0051e4200bc0bb821f00c218dc31e92df0d9e19fc0ea807b1329087e10f902303824034166817701fa3f1c121831f03aa07840ce84c72056042c1ac902e863f0d1c0bb8699256e49d4976937f01da06c41cc832309960d0c81642cda00a408c790802f1f0a04ec1668fc7063e05a42458105205d0c7e33c83bd0d9d0b361a38177048602bc07386630cd246b430f8907279e0b5c18f81b107321004816421f9e4200bc0bb81d71526017c0ec8fc70c6e494490a829920464014317813b059907c60539027200a07c48118a931f8e05dc10f83250c6e18f492892df0cfe48549fb81d8864b017c01882cd81fa3e1210fc0a702664af4806821f03c2022a108c2cb0bf107c60e084d3201902e6006811d011202e405382111ebe416c09b839522b205dc0e781e103e22094854424786b60184093c6410dc60f1205cc00d023a02e40e081770112049c12390a91ebe00bc82d8137039e07840f5819d098e4564166867d25ca0d5c03042cd9bfa37ec10c82cc8643156c2fc42478112047400680b90382049c108c177050e076434c869b256e4b9493a91f50cfe4dfc1518321064a08449a2800100c203f41239056842303f41088f58864b3c3c7e6802f026e05a41e08060864318b49a28001016201847cb8247878605a2093c12702ee0a1c0ec86990d364adc97291f50cfe4dfc1909345000202c403083250092188c1239040864b091c7cb432182664af482081350e963e8a05cc11d001a05dc05c81d703b20a1c7af802f00be18dc31e86cf0cfe416c09b899483af1a6495b92e525da4dfc02f8067252e0e6401a802f068e0c942658f630ec63d9a05cc089023a00340eb80b920b60b8c01d8fb685c702c401881350cb6017a0ebc177050e1dc40ec81330d324adc95e92e525da4dfc651805f00ce4a5c1cc8035068e0c9426590af0ec642ca093c4d3215102e60f08203043e42a201dc0492595003608e8089001a00ec74080a900aa05dc05c822d03c2075495b937f07320e7c8188161024e3e1480280a300de3c840a5813b0f4102e61649022807700ec04a80a903ae02e415882b504764cc48d693cf074223b205cc2c91d9500ee01d80b903af39d416f8eca825b4adc1d0937e81733b2c0598177059204b47238e91026e02e2096c2c9016605dc748812d0173240c05c412d80de05dc0eb81e103aa4adc478937e817302e4116403b807601dc096815d02020b8c07d814b00aa05dc82b83210cf2059c15d822d03c207543d092b701460e649bf43218d9e0e643d080a285c70404108412d82ee04b410881f105c605847f380b321421a3c82b8321229a1dac8a7432186ce453c8a283a924590bfe931923885c705dc096821103e201541718fe7002200840bb90a120ae066c0f081d50d321a6c93a867f0af10b8e0bb80a307321b3c9bf8679256e07540f082ff045a46447e64211826e415a096c0770592041c116862d03c2075434d92b7272619fc9bf864b132a084201dc12d00763d6416fc15d05920974158403b82ba01540bb806f0202028c1cc905700764cac9e78133272619fc0b393ad03a904b60bb812d1e1e3d64164822d03c2075434c9275266208ec083862d05be208c7b6412d825a0b8c7f3804100de01540bb82ff02c2453c16f874085ff028c1cc92a524ea4cc411d82ff20ad0b8e09681770266075c01d81e102c2075434c927505c63f9a17fc0a3246a0ac2171c0b301d2415c8a78405026a45340848fb4825b01bc02a81770592041c116810d03c2075434d92b70c9e47d433f937f02660e640518161025a0b7c7e683d31fe10b7e34d91f501660b7c092412d80de015447b9070817307840ea403b80aa01bc98580a303c20e6497a400d823a05dc044800d0152029c7408ed51d22391c1438137025a07640b492b7077e4dfa006c11d011202e48138e81089600ec79090051a3a346c0bb8243024e3e1401b813b03b602bc3318669235a00349628901256e241c9e788a101a606c40f582ff079a128c19582e30d8100ee225803b201a0104311403b84860e4c099832103b600ec05786b30cc50e4e0bb930b03c2075434c92750726112e3008fc68727090c0ed83219f0a049e0839022817304740bb80890726) (q (ReplayFast.packedGroup 6 0x1bc0388ab312750b2e0e8827f101a1ffc01081b503c200441658afb1572067c398881f0f8a1e8454581a909fa2242165c7ff03a226420d3c1c1037e3aca03ccaab04fe20343ff81e115a60044010819b0596200c4468021036a01d40378073133614d440487ad15b6422c79b90751fa21e2c3c0837906fa01e405981a7247926fe5688adb0f1522360e8880890070b2c40181d103c201bc008802100e2266c29a87a10f8a067c4df888c900701d4037807300e23c541c8901a859701bc039807105962bd44018abf15f701bc03881e903c63c5a401c8030f112bd6165878903c20044010819b1572200e08f87fa8f5b1eb40c8880295e7127c25a4a4780e6291c579813702723e32579ca4700de01cc77a81351e512b6e03780731e6e04dc81c499b8bf2266c3c487fb00de01c408f8c63192e04ec67d4ad3813201d42f082b9023126fe03d81911e2126464df87a08fff0a440378071132a052c06680dd0fe7177c2cb87ff0fe61fec299899095a342147e8824320e92b261bf845095870f2c1f04abf9e2a07b480b4ab980de01cc0388f11201207948054ab5802200840cd4ab39516090c7b98fc302763c22555c099003e03e2271c4e30b292a2e03780711ff23de409d8f1295070c9410a4a798a6e084a35dc7150d7529c636087090965291e037807300e23c547fd813b1ef5273e43e829f1031273610a89c3802200840d049bf823e21d24a6c5df0d8524ee0378071127625324dcc5ab137124ee49d8f9102723cb24dec6b70d5d25364a68ffe9373093c2e486330ebd268e296881e9337007c00885a101c12656037807108b205424c8c42b079617f62fe86be8c5b18b41ef49638bee0b524a6cf7f02763c6a49dc135026e3bea49ac1391e69249e0c281b6924b2534182893a831b14b40e8876525a20a2a0c5c18b031a1652481c0b3035d23e647c84850916419a47cd16d0912419247bc159025523c62d6860691db0edc1a148d3a5f61d4a468d1850b9512ee24f84ba90870c24181884285c70e441c68efc84a70b8c198424b849615a412948c9815e02cc77648bb818e47e2454c0531143131c0d0482980a600aa412c097036e0054036477182ae030407c4677875e19da3b7d27701d91db60ac82b08ed3029c9654763853e45f48c091ce8ec306a48684759893a12d23a6c3c9083a0f823a3c6f50e3d1b961e486e48e83127490f46e5883a18241f086fb0ef11ace22c84928d4f115c2fc469b88ae0fda33bc2ed067d04f633b813c8d331c6c39c465b8a6a17e2325c59d06370a4c29b85f886230c4400b831a8c8b16242fc4643809a0b9c189462d8dfe1b2a2b7c6f90e4212cc2b783de8c531b0438a85248c471bfc300c75d0b9117f637d83e08af316942e445578eaa17222a0d357058113de21d849089eb03741fc44d38842112a251c10b029d118e113855c88974d342e444338d3a478c38744018026066a1e6c2e506be46ca1dfc4dd0e261a9a1c9c04d24a90a9e14382a6870f013c0d0433d866624d4031432f806e0cac0ed92630c850cae09d807c864b167c0d0431f88b20552178c035069a0ccc171c93500c10b36220849683cf01f40f38168854702a4150c047232d09d61b8806c843f02bc20380e908661b94335420b809a4b2a0f8c5570bf1075e1cf839d22dd073e27a84f70b2906ae10285f88327116c2fc412d8b82184a092c2f105de165208ec287054102e61219223054502261748312801b0474044800d017204b4092910282f3153c309413187961142092d01b059204940e0908b26be3d2c01781311f5e013c0d583952212131c0ce81a103c200a4999834706b60c5c1f9910c826304940e0908b05924d7c7a5901b02720e5488484c7039e07840ce4125852e406c6d88db3043204c40928f4b005e017c31c92c5035601f4299833d209904967d780fd1fc202cc16480a726be012484581710066328c3ac86370c7218f411d926302f21a1433f80e9032604941588161221e41342308168832704cc04281e1032504c6018805f0c72240480d80b101a204d4826412d801a440c006901b220e047405c8089025a070484586751e9604c40eb82a301fa3f820ebc02f235a18f40f893ce835704dc8264131a11619d47a5901b1f5e02c409c8131054606ac7f041cf805e4ccc03e83bd256506ae80d908b0cea3d2c7d78139209a06ac0b4848b020a44320d5c139016200bc3b64131805e198c8d692c5120218f403e80d300c20784181819d098e4422096d01b220e2a4c7f081311e9600bc0d5812d00be18e4480832e835704e40964131a20e406c5498fe1026204b20d2c171194624140d5413195263f8409880b10062017c31b817924a2048c0e78299035605bc0b881a52115073e1a2904c8263413409a812d81fa3eba05cc00d2036022475c80b9220602a41648101020e04b41168fe11f5e3d2c0f080b3006e04e4826807d0c8e190c324889f24ea05e433f816101d204940b48461221d04b60838faf0152413409a806f008201b4086820b221902e60068eb9023a441c881901b020e3ebc0808fe1021a4134151910d026a498c3b4400d823a022400680b9025a04c4790802f039e070480682cd00c218dc2ac88292065073e017805f0c6e408c0bb92df03aa0784164922b117504c609681310382403481182c926bd04c609690230592) (ReplayFast.packedGroup 6 0x142440e850f0f823b7a40ec7bd00b60164007801b0342207428787b307820d4470890e890a70f241ef481d80b642d41a8881c904f016c02c800f003620fc413835121d214240e081a12169209e02c80551d5a140c413483f8a1e1fba415c7eb00b6016402a800f00363ba487a917106a220740e087e3217d1fae41591dd0a1e20fc02d8055003a003c28487eb069e0d6c1aa83151dad213e284831685e30b64178483f8a1e20fa422c05b00b201547548841a0f20714865483f907a016c02c883f0916412402c80571076101c7e4483d80b6016402a834f06b63aa2415c7bd103a108c3dc48278fca06a4402481f837e070476247c18a061ecc19387c08fd7204c28187ea9037206c44081a90f79207628787b29033016c02b80551dd239e42038ee0902f027c04e83750b7211fa408c29d0e560afc3bfc6cd0efd200e2fc87ff88b60c4a3f9c1c3038242423f5c1a9108d1f9e007801b03411f8e28481a08fb7016402b82ab04d91f662f88a828faf18f436c835126c20cc2315c62b03591f4e16c834b06611f460b881ac8f9f0edc19f47cd89e618d23dfc2e724811eee2e086148f6b113409447b181260244173805100551ebe052806c8f5b135c3d3c51d0e2b069c2a245418a82173a388c7150e211e8602b805502211e7e02c81b70042028a3cec7550e4212ca3ccc54b0b7e184a35ec52f0d791e4e183878f893e12ca3c5c45909291e262e082ab0ba91af618284b28d3b148490d8604807717d42f981510076053a1bdc01306f510e614e82c086fb450c767834d22950b2e28c8078813710fc1ba407980f2026c3e888111556004401081b50f620df40d4882b09fa209c0cf81911fa601d4850882b10220264121909b057217ec2a582cb21490df63e8807500de0044039802121863d0c86b81e920ee067c2638379871a434a0a9c701082d026e03c87e70d3a054c1bc844306ea1f6c04d80990b7616e43ec855305721f8c29e829f22710de603c837d013201cc1bc87a103a2110c1ba85b905721e9c14f90fc86f301e404d809900e20de408f844306ea16e4240902508720744433846b113110e6039807120310de603c8aab06f21af40e8887486f30de421c919d139d0de614b878f06fa008c00f83d906f11af604c807321fa0ae42dc81ea82a71a741be815300f21f7c3d2807b0d7a074444b46bd80de01cc7a4469d82a601e403a80730d7a1f7c43c869d112d1a5e2df86968d7b1af442f850f078620f23c2c391071a3c2a35ec6bd052201e404d80990f0a16e423c86130ab20b523c2c29100f2026415c82ce8d7b1f9c03c809b013201c423c86bd0b720ae43c29025226e0a7c4e7811f0f4d1e163c2886f08ce21f23c2c46108d622221bcc01f00220b3c16983790bee038421f811505460fda35ec07906ea10fc03c809b013211e403886bd0f26214c3c5884e8d7b01e43c2850f06ea106c1e486bd0f111e3e01081b48f0b026c04c847900e21f5c3c287d30f17047c23090248f1321042cd85df0a660c0c31646bd80de008c008802106260f0c3c7807b0a1221140cf87b50612064479c41eb88860dd20a9c0790f9a054c3c481eb0f16206408f806f00e201ec78c41eb955601e43e681530f121e643fd859700de01cc0108071023e08bc2ef90191e323f140f585e50d7a0a3412181b520251e663cc807900ea01cc34e87a08f2f1bfc1ef478986fa01d4039886f11061a760e8837f2205054e3e6806f00e21a743c487970522054a3cbc7cd0d3a1e642cb85df0f3a1d9438587a10f2e0dfc8bb479d8a5a1e823c4c4830f1201bc038814b019a1fca34ec7cd0b2e177c3ce89a30eca1c2c40c811f0d3a205a3cecaab00f21f342d585970bbe01d403980710a661b0c3aa85c9084a219c0e890191fbe440c1cd89028d633e3c7be81371df101e613f880d00f21ac428c87cf0b56177c2cb934f0a561f6a3c0c06f002201cc01081a104290de6523893b050e0de235cc06f00e6084c106853913851ac603c87d10a330a3c0378073044e29e203cc0790fd5054e22d80dd02a50df6148899485970e9c91341a78dae4caa09ecf89026e3bc203cc27f101a2aac037807300e21ffc09e8079034e1e043dd811f00f63c520d3c02103c200440cd81a7004206d4048801100e641d41be908103860b2c74a437d80e201cc8048021036a0b244df41a7804206d403a806f00e60df428c81a7218a0e447a041a780de01cc0e081a71cda38fc1648eb71d0e090c09b878a8a33041c523878886fb0244008807300e240440e08e7d0597142c0364079827a01e413f880d0ffe00840f08011033e0b2c1be85190f390df60f080210022067c1be87810a331eb4039807115b640221bec53100e601d42f9807103224024845908f1322146425a87290d4207d410c855c859707840108011033e04f4555827f101a1ffc2cb809900e614ec165837d0d621cf415c888f03224212358c1e1004200440cf81b500e601c43588191201241d456d878b0a9606a43cf46b1903a16ac117828b0d721ac412681a90a96222a1bec1e1004200440cf82970f5a00840da807300e226fc80442cb83c20084008819f036a177c03987af0f7e08bc29882cb05160a5c3d68ad08597165c494413d955609fc40687ff004206d40e882cb0592177c2cb881f0f4226441bc80cd0a6601ec09e85e486f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc02d801d001e1564189915722d6090c1d0926e8fff016c02a8673068e016400e800f1b1a1ffc870487380b601543398057003a003c6748feb0fff1ffc190462f8062016c99781670c5e090c33e81c122ae197485380d307b605ea102c705070e033402b805502221edc2418205073e23aa382c387027604cc02d809300ae003c38292551e191c1609983870276016c0498059001e1c1492a8f448e0b0e1c0998019077a0d5c382835b0276080402d80550ce60d1c4398f6118fe3da444183211e9e070c54988f71eb91c16099805b0126003c5554201877a0e1c02d83470126003c2fb820109321c144cd813306ae222c555d255111d266e1de8387040217dc24c849508be081424180311556266a559c67f02d12aae148829301262aaa445c05b003a003c4df87571ec11c162fb8201092a117c24c8387019a027400c8077027608148fc814a8c030a6c4d14205883610ec22187910f2a1e8c1e485a9082a1c143004201957e08041c380cd00b608140a5888f0f6f0f0c3cd42058bee17c42fa83bd00b6015433987b707861ef44228211040908061de805b00b226fc5598f45078608044458f4e8403016402d8f450bee17c42fa80550ce6024c10887bd045a07041008f3a957f0e1c42fc0cd10bd2ace1c3813b077a00c41e1809303ce1e6c4cd81e105222aae1168857108926fe04e8019028604aa102c093040921164df805b108a23060e0909490af003c46043c18126084411643bd80aa016c02b8e73070e0ef474780af01d249d433e83c302d204cc02a805b00ae39cc05780e924ea19f404e8019035e0f040b4812b026a39fa421c1770c3d10462fd82b6877b015402d834708220ef476f83551dae126400e800f08ae0c4a1dec387082210ec1de47b7801e006c104819a877b015402d80571ce602bc02c8ea9068e007400783131dae210c27e83bd0606215c3db81a924dd21fe02b81109037163c1fe441180aa016c76480571ce62aac76f85d300aa016c1c380571ce62aac7478ab309120e7c20880af00b23aa444286e1060a21fc27e881b157308ec9374ab380b6015404f809d08f23b82370c5c90dc20d72555c4050846109c3dc88849517016c02a88939d1a0d2474743e38692390a1c3c89307c6016c02a83871d92209e1a48ec6870f0e1c1f1810b104d2a0e02b8055069239c2421c347108529e622f809f013a015c02a801d0032197c92091f9081e02dc42d499b829a017a449c35706a20f8c1c3805b2276042c7dc43e3870e0d1c00e800f06260fcc4cd83e300ae015421d83511c92224c72641ab812608440d5822c93370f8c4cd805b00aa396c1cf80591f560d1c00e800f062a131c7088fa09337266c0858386948f027400c91f893370d1c00e800f06260e1c1f9885e9107007400783ef062520f619390e8898716a42e4438787c6117c02d801b0986125c4cd8883107a0d6c835835709120e1c8b3499b88be125c1a783511335273e22f84928987016c261835106b63efa261c05b00aa130c72d49af86ae38224cdc05700aa3a4c73b88938912103c42e488380b6015c02a8e8f1dbe122c739840510b90f8e4d7835107c6224c44189af06b6016c1a383571336459a0d2c1c1034926fe10c81c3108926be441889307c60d1c02d8055135e3b7c1aa899b1dad26be02a8347069e0d244cd8ed89347234c99e499b8932007400783f50625220e1f188931336220c085843b069201547638347127521564d7866c810f021c343484390860c1442a48839336220c1f1499b91260f8c1a3805b021610ec49d881693230d44830493b803a003c189489387861ff23eac2930fa9220e02d805502163b221c3c3871106224a41ec05b00b220f4874489386b642d21f1c3c3068e016c02c8055003a003c1f18fab1cb6209c4498315098e220c7d0489387c6016c02a8e5b06b63efc413834710c5222e0e187bc910707043de43e386a20f8a431c01d001e1d5e21d831289870d3c72f43e380aa01647288e6100ae39246088e550caa0d1c02d801d001e044420d893b091e110c21d8827073a0d2418b817b098612fc72785f902e2218c73184d707c613ec2df85c31106395c121875690c7015402b8111104e10ec1a3801d001e0c5c1a4839d0886106c7248863064e13f41f148638a76015402c8e5100ae392460788691116395c39e861110d90f8e449885710c6102c209862307c524ee02a8e61013e027423c451582ee1452494c49f0a5212d2370c6e10eb922663d18165106d224624e84b2870f131c1c3417b803a003c0bd47e7898e1f9a439c09310e5223e447900302723cc2447c13b026a3c7a32dc59f0cb522362d28604840b0814116488b84861dba444c0e1021d220e04e82c5056d21f692a886690eb219c7268e35026e392a433c8671c7604e473d4867827604d471c47b98f72213e2e9883f907e10fc1a3805b00aa0074007884f10ce3b22427c34700aa007400783510692213a19ec3470ba6016c02a801d001e10fc42e85030a12220418b83270017205c76440038016000c19e486f851e089c16a486786a20d5c28483172275217e02b8055021d213e4278ec6904f016c413882b86a20d5c7dc482780b6015440ece5b0692396240bc35106ae44ea261c01d001e130c18b47eb83421f0629c85f88f731fac02d80551056205c13e88270f72) (ReplayFast.packedGroup 6 0xc243164c6d88520c1c1ef4c6994b631961e18a2698c714f42d6860498c30f2c316456f861215ba5d4c46b175130e661c86fd07bd315658b92cc975f10845d74c518a5e1b0a4cec52d1339313600a81b49893128452a4723894214f43914c47884210b45ae462d8b3618b2621ca6f0a7a299a604cc0914293106932898a987b16e43094c1f85ea307a61cc7090f1d30d6309853b0a4130c62d385ca985b012c0464afb8bb61bae2cb934e8c5314ac2ed859715f512ee184852b0b361b2c35f86290dd61c6c1cb81e90975307e60f924085eb00a400b82f4983f025c60f4c29894214f42904c23893e176c53849c98a5e14cc4e44c1f845a2c5a1f1c533157d0bd617a82e707c5306e264850b0625204e069881285d705941754c1786120cf2609ca59181f0f0c51247b78f6e2cc2606c4211475302629e8a0e980f0b9c8d3924086470c242978322980717042ea4c018612214a179c2f324812ffe2ed852b0d852ff648d8921123a14f44784bfb8502043a5fcc5db093e14a425ad1a509692e8e2128ba297ef16bc23587428e331c642464bf58e721c6c3c74bf38b2e16645304bf181a6212a480c5a912012fbe2d8829d0c0d2fae310855c97ab1bfc3934aff95fe1de25e8c157018204aa5e5c5d915f52eae2108a40974f1d542e74b818ba63a2a5b3c46508ce2e025a6c425085e2d3a59cc56f0ea92cce00b81a0962f0ecc2ae446988d20452588c01b03bd234e46985c88e470c9c26d45258e461ce42924b0d82fe1322583c5a914892c1618391c28c47188c1ef4b018dfe1d748f34affa65a4cf257ec5970b3628d257dc6c30eaa4cf257ac0d30fdd2b6e2dc85d495a702f40704ad1960e14f45864a7994f212142458d4a8c53176c294849f0c512afe2ec85a508952aae9a685ce951729842948a6a93ff177c2ed89fe950710ac20e8a4294f3351c2448e2a937f0a046f6499b885210ac512493b8bb224d62ed8a6c9203109422547638b621d8a3ecc5ed0fb112ee29484ba8f2714a43c9432b806e0caa47bc3a727f9233601793328e7b165c39e4857830e215a3ffc0530ffd230614e872a8e77029439d45ff815217fa452c0a71be91a2e09780272462028492081590231197e04e805500b619cc04f85e114f2120434540c982b60322273c4e70cbd1ebe02087ae9117135c0014883876a0f32440c0dd07f921ce15587ba90c70644298875890bb009400981a090af095c0dc485182fa06e2315d20900c111a62348116843b078c10e4003800618aa23ec3b902c2184423e484d809e038225dc30909750ef61de8935200d21162d985a90b5e2faa064c0c923f121061ad848b0789193e052864e8fff07e4263817f033d19662d286588f9f13ac3e747e79082070c46047d585fe4cc2096c2b5025a0ac23dec89d114a064445c431b88b20c6a3dbc7b7165210845a147b7883a1094595479d82ba0ada3cdc291059d197e2c1857b0b12163c1e0d1ef036d0e1e0268084867b14bc25943238b4e12743ce85ca86430c84428842510990c86215842110b906ae26b81ac81a70cf4069835100aa0c8c02b8c150356211432f80d3068e1ffc44183c3064239bc02a805700b239ac1a3801d001e0c542638e69037e1ef20d5c32301a606ac17c834d150506ae422805700aa0c8c06983511cce39c402a832300ae2afc1c383c30fce39a40d58e6f078238dc4df817b1cca0a4c09a879a87830f0c1c3813b03da1f543db41ab8bee17c42fa805700aa197c0d583c11c6e0a4c09d879a80fb04ec03e4845868e034c19188630fff0d44541475787960f7a323c7550796191a32cd1fd0c090c8e19e8323068e007400787570cb11c168f085ce8cb3034c1918347003a003c1e1885d064e220427e831487c7066c264432381a6196402a8a8b070e024c00783c3064605a4099813b24aa0f8a191c0af0cfa19e493a86cf064603a2208c5490592104232cc35101a5191e37c83de8c5f1fd41938804877b04ec09a8f22867b0e1c06687a085f716142c98276840f1a242fc4205a2aa453c28e91048403103c074407d83da01f2077c307083e459a069c3bd070e016c02c80ef20aa4124100905101a605ec1038203207e0704049800f24aa016c69f80550ce606ac22c83c30f7905ee049800f2595034e02d80571f9602bc02c904900620d1c00e800f1e6208140bd864700fa078442b903f194605c431c861f12020bec069906107b60c4a0bdc20500b6015c7e580af00b24124018834725ca197465180d3207e0f6c0bd835720c1081602d809d003204cc19e4201870e016c07783bd013a00641008133040a0cf6095888e840b0e1c1de80ef00b60804099805920924b2431f86ab0386024c00789690109080602d80571f9602bc02c9049259218e44808031068e034c1ed893b06064182077c70501de0ef41c38031068e016c02c805706ae0f0c0b4867d25ca197402f8845040a4b247eb820121c1081602d8057223a3f8c100c17b015e0f6c06940ef957e0f0c1de835b06ae08143828201070e00c41a3805b003a003c43980af01de0b240b4867d0cba49d406981db07b608ec189828122ce110c19e40ef840208141de83570ffe0e1c1a38873015e1c1401880cd00b618bc15d888b07b6116c06981550cb203bc9af92630c7a233465190a691170d1c1c383bd06ae080410287ff10e6)) (q (ReplayFast.packedGroup 6 0x23b42ae4c43988629aa5c1ccf908ca14f45254b2997062ca439e4b838e7a196414d846513ed191e52d8da30c8e2e0a551ca95153610ac5514dab92860f0c4b645cd89fa1732597c29b14e52a46018806094ff2cbc14d8ae08eaf28dc3ab8a50910f29fc54847f3910e3a643f9907696572cac14d8aee856b4b2c04a82b49b372f141374b1998121572584ca0103a229aa4cbcaff15a22c223b4cbed03a22c622e6c04d0b9a1da44cb4d91888e045a67ec43b093118063008658889733f42254bc5846a2f125d6c0591b21267e5d685f8932f14d46cd855c8c03267c30089969b3f057c08a4997932e14f44cc499f933e26826cdc5cd009a31969658c09812e154a443c8871b35173626385cc978b08dc0154bada3e20462597cb2f163d2e0e1e18b7e8b9b1c3c2e64b67836e021c2fc4b4396ce2e0a408d0d9214607047664803a29a43648a38ecd22a6135c35445cd852614d42cf880308b603742fc81190b9a053a401c2930a6a30241078219009a200c3d7859f062600a40db80871b1e17e40a4804d062600a40db82e5003a02043d7806f1022117c1dd80a3088e36aa408c2f9175a204411d8447133611dc85f90f5034a3ba2408c81116462a445a1481194fe20446ca4bad96e62f12568c65913460a6c5d68ad0981307f4026880315b314d42ae4a918cb2268c548829f15b12a46548853d151d2b6656c853d15ad2c266048a1094ff4cf44d1875305360a748bf8a7f18c629f2568cad116112eb62ec85a513460a6c64d83c30a562ba2443c1c5037e3a8a401c2930a6a200c2ac820e900714d42cf855303be02841d98029056a0464401487b910e21ec230886c81b3116c8bd802b01b20fe25a1cc6516852dce6cf8b73175936ae08b8da98502369e07a81109b4b36945774b4194b2293c2328b409b4b0c0c5754da3946e0c0c51346478b9e29443238a36978b2f142e78d3796fe0f0c5f14bc58eaa1be45e2875716b20f0c5c94bc59a6e2f12594c29b13f12b86570846b15bd29de14d829d14ed2c8e5948b23165610a45a14b29965210b42158b1e9b3f2dfc5ce842917c52dce216842b16e52e2e527846b14852e0e5c1846b1715366e86487f31d792cc65978b30959b08e41744a87959a0a7c5434a81853a0a6c5404d9788fa057c1364b0b96160f0c5754d9595460f0c55e4c6587862c8a5a0cb4118ca2bfc6074b4194b2196452d4b3787862da2598cb1f166e2d04598846b064e4522505ca0b0786280a5efc96d03522f7a6c8c057013a0ad41364bbb8b964cf464f49d78b4e2eea269c59709a5242e87b90c92226407c14389fd121606a44eb4d8f88b217e257fcaff1119361e04082129afb05744d8c447022108961498081044a084a4d3c00f003a015402d831906e526964d2842d0842269a4d2c9b1084e2692593cb1b084e2c9a6bcce7106a23faa6bbc9ff089535ce2d68bb89adb116424c4d69a11a42ec28e90c09acb127c2904d619d42070c83e4d5d821612626acc4590efb110c24c46058b5e1df43024c87888647a2388c3cb190d115638884549203165c4804d55a3920b526a9c3a1279d337e2ed8cde8efb1df420b48d38b4a234a6a7c5290b322afa6a6c4671345054e0a9875295e714a45794433884a10ca6a5c5310a5227425facbf51a6535264ff842b1a9131c62ed852918e126d6298852913692bce2e4918515e535262cc844a914f229c38f44bb8bb612ea6a2cadb1a5611e26a0c075277134fe2ad82d49a77107460044bb86fe12ea69bc3c316d52cbe2328b2e933f14f44cf4d33893e148a698c5dd0bb62f1a696c1a909b934ae8e683b915b5349e3888520987310a461c49c98a562722692c125096d2fe62cc8bf8886716a42194d238b2e2afa385c3b12599114e38584529a3f009401483d89a3b086c4084d1b8bb2176c5f64d198606470a68bc5db0d8530d622f8c349a27333455f4d0f8a6614ac4da4d0b8a5614cc4c34d0986063182682c01500520c4a5e0c5dd0bb62f02680c5670c5933362958ccc938b14ac29989c48c4715cc2b48622975b2e4c2178b5896532eb45944c4784360afa5d6c42f16352e462e08280969b0f24316499b9722266c5a68d0097232e446238bac97232e0c5c8842716a52eb65b8841f175934065c3842316ad33f62d285ab0b4e2b1a67cca6d08ca293267ac3b1076630f2678c5a913bd33b66768a5108c22912676c46708ca28e2675c5971555339e242848b20bd338e82e848922c5337e3b2870b08a9274e295853313a5331622d8cc499b710942178b6299b314ac29989d099ab116c06e843d07fd334606e8154999b14cc4e04b2f88ce2cba664c1830335331621f8cb898c31774630470f85ce0e22381c4150e061c3a660c5d90b4a32f629786ea997303741ff4cb5879e114259dcab716760a745eb44ab89561652658c0a70ab932ae23584651759329e2328a0a9103116c4404c9f8b4e16a45dd4c9b8b2e112a64cc45709ed325e8c285c8992b014418a499d8a522672648c43d07f10bd629a82f4991f0a748c74c298436463a478c53d1852486c4784b0d961a0772231c535259a0e241d9846305e9322629b846291a314a4468878e990f0f3c5c34c838a621b0a61cc3071871320618387930f2f1e5c3934c7b87922e9260fc535183d31e60da84fa98eb0f0c5114b0d89522c32639c52f18e3) (q (ReplayFast.packedGroup 6 0x1a8e2cb86898a662f2a1d2c53507491a0615a855c8ccb199487d8f5303d24262332c66503c607b47a646659e7e0794846464585360a321e3c66f02320f1c3324643812208b22e6d37302a115a60e8828a8483165c5b985cd0c85063622d814308b213f43888a0b13362bf40c6829b0ad22b4430182408ad333645778da518c22c0a15ac0970459050e00685350522050c22c815102aa0ad498492d882870a4400685350b3e050c22d85f90ad214d422d82b48c030bd492042b58b3e0a442fc85890c8a0ad42644569844e492215ac29102a2055415a8730848318043214143848200340a182910a6a089c109819703bd050e4cd8142868b48a40a5414385222bf427e8143059e0a5c2b4414395fa09e40a183451a6d050e57e81428803009420046619ee20e548b64655974a0dfc5de46458cbe05440aa8071056a02f4984805102320b9c0154643938a2f2a300c65908ca33345e5458188be268a253c389094e0b9c26442418a6a0034148814504820b3c14b899b15fa15a62c0818d95fa063457e8569181d09064cd82408b9b10ac6878bca8483003412085350522051457e85819276274c5558d36848309e4120456993461194689444ba59e154a1d2c0150052306a120c535001a0a440a28afd09fa050e0c6814315fa342c55f418d848229620a1c5d915fa06340a18a4e831b2c2c14f8d9482d702bc0744145844e085a058c3a503ad003600682910f5e14d42cf80b108b617e42c4814509920134231811902d6199422d8291059219bc1e3844b056a47420b5c86f114a4b2a0a2c00d0b3e14d414880b108b617e48e8858b08b604fc26383fc828733642c0846516161d0c2b485ad031a2fa2058c00d052214d4099814309fa05ac22c8149028a02c402683130052112c29a887f041502c629a84fd0f5e132425384a9089602c46c8444b844e077c10740b187121ebc0ee80b1059215742a980a106fb09e415c40b185a2156427380b113610d164e9893b089509064e28abe81630aec08280b11336090480e8ebb218e413c7d881c10689090649d8afd1a162aac110cb09131102c64cd908d20fa35a47d2900f016242aa0b5c53505220aec3d781330b3e17e42c482410cca13243218119059219bc3308221029e0df4241816b0d021aac9ad83c7a42e2152110c643023247049144143801a0a443d785350b3e050c22c8d8f098e09046ae82208287003414887af0a6a167c0a181490bf209041bec10b13361a220a1c4fd001a0a443d78143044e0b4443782791afa0ae217bc6f91b461d5a0a1c535028508869c1804b05220aec29a859f0bf219c4120866d0caa00f417b819b03c2089c231866f02321a1c90e82db0cce053c9148221015a210c35242f78522053c15ac029004a47e491480a124820462104ccab166e2f0a0a1c04b133d003617b845b0b9a14d406e83fd001a163c264400d8096167c00682f708b617341fe858b041212541c192ca801b0bdc2e6800d056a050c2c98880869b265c1a68ca714110d362cb8b291706295c2958abe856b116c29a859f0c8a13220a1c2f708b61734037804b056a065c0a1813f07fa0f5c8bd809d23f10ad602582f70b9a066c012817d0286116c3d7813f23f20ff41ff815902ae1614300810e82870bdc351800d85ee116c2e684fd0a6a050c0a3829307fa0ffc2c2858f0b260f541eb800d099108166558ba508ce2f0a006c04b0682319400682b50096066c0be938308ee1ebc300810f04de03e4050924106fa2cec102873d16fe43fc75a834d220108165408cab040a2d2a1bed13921a243f489b913122660eb43d6400d80960ad420d804b033605f49c183410f5e1804087826f01f202849af9241001a0f1c50a400d88ee221c598837d001918063b482808b030f0c4d643e39d9a44640e190d885ef200c22c82f70836126217bc2f709fa0f8c53789d312762bf455543e392762bf457083e319b2180450985810e8518064228d7287c718042cb83e295c329fc5c5458196560a6c2c08da50c590df6301829b06fa2b8253fc5a513ab165c6858d768ed3041413b45158536145239ec76913a9144e5c18a58801b165c39e8513001a2afc2968c408a27165c55f933d0ebe1b343a9917f0e7a144c4c38c4717f9242e2078902878f0f1c485499fa59621fe0538b189007282c17b93770a6a173427e88030aba14ec4cd8b4115a21cbc2238b4314fe419415e912090070bdc388cb730c8f24ec4e98ceb14dd188e14d82c08a2b2624623891e878f248410d898a816302c428a42f78b9a13f429a859f05260bdc1e384591b1e162426483890406267c2ae43c793360f1c26082f7078e0e242548081052613f43d7806f0a6a167c0ef820f0ab22d9c2738149088e0d0423b83bb10fe028c6d48802878f266c29a85cd099213f410183c7182516063888c7a878f188c3238a0b078e3122251c71118f62e3a1e3cad1168633b41e48a3a85ef0a4c2e684fd0f5e14d42cf84a7099236bc17b8d8f048211640138281093216042518105245218d413b42f7933614d42e684fd094e13241018c5519f20bdc1e38db11826188e6348a0b15a22d0c3118a7f0e7a14ec2ae4a7f860629fa6d8c6471416304c624c93b0b2e173c6d885a50ea633b43138c4914ad36be29a84a70b9a132410184fd18aa36ba6d8cad118d136be2c982f719f3) (ReplayFast.packedGroup 6 0x18c631884c28ef71c4c3bd481984f20b4a407c28f25b11da621087690af1200e22690128fdf47bc0dc47a980e601bc10687a88fd3215c25b8d250052098c0dc47d387521f4a3dcc39d080e1f4a2e2c3a305ba0cc2270c43f2339054e29b91b4813f1ff404f809d08fe13842e287b9101e106c261875308ce2bd438087550df216a402c8055087a1fc41e4874d10a6105c20a860f073a4a9493792e502a62212315c1db006218aa3dcc4e10b8a034c41d886d0836165c55f852f0a1621822e2c4e10ffa034c40587b9088a212a270c7a1101e033404f809d08fe1ff402c80570032003c00d85c501c204cc3fa846710321ee439e90f51fea034c3f484e1127a069489690bf0336078410188cd1ee11fa623388d30dca21623e4c05700aa04522e2c7f510f6027c04e847f0f721ff440584250b8a03743c345c58ff2027400c8133025640d408f87e881cb03942e2841b00ae01542e8811481cb1ff42e280e509eb10943fa40e58b8a03942c287fd0f9213d444c47c981ca171420d805700aa04545c888690ffa027c04e805b00ae210c23f8fcf080e41b227ac4f510d118be3bf862289eb106c27a873c8b8b171431787b9101518be07285c50c5e1ff404e87c910d216e42de82b7103621b414e80d3109611142e891348f931f242e287fd08c221da3e4c7fd08ce16e42de85bb1042034c425844508ce225402c805710aa1f22317c7fd106e1ee42dc883908ce20c22e2c5c50ffa1fd423087f88b8b03942d185c90ea645fc2e285c30b8218bc419883918c620d2317c5c1101e234c14d87e88b8b171457a460f815e0f4420b45c58ffa168c2e4875d0e2e183c10387f50eaa1be407285850f0e171412887f08b8b171c2e2460f81ca1fb22e2c05700aa1d340668bfa89eb116c27a44e180b2015c87a82431fe913762ac82d084a3116c06e8c9081cb1fd43fe80e50b8a226c22f84250b4617243ad87530e261ab427088a50b821f942df88050b4609441258571052e185c29d84dc89c3168c2df88050b821f9422f840f100610942e487530d5a1d6c38984e1052e1fa42b9c22f0499138630b853b09c103962e2889b0ffa1fd421285a300b6016445280e521d22bd4261843d0ea61fc438083c9082903963fe889b0b8a22942e087e50b7e20143fa84250b2e168c02c80550b921d4c35687010ae6105c0728c271d5e182c3078eb11d4a189e266823f0c4d15ce2b9840b04a103962d1889b0ffa1fd421285c50b7e20142e087e50c5e1fbc2e487530e020cb420b80e5126a1fc447885db100d24d63fa889b0ffa10942e288a5013e027402c843d08f243d2478c4250b2e1d543a986f910a600d403086370c3608c42528626914b17043f285bf100a200e0d487aa8b8b226c3fe87f5084a027c04e847f101e119c2e2805900b643ac02b8fef11a6452412182790fc917163fe87f5101e119c04f809d08fe226c21285c700b2229487a86590756016402b8fdd00aa3abc3fa8af510060dac13c90e50b8a132c17848a58b46229440285c30fca054c1e4840b0fe2015c7fa843d15e9229626b865882a7234c12181530985226e3fe880b0fea1ee42dc8467101d059e0b38887a5ce0182442c6611d5d21ee3fe887b08ce119442d47c99fb61f2242ac05b00b2119c2078405112a1f240d490e8909720ec233884a908b116c8e348439136119c434481b902a119c410471988561c62401c05b00b2435420790da8faf16442c182728f5b08bc14c824c8f1f14a439092190eb21a940c781cd041d1da63aa86f910a51d5e40d84c88e7b0c8442c841d11091c4627c81b680fb00dc03e40b188be02c2363c5291ac91a962948d328d47178432d46898a521e3a0f5c5bd04fa07aa0f7c5dd03dd19861ab803500c1094e3eb8351235a03a4004800104a5191e02291d88b9b1664641458180a20c4a1a6c54f01450c7e239817884130ab4051420782ca12320a8c0f304e5050e05292ca81b30a6c4f8400d801a0364149814308b633420a1c4fd01b20a4c0068535248e0364149800d0a6a167c18f81430b02054434780d9052614d4103414388b2050c69b831f001a111c4cd84770412198218fc4c70a6a03640068293097e0e940fa42078b3e111c4cd820682870364149800d0a6a167c0a1834d02a3363c18f81510b9a035491480a10c0f4b3408c434d801a03641498143069a065c29a859f088e266c30382130d1e081a303d3630c0d0d362c08535042a01cc2cf84bf074a4db42fc42f789520e920a1c4591336050c22c834d16e60bda303c1df0425160629a8215099212a40ef42f785ee2e9a289c84513ad07d60ef821481b313f40a180d919b2181c537418d85361d0a06cc0d90b2e274c49a934d177505060e881f481b30364323818d0286050435185128abf165c5e54515964e10842168b1c8a27106c28a829b0483160424941418b2e1a242af40d98c8e03645378cdb14b503660a186470836063406c8cb9048103660a186470a260904187830d0c8e003406c80dd0295036620d8071148e050401280d88283106c0a091f9012a055c03681108a27050c323818d001a3344120cb230482144a323c4fd0c8e050c53f8cd90c0f284c500829b149e299c535837f11e114562cb85151331157e2cb89a10a2b14ac5e5451399b21764500829b0a2a1b2436386c322fe157c3038513239d)))) (q (q (ReplayFast.packedGroup 6 0x6562ac8cf707422102079c2270b3a02e4140823b0196042c05e80bb01aa34845fe8cef0ea2215205cc0cb017603542cf885d1ab602e400c801f0c420e6402e8027002616742d08115032a0c5c1808dde8173032c05d8cdd017a34342cf885d1ab6035401280b902c237bc0d58ddf0cc203cc31b817124c636049988685847606d20d5c59f0b420dea079c0d5019602ec2cf885d1ab6337401980ad0cc218dc931861b04020b6c6f080f1a37e379a05cccdd0aee15fc1388ddb036a36040e081710171032e079857f0afa03c4065859d02b62fec2f785a1092a111c01280f30afe15f407880cb02b215dc113859d01aa0174087828104ee14140db40f397f603542cf885d004a06ac0798105018206d469a88e11a1a356c6568d81026a070444e41ab815a167c42e80d517f6006400f8621004e004c2d081ab193a333c0188685068e0d940308d670c6e498c1008d7107620c646b5838d1ac51a161cc859f0b3a168418b8d6306030d5c1808660835702b42cf80d517f6006400f8621004e004c01285a1032a0c5c0d543018c821b8c6c5844683570e642cf859d0ab2144418081ab0c6e2154651866106a236242798e08835716742cf85110996498c0d58685075e13cc6c9838d1b111a162bd857718f208ec073430189963394585866109e618dc66981aba4a207043e8419581aa00cc1cc80ad004e004c012859f0b4207841a3836500c218dc31c926324a20c642ac8505036e065467b8ce919a6135c5854195832a36346c48201071a36741d88d92832b1a1401981c102e206540d58e090602187a0d5c2010356384c718838d0762389a5fdcbfb01aa167c42e80ad044e35bc01989bf047603cc67780e7235a18f40308bfd81aa009c009859f0b420d1c18b83571c1d26fe2ce89be97f7106c5e1c5ef1777126458440d58026006400f80250bde08a411380d500da15642ff850506e206dc5e1862107322eec3698be99a6a37b42458ad114752eee05685ef0b3a0a04080823b0da62c249378cee96132c24568c59d0b422b4420e842514692b462ce8bbb15a12f0e2bb857f0b3a15f40788bcb0502041c5e18276979737cc6f68cdd1bc2360420384d7147d2f0e0ac80ca941733a470c8a0b15dd19a61db84b682d710845af40d5844e004c54780f3182a08ec2cf885d184202b4013859d0b4203541a383170a22039c61d84cb0cd20d244838c3f09e630940b881b081ab08a406a816a951f16741408c3281ab035401380130b3e168418c925518760e54605416b8b3e089c1148013004e006400f85a102d60c6461d838d072a311460583b1151e49520b5cc11183a17bc24a8c4f0e7e122437886f324ea19fc056801302d204d40b58d0d186603040368cdd022608041b38de082d71674140823b01e6076c60a8ad1021a05ac6778bbb884229625d3c3910276350a5c8c9270c6a08523ecc029002e1f625c7c31118f91e36026878c9717167c2d08310966b31f470491bf07223832597c8550cc2358a596c1af24d62be60048330818f031c0954af1853a2cba553caa715e20a645964ab195f22ac414c8b34970702a45b9c04700d92cee2958cde9133116436944d38b52134a416c3c908420f82038c1d100ea01bc039807100f63d2c78a837f023e20b21dec3bd113110de21b8498824301bc0398120887310e4460445186fe14ac6938450827b04f47bb41399e4a3fdc09c8f88911f04e47934885911e22120f4cb3b03d238f40f18e4083d307940f48e9696cf026403c82b096930a7c3a14b438046004418a4b41813211fa59dce3f1d2a07b47594b378052009c11c44ab8bc216fc2554b318bc217e2595c2151653029c92a416b95de05ac6774b2786a2359a591c5f10bda01cc037821300f12c661a88e18961733a41788ce4961316742d08a29150628ea4c0c91714a606444c04aef95de106c2f7859d1506126451d4aef8b4228a2399c6330e652b862cf8045034205fc0ce85f10bda1ebc347821295af17c42f683690bfe1ebc1094ad18b4228b2566c9f111662b2608f8a1a957f0d8461d4aab893a29c2434c52918450c8619088688f1b167c2d0878c951f028c0ad88e0950316744064a7f862230ea523c5ef0931282e20384051c35275e2da8d2c93a7020410b45e78bbe463a0c9c5a10526064a17ec01505f915ce0d48572878f17ac2f3820f078d271615582d2911b119444649b188b204aa4cfc5f30bee084a0a1c0410285229e1e5849f06120cf41bf88a68f271e4c2168c96932f01441fb493590a60f248e548db853e08bc1454877879e2b22436c8db10da21da478c1ed237923862f885ef029d236e09d887691b304ec09a8f12914b2d2456b829f151d222e1d5888a8f5b16d40d487ac8d6b45e414c86b488731dfc21c489b913604e409a8f2e91373c7409d9000910b221477f487b90f63bca44ccf031f0e04dc7cc48959f0204dc7c948859f2a04dc7c1487b9ef204dc7c548779e5604d478c486d82723ff2430c19114c121664f2819112e9215e0228cc890ab00cc030484b837606dc13191ee908702b4095468b8d16194a017c02f00c120ee009883a851b08bc146483b804e0c5241cc029004e2b3241bc45719f920d647088db08ca2362419cce719c520c60c281b490430ebc17684b689cf139c31a84c890370b9c8d044cf8a6e133a246c4610919) (q (ReplayFast.packedGroup 6 0x14c0d18711182a035405c85f10a6e13542798b91036e1f640148399096d13562bb857f0e22089c02981a3151e13540858271182a02e461f839d0fb2035402981a30a6e17c45c88c0b09aa016428287d502c2032c1d8839118891f662d080f3027e49fc60c41a381aa068c26a85f1045214dc13a804126f208523eac5ef0b3a168439dc495088d068e02281a28e23135402981030ddd13562f7849917d2014c2f784d51776312a26ac10709aa2f0c65f44d5820e167411380d50502096c130805903c22f0c677873b1c0202bc0ed81fd04061ebc331866b1b6e35bc1a392b70dc605cc3b98d210e7e49bc44e8e2a81d70edc07541a38b3e1352075c71109f200a425b40d580a6078406a8c2501d636646c08107020232846698aef065e101c6378d8d06d21eba075c10d1b01035602980d501d6068c377c1051865068e0298bc3189503ae06a8103148e04045f440d583c203ac3ea80d50346043466e832f0212043465641a3821a31da06ac7d5034603ac05c822703c21f6442680d518fe33a41978cb681ab1d4437886ef24ea4b1406a80ed880e03b2426c5a1020e010c070813318ee33746f0848b2362079a3ecc5770afe26fc39d810704e51f560d180eb00a615dc2bf822703c22a3c60a8c3f181609cc1978c110216312c20380ed0fa319ac3718751873a122c1a783c4834703ac02985ef0b3a16840f081a30ea23054605832f1822042c6258499072a2afc4cd475181d6068c083810d03c22f0c39dcc8b19de0cbc65f41a380a615dc2bf8229044e07841398a8f18ee33741978cad008601b41b18195872a377a075c0eb0ab207f402985770afe089c1398a8f0f5e1cec1b881a3179503ae07581fd0ab2014c3a882a3034606523a8c5ef182a1d441d0810b0ede213462541a380822b5a0cac5ef0b3e15ec2bb859d09f6144436981950ea20dc458481a28ea3305460883a103f302bc93741a39b6e3864978839d03450656083810b06e503ae2ac80530bde314c3d783710da62c24716405381721674113805303f21d44140823b01d6096c12e8559034a06546d091ad1aa506562d08cd303b64cc46508d03027e03ca075c751032a04140fc8053006603ac2ac8cf707424a9497280610cc20d1c1a88ce50f1a33a2075c0530fa205cc3a88195021607e40f087d50ab2330c1d0937f254a4adc97281d50cc2147465980eb19751f5602987d102e615fc2bb82270b3a1d441408195020a09dc02c823b03f201bc01980b90b3e02bc0ed8663235a187c31e82d700c20d1c28881b309e600ac026866106a238223e8c57f0aee089c2ce8751050206540828277021608ec0fc81fd00a600cc2cf8cd7194a076c8d6863d00c20d1c28884f306a236b20cac2270b3a1d44140823b03f207f4029805d0172168448289cd022203cc099813f032a341c66b8db70faa34ba0cac1f900ba1674113875100a60a0448289cd0222168405c80f3027e08ec0f08173032a34e466587d119f506560fc805d0b3a089c3a88053050224144e681110b4202e4079813f026608ec0ca8ce11a2238043eac48b0fa90656029817303f201742ce82270ea204442d080b901e604fc140823b03c206546778d210fa31f64998419580a605cc0fc805d0222168405c80f3027e07843e88cc70ee61a7c37181948fa307e402e859d044e1d4408885a1017203cc0998281047617bc24581690cfa49d43e849cd847603f413081a519412416113859d0ea20a0411d805300ba17bc066811104c22eec0d28d98919b0e8412347d98cc64adc3b9475180a607e42ac8df307421b3c31b88550cc20d1c1a88ddf0f1a37820fcc0530066089c0fc80610c6e498c3a88c770b3a0a043ec823b18b2233408281db18bd23362f78bbb1915213624c8ad08fb31674140823b0bde042c07e8c8b18be1f4624c884c8ea30e541c88751044e07e40f088cd0266014c0198061072a18dc93180b90bde16742d0828104761f443ec80e1021603f402884991c1e3394426cad101d91f661c8839519661c3c65d47d182762e9c3878d3c8ea3377c3878de683f316742cf83470a22014c1a881f906a20d5c1a3859f0b420e441888e0d0d2a38220fcc4cb18fe13cc63781c1194624143e841ab873e121412340f380920382075c04d0b3e16840d5405381d6014c1a380f30406358c3c68b2681e70d1c5c583511669014e07580b90b420784079875100a634f463e88cd026604ec4268cb280a707e43ec859f0b42014c18c489d8732056c06547518b4234a46b18c6b119a04cc09d8c9d0603014407040f381d6167c2d082031ac6013407981ab85ce0c62079c0eb0406358c694859f0b4235ac1cd83110cae0e6c371884106d635ba075c227006a03ac079820306ae018432081ab071a35aa0d5c2030dc61cfc3858d7081e7089c0758035072a31ac1ab81f90fb2018432086e30e7e32348d0838d190903ae694935f072a319a06acc930656317a065c59f0be208a429b862106ee01bc4e640b98b3e1674113885d01aa032c05d80bd01720a04085823b01d635bc6678cff266246b431e859f0b420d6c1bd8b2e81d7167c2d0837b01aa089c2ce80b9050208ec06580bd017603cc0758d1519ca4cc48d6863d06b62152075c2270b3a02e4140823b0196042c05d80d5015a17bc079835910aa18dc32092630dc6126456880eb1996) (ReplayFast.packedGroup 6 0x5b2388c4cb0e211cde1db805f157e00442ff4625880a0e7c02f8625120606bc09988431dd9018e1a883ab279e1b3c32b91ad0c6e1b743b7873709ae3bcc31a81bb1de208ec019806315a23bac2078af9245d1cde1d586570dba1b3c31b83510e6d1dbe32b86dd0d9e18dc1a884cb0e6f4d8439a41e383c6483a134c28301db0bb417280b880bf03b471a805f068e025477c810d1e062dcc1aa8efc81db017c0768eff01420d6c1ab82691e05055e3308efc80bf017c0768a8c80bf3bbc02f8efb02ba05640b08eeb11923c140ab8f03080a03a43b7866a82af1cdc585405f82ae3bbc02f8eeb02be2b04782405f80be3bcc95292ed048606c4003926e8f9b19043b7c6e30e7d1cde0768eff01424a9497286611dfa170e172887082af132c0768eff02ae38d42e183631dfa03b477f87119042032a2e1c0ed1dfe02841a14157899603b477f80a102ae231477e4157a4a61982076c0ed1dd6057c7828eef02ae38d41a88ac082af03b477581570206170a31fc3490a01170e0768eeb1dde057c78284891e06125c1a7840316b9055e0768eeb1dde057c78280f7868e2b02076c39d00be3bcc076840f1e0a05840ad8efb11922cf2076c39d04a638d43ea8eef0fa2017c77980ed01ee055a255c10d1e0509a61e68efc8317062c0ef421d8c6e019a0abc2431df503de0ae815902c23bac46482011e09017e10e805f1c6a1f640ab405f81ee08740af8f050ede017c972839f254903de10e809d0132317462c8033006a3bc477e817d036e06d42e1826901ee20a2142c4f3036d087610e87110e6d08767778eeb1c6a1dbc2558f07050a05f40c28ef11dea00cc02f86370c7e498c35587cd1df6087456347cd82b22a4c46480e8895738d41d087cd006612ac77847cd8ede496239bc15718ba3164089825704c61cdc09288248e6f044c7818eeb1dde1dbc77f84070f9a055c12d876f26f2056c7768efb125e3bd20abc76f036a20c439b8ef51dfe055c7758ef9021a3c0c2038ad502c2056c77d8eed125f0a1c4974ad58ede20c40da87371dfe055c7758ef9021a3c0c2038eef0f9b3c14243849712b1055e77a815d02ae057c0818efb1dda3c147818287080624ba3b7c76f1dd609d43e6476f95aa1dbc3e64ad5837613cc0dd84ed1dfe06d400a80950f9a01b478383ab068e0dc43f48f028edf2b5427684f31e0e3bfc11d876e95ab02540db81bb002a00a411d806d06e20a844128f031dfa3bfc07691af0f711f3671a8ad50c6a06ec77889cd0f9a3baa56ac4cb09da13cc7838eff07561f34775815d02be3bec7828603244d1fa62038b2c8f9b38d43e6823b0d2206ec77884f309da3bfc78383ab15a91f3671a80a118ba31642558ef1038a3bdc77c85591e0e1dbc77f84f30fd11dbe1d5876f081e3c140ad88c924dd12ae71a817d0f9a18d477f84cb09da3c1c1d582f111523bf205cc0b91df90bce775840f1e0a05842658c59161e0bcc3548f0085e7025c0c382f309560e0a587ceeb080e3c0c2078f050042006c05183b11e021aa4585c7111c692a4e276817d1de200a4010801b0cd23bfc2078f050c322a4c0554ad782ba03e2568c635037627347784ac78ab23bda549cac7015238d45498ef315ae3bfc56881b695af02a471a8ad586a2494c42a4ad18052025c25b4ac787360e7478088211dfd2a4e0e081a524b62a4c11d839f07423be477d8f051e0e230e16488c295830e7c8c9482586d213cc412833e957f015405480a294fb1b3c034c06914f629f2546c39b07423bfc7808f0709d6208253dc1051df101a60808057073a0e6c1d08eff1e023c1c03a82ed10421a5453d85c309f201a46cd4a7d8732317462c811704ca09641ce83a11dfe3c1c2758d2494f70e6403a839d073e0e8477f8f051e0e0bb48d9806b0c3127360e08ef904c23bca414c2e9105126fe2ac8f06920b1b3c37687110ea23c0a452c34f0fa922761d08f068e6f1cdc04b8369005246ca436d1b3012e01b2426c6d707564caa3ecc2611df113561a884d50e691ac6626806c866b096c77c432f85ba0b6c77f8efd06c62dca16bc4d707561ac471a8ef9021a3c0c7778751069e1bc494f8333066a0b5c16e8403065d1f567818711821a3be2358c1c306a2222a324d299241e05bc0bb81e103ba3bd2274c6951e01138e5498eea89ab0b7478082d91dfa0e7432b86e309aa206c78244d58e7e3bba1d2c2bd1df50cbe78091a11e090cae77c8101020a38d41a98f0284eb040477c420389d2138a0fec34d0ab9076e1a483511db1068e43686b0832b22945898299158d06265608b4705322c3a0b9c173151a0a7c56a4173853a0a6c53d40f1914a0a7414d8a7c81ab358c1ca8c6a81970e5405cc38d1e01014e0148189074a0c62020c0530082307402080b9021a2f0c6a340b99a6a010602980b90b3a16841148227019608ec1408a8f0082010c03680e102120d1c09989bf09161d9c34186e30ea20f146f0839b01e10106113859d019608ec1408cad03c2010463b8053151e0cac324867f027600dc2ce82810b42079c3b38483137e111c1b681948083089c065823b00a62a3c2f782290f5e01043698b0904ea26fa065c053044e078406a80590e22068c5478c1509aa043c608825b065e02bc0ed8c371816198c0fe8203256e30ac610817324de1dcc1cc839f1832032c0ad8c4e89ab))) (q (ReplayFast.packedGroup 6 0x28a05ccef7019202e43d38ef482df02e477a8ef700c603241cc83af076e3c043d38f06817303b471a80b903823bc477b806300b6017c1bb87ff076a3bf47828eef06ae2b0205ccef700c6016c064805f02de0ddc05c83991de205c494c416f9dee018c02d80c900be3bd494b890702de028c1cc932a82df3bd403a87c31e0213ac783851d0f8902e677b806300b6017c1bb87ff075e02e2031c0631e023bfc06480ed0d5238d20abd2a525da4f2a031ceff0ab23c1c0768e3500c63c141ce80c910360bc477e406586a20192064c5591e0e032477984d71dfe132c0ab86771e020e349008efc82af0d843888efc8193132c4938ef500be1564783879f023a3bfc0768e350732018c78283b11e020b7428e80ed1c6a18d47788033036e05bc0dd8c5d18b224744e68eeb1df2112442580c91dd903b60ab8f07035e3bfc1b480ed0f9d06be13a8eeb0faa06161ce834f0fd1055e77783a102ae241477f415786d2055c77c836909d209d47758eef0c4a12aa0abc2691e0904a61cc817d030a3bc40f18ef4823b20a414240c58376030677c823b04c2098c12b84f91dd500960e192e500cd007e01381291dfe007c1cc81ee803f007c06081571dd5007e0608eeb018a3bcc08e8ef90476076477d81291dfe101c78181af1e0a017c952865725ca1b1411e801f004a3bdc46182c90fa23c1a012c1c304d5007e0628ef3003e3bb401293b525323bd40b881dd0eda3bc49b181e10576484477b423d83520c9c0338b0a83b3030477580c51de6090c08e41af81823bac0948eff081e055e05681ae803f04a477f80c11dd6007c78283a91215007e0ab8f0703b23bec308801f0032017c11e8383014509ae0868e3483b3031477980c11dd6090c0ec423d82ae3c1c0608eeb02523bfc1cc83b30772195c7808f050dba0b7420788310661076611e811c82af04a477f80c51de6055c16b8ef682af030477580c51de6076477c82431df604a477f83ab26561b5c0ab84d700be10420ecc12903b23bfa0abc1291dfe0eac0608eeb015a2ae2062c157047a0094062811c847b04a41ce8efe840718441c1415789da055c0948eff1e0e07661d5811c82af0094342412981823bac094823d1de63be41218efb03b2055c265823b00be080c77b82c9056e17ec27592271e0d080e0ec81570996080c122ce350386192211ec4f302ad080e1b48027002621b20ecc157074213ac7834157804e12dc0608eeb015a0e640d780c11dd60e641da8f050d9e18dc013840506823c0c1af83671dfa198471a412982520304775839927a104a601391b303b238d409491ad0c7a055a0ecc1290cd61b8c1b183671dde3c0c1d28ef7023a1cdc44e415786c2055a094c0c11dd602b4073411d81824f4477540c5847606e2060c0c50186009c62e8c5903b2030477f84e5096d030600f805f03b2210c779802701823c1c26b82d71dee2afc71a86a90251030606081cf1de9030601380c1018603140ec8c5d18b2080c438811d1df63bb405682450c223c149e7865723ea1b54135823d0251091602f82b904ba3be211ecc5718b60b7422687b5070a0a2428f85170aa617ec206847083b3047477d88431de6030477680ad18ae316c1cc81cf1dea08f477f82871e0e0ee41d98f051e02113441882dd279e4a9432b91f5253e09ac3da81d90b8a0e1414484d109b20912143c2d7050d08f611e88431de6073c77a8399012e047477d80c11dda0ed41d783b71e0a3c04783844d0cae09ac47b832f1c6a070c143cef905be3bda11ec1cf1dea0304776823d1dfe0ed41d783b71e0a3c04783844d0a3a259211ec8431de6073c77a81770732030477680ad18ae316c11e8f0707720ecc7828f01089a20c416e93cf254a195c94c91f5253e09ac26884d90f6a17141c28289048b102428b9188847b0e6426b93b483b30e641958332839f00940ef411d81823bb4056802503b2073c8fa811d07720ecc4128f04823b076406280c318ba3164101811c83df0e8c094d2411e01047601388a5023a4684780411d804e076445280c11dda210c77980c3018a21c49959393039e4ef48fa80ad004a317462b8c5903be154c77a85fb0c1605dc14382a70ee6165408e8129048a08f424d852d03dd22960608eed004e073c8fa80ad004a3c1492088259e021ed4143882490e321c478283a90cd23bfa438c6691dfe46841d18f00839f076406280c318ba31649e7839d07363bfc78081cf104120960ef8ef483b33c1c43888431de6009c0ec84d7104a3bfa438cf07099607660608eed10863bcc01281df1dea05dc14388710ee6076477c81e10a3a04047808e35114a4ed40e084011de122960138399248121c695b937f07560e9c77f91bf1e01210e3ec8025036920c61a888a51c6920a6014882590420d04780836105c506ce0b780150996209411d81b31de617fc0d88e3524a218dc3308ca31dfa3bc4263836105f92096012805f01f11f4615b85fb0a9113e627c82e925ca1dbc78380eb1dfe0e7495242e998ba31643308efd05d201841a383511dfe13cc1a044f9800a000401980e71de219ac93a86350dba132c39a8eff09f23c1c3b7c3a125490e961d287511dfd0e961a383a50e7e3c121d2cefd09160da41d28e351e0e00d446643a589160edc02d821906d213ac4628e3501563bf4330863d0cfe032c03a8619074a) (q (ReplayFast.packedGroup 6 0x4762163c04d05ce0c520edc2c70bf1018e031834f03b5018e031835506b63b5a031c06322cd0e962c185910b1205ba1c2c3091672173a1b3c53703250cce233832285af16dc193849d0352137a05ac0b514ae0b5c52f850b18e90b5e52082d714d627fc297833285af140c53289ff0a1e0b5c511435f88ce2d221acc54b10e50cd614b880e866702d44808a56865f09fc43740d18a6e089c1308144807b16a421585c90e321d543a986f90e0220b4429860f007a034432e864c865b127435e432b85224c9a191c16508710bce2d7829b26de1dfc8e742df83d603e215cc49d13ad071e2cf87c0816b02d424b841b016a071c3cc8a650572288c221843b14d629045198b011a31071e16f81c714d50b7e49d82b9144614242818a5f14ca0b5e2cc849d0a5e469435e42b9888202d424884571466143c53585050a1629941918a5e847f168435341c9a6ae188a0e3c1c71466115c05a84f6838f071c18183091446142c52f41c794da1da4520417593fe33aa05ac2df14d602d40ba8bab146505d605a841b00e902d619582df14d60b5c17982b90ea61c048bf875b26921d542ae82190b2e117c48e8175065e11d44ff8a4d14da29041e785a523ca105420b83ab016905d648e832b05be29ac16b82f305721d4c380917f0eb64d243aa855d0432165c22f839908e629044ff8a4d14da16a41e791e5082a105c05ac33314ca133426b832d27b207240e380b5047e00cc0ba861f0cc6039a199c4cb0e290cbe48e832b05be29ac16b82f305721d7c36687530e021d54390855d0432117c4038809239218845088987057e0cbc49d8a6d1a3a0ccc27e85cd14bd0cce5358a6d0b4a247422f8a6510c6150c52f850b14464a9493a8a4123be0c9c1e880e708310cbe14b870105be29ac2cb845f0d2e18543dd89ff149a290453285a313d20f3c20a8627082d0cae16f8a6b05ae0bcc15c875f0d9a157422f880710121964536847508e647243108a11130e247462382970d2e1eec53289e9050206ec0d490dc85e70b7c535845f0a760cac24c841b05e60cac24c841b05be29ac22f854b149a290453283cf05721d4c38091df0882288a195c2df14d6117c22b8a33149a290421082b90eaa1be43868853071a32d2179c65914d90ba66858c9a85bf143c51182df0a12297a16fca410a062994193849d0b661af438f86f509be24740d481eb13d10b5e52089ff0be6149c16b8a6b0b521b4c511842719350b5e2f9877c8573130c52042a7837e23c2145c5290a622682143c5990b362d52142c37f08aa148213ac49d182d09c62cd85fc84d716ac37542698bbe08bc9ec4265884a130a131c29b0c1109860ce81a10a6e4e2212cc36d0621095e0b086110c39094e1ce8252849f13b40dd42458b7e11cc2a88612847b1e147f6421d824a46ca0f7ca1f0612285a0ecc92503b20c0c49f41e383da079484341d9861224920d9c1ed03ca41d20d8c299053e2c920d7c359110e0f4a0d2c6bf0ad612ca0cfc5730e66275a0c3c5230d760a2a05ec0bd025505be092834082af29dc5444129840a2f8a076c0ed02523a240e09042825307140df8e8481db40ec74181c3206d00ee29b803a8193177c64d40c5949224544bf8863149503062b59186817316a451c407588ae1262034c5f7059d019e2c2859304e1018e0ed83571dbd017e148812a805b093c202872a804b1084600401f82c211fa003c29105a1001614085d302210006000839d1519000600380011de60cd400f8eeb01da38d40da81bb09e63bfc179825280030004012809701da38d436792590c6e00d4033802d00be3bf2000c01f1dd6009404b80ed1c6a1b3c9528637253e19840318efd000a000493781a90e6a170c77f4063804a025c0768e350cc2018477e835b00bf0d4478183cd1dfd001e00f8eeb004a025c0768e351df6017c7798243000d017e02f80ed1c6a1a447788033018a06d40c384f1254a4b94174405f80be3bcc07680c11c69017e11d801f1dd6009404b80ed1c6a001e36792a524de18dc9768001000e198403081b11dfa0d4426588c51dfd00b61ad8066803f018c0168eff003e017c07c8069047601d477980b909ae26fa05cc0ed1c6a069477882f11dfa1ffc0ab8ef480eb007c02f87d901f100b653d802d00c7018c77b402d81da38d4781835b003e017c07c8025012e024c0488c5d18b2045c132825914fa34940928637036600ac016806080c703b401282190155009603a806301723bcc0768e350386009477e803506ae14fa012c07501923bfc1728025254904761a38694804b00940648eff0682132c08e402581da38d403180b91de60d1c012411d80ea018c05c8ef301da091203ac39f1e0a018c05c8ef301da38d40e1811d09c63bec0648eff00b60e841cd8f071e0201d430c411d803e017c03480f8819302e4779839d01da38d41a8806303861b3c10e40b980c603b471a805f01923bfc1ce80b9099613b4783811d025207147788ef9109a48742a48efb0c063c143548f0107623502094c0ed1c6a01940168005006a00cc39a8efd1de21b6c263817d0d5625a40cf411d81da38d431b923f09a902e603180ed1c6a017c31a8ef1038a06dc094879e80c73bdc03180b91de60326279811c81733bdc031805b00be05bc05c839b019102e677b89bf1dee05bc031805b00be02e4064cf0100ea) (ReplayFast.packedGroup 6 0x822219c4750ba9105622d83f907fe0f5418a804d02a90f9617c853e87c320e418a4273867a09ca143c58f0b2613520f7c45b19f900960128a1682cf16a43754135814e022a012c135004a287c14389ff0a5e1afc38d86fb03de140c0b341ef83de22421d4c3c918e5003e00784f686ef003c1d440d7801e035a0fec00f03f908260078208869b003c1a6433d801e2f12190c00f1aa90b8600783768587003c31042b7801e1862138c00f2391028e00780a28057003c0154269801e45ea108c52b16e904d6012850303d6084450f83110a5e09a422f813507920f2c5ad4135861204d41f286fd0e12224451041358376276c5108a1b121e06a444890470e3e04d422942698886125a108c0251ab222ca0f8c72d13ad00965128a1f050e27fc29786bf0df6009450c417b9962022a0b3cb6f1a762d820a0c0251639043e2d483c9193617243aa86f904d212c442940ed861217142b285670f2e0cf2072c43b0aad0386155832a81a714c429489aa819f24a40a08728813f003c18f8bea813b0dfc291409388422b7a042c28f05a9016e2d386ea80b32d5c1848b7680af305c5ea8c0080ab109456f400f81a6003c13f800f0c1203944278374807b0f24138400f801e1eaa00ec52f0c05006e22f86b2801f003c57a40198eaa2ffc05a400f8bfa00640698279001e1ff415d801b10161fc43f287f9085645f43aa875d0df21c5c25b87f50866118424681350079006e02d8055087a1e841fa8372803317f440580190f9210f4069809f0fb615242e487550df2015c02a810f019a0adc3f8401989ea1ff2007c05700aa003c1f0800f0bfa007400d843d0a0a142c3d084ad01a6039413c843d0b42197c02d80550032006c11c859507da0dca007c5fd0ffa05ec00782e101a6039404f862500b209e41618347010a1fd440587f10b9e1d4c380875b0e261d5437c85a9079215bc3a684150fca00d416c8661019e0e7431b92e505e2186c252876f13ad021606982bb0f461e443ca85cf0ae61d5437c874d0062059a02cc0d300b2015422f85d505921224076400f8c4a17f4070817b01a6197c170810b01ca027c00785ed0bea0c8416481f10c29003e32f805900aa0844311800f0bf23084617805f837e3092007c0d3013a024c02a8019001e006c147805f01090846069865f00b6016402b805504220b2461b8c11184a305461f859b848602bc1ce926e86430c843114085810a077443381e90f050c8604e80190256024c02a800f10fa1e1a170c17b00ae015400c800f111103860bd80e085871cf419042a585c20a92070c05700aa006400780e082f71894313859b02160b0c069829102f60552312c00f003618940cd462781a60a4432f805900aa003c00d86270bf20c946ad8c3303823602313c0d3052234fa311c05900aa188c3138e51037e394a313c1c1038a3e9a312c0d3051e197c007801b064a1faa311c05900aa3e6c72781c31f3918762d084571661182622187c8866f0c6c96542c381a6006c0ef8410856f2b0c15b4265873a0cc20c9c5390325034e132860901a60cdc13e880b0c46200457a843d08821ff42d385c50fe109963d587f50c1218943fe801b001e034c19b8623034209f402c80551016200413284250eaa1d7c39086cd10c61f2c16186271ac10b0e29b87ed013e1ff4072801b001e188c0d082bf05860a5c0b286150f0e2c442ac861c8c4f016402a81c5037e3ab2312c5fd15e9182630488048bfb10dc2fe46238a162bd230ec293041d183e05a852b0dd518262828af4866f0cdc57a46038bba1afa070c0e1022117f6220859a8b8b14bc6a4459b8a16269a19bc33701a515be21086310add130e2978aaa81a7034c3f88af500ae01541f0c43d0229034e069880b07c21ff457a84410f910f863fa83c90856130c3aa86f910be0f822b9c5490e310ade416885a81a7034c2b98bac81a71fb404e850f0ae60adc2cd850301a60a745f840d381a6016442387610f65166e28788128b1b16ec1ba4573907e46722b7c42110a515460e28eac886f115c21b45498b5216ac40a4543a122174c84c453f88b60ffa291c6890a431a64363413d808601b209cc1390279147e89f83951eb504e609c813b026a3c4228bc09100d9050635081408a27011431a817d282913e647e88ef08d6239a27bc0d707f508f63c2823d072a3c3a278c4210856256226fc3a1078912e602281a086bb0c1c24e86fd0e121b7c38984b906ba070426f409b84fa16f404d41d580960682096c12d0c2d05de0bb81d4818f0564063400386a2000a274cba917b913968be918117dd138e4908191131513666a589cb0a5a2f9226ac21d09f507260e489bd0f59133e2cc8868899b2bc457642078baa1c5c22f8206896f10ac56144b3a14644640df90d889570a04089420d80de083224dc027002e0382238d1c10601072614c828c831307242bc417382e606220c5c5870afe16342c9818a88ab030c56b444d853e1822224c461079e1c0c43b40df840a2f5a06bc0d701be00aa21dc52f0add06be01a81ae828314b40a043a58af60e9220cc39d0c7d07fe0ff91d4882f02a43584411844e133a206c441148d102620187d287a3171c1e841458a6e0512202c0550c8d0f4e29a8c1a87a316942894145851e05121d9c52917e90eae5ad8b6b08ce2d920bfc19d034205fc4cf43a9809e))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc5dc41b1836225b44af841d12a513d629684f48d3303e408846318352047c80a42e385c618c202cc69900b101c644b87a5105e1f7c03888788db7226c44a800080cb48c40ac815b0ba900ce01980648d8b16a42d38bb08d7f318c29e878f0eed0c8e23283228d77166455546b591260d5c4c846b396fa0dfc5b446b18bee0ff2355c41f11c91aa66cf84688d4f2e6c5cc853d17391a960a1815482af2ac40ab829f14ee2b3a34fcb2b041d1a661828303172d12d65538a8705360a7453a42058b3212d2094c5dd0bbe2c0a06fc2050252037c2308bbe8d2314d42644689898e1442311c62312e1198e34483570cc51a26768835122ad0b8e1ab83512239032e06582e31f7505e6966870b02f11a1629a84a90991198e1a48ed28c4f189c331465f8cbe3a8a33bcd7906ae0d247394673802e0d02331d14706a23b3232fc35121a9197676d83491dc115462a8881f1d42070c84c4551a19e154483e46579d420d4485a464d80a20c5a322c351213d18fe31f864489df13bc10e46498786271a323ce9d06923a6a290c5211251191675383491d5118fe1ab835121c118c675f83491d81186633883490ce5002e30c800a8c4f0d6c1a78ec88c4b023c4768c3c8c470dfc4b346218322033a30dc6f50ded186640b88268c132e0474945ab816a16ac29585971a2e1d5467885ca8b5716ac05a41a58b961d549968721034909ae2ef826a8c071ebc10b4421884203922fec4a10a7a275a2fac5370f01048609082c313a6028a2f3c5f70bea1d5a2f2c5e5085a109c51445e59432108450b45e38f5e0a8c10b456d8ada28a42128a2c872f0dfc1cb45ab8a5616ac57d409d861202722e2c3470a2115e6486819112ed11562f0836682fb09e44e2401b8b8e006a076c42b01d903062b180c080a705f4029426784ce11520d2c5990349067e2da819e8ae7165c45e42858a560a12060c5e30181014e00a80528adf14a461c42878b0a0a1a11fc537047d15b62158c0c82bb057c0ae85d488db11b42158bae882b14ac5ed4195851e14dc20a841081e303c40ca455790f623644478ff88a93177c2ed89328a47169c291428b851626745a24525936a26cc2968b9489eb08bc27a45238b5216ac5564515882a083a27bc6a3001901ee1bf81d100f63d2a278c56d07bd13962ef85db1331134e2d485a7147d1336334811b0c2509be2e0827904dd12de025804f02a911ee0af8276858b326c6918c9e836313c40d842a9858a17e207ac279055203d4136446d972610945c4444d8a5602d2219c53312f110564558212875711845f0428d8b820abc219424185362fda11bc9270c6a083a0eac5f30da5019e03383c081a30a3c06841b1928e10944a54189841e075410940838026020c1a24177932e0fe20b5c9c90d8505463c483b910e5050611b8150821f17648fd40938bb2176c5f3405580362892016c9cf0e85006e00d89db031200b4049810f02d6015450f81411435015602a8ae282d7276c0c4802d13e20a7c12041418b2e27fc29781b0821f006c4594093804a15e43aa86b70126043c14f8ac90519043e5728d4f15d1024e463876308be326441a402d8312276c04989f1028208bc14f85ab0b2e043c0b586af0eee00b45a7410f88422862064c52f0bc9024e0c489db003615e43a9917f082a27c406483ab0b56024a064c5790eaa1adc46d847b023e08bc3a986ad0b560a7c12687630e5e0eb42418a1f0b56165c4ff8b5101921734087852902ee11b4373869e882b16ac46b80e511b906260c489da8483105420d845704811056469845f193106260128b790b5627fc65e416b8a5e25320a0c16b16a9024e29780c88037024c148801b0312050420d80dd082905060a085790ea645fc25b844d13e112de54e8a9b0af21d4c8bf875513fe2a6444685cd0a7632244c641898036266c00d8189028227c42bc875322fe113650e844d14310eae5b6844d16bd062600d8093004a27fc5528a9d154615e43aa8189052e1734407898c8313009425b8aa4803707bc4ed814113e20a7c0c483ab0836006a1d5c5ab01ca285a0c4cb5502d61d8c22f878a812700940698141012600944d183ab08ca11ac5ae409383de024a0a0c025144d024e269802501a61334049814103122c7c6a68b1c831306245a98d4d169d06260998189085628720a0c093004a034c26984cd143e139458d85150b5617243aa86f90281139622c81330312106c1204189845e45f43b184e5031226e43aa83ad0d6e48b4322409389a62b9456e852f012616ac4ff8c9a899b00945bc8b590a5e13345b144d3804a034c5528a9d096e07bc2978a95152e13364ff84d2896f2a6c6a68a968873119421c41b1823e1d94968847a8037006c4d140d381a62a1406981b11595034e266829915e22a92012c025096e47b406941c98b3229c2069c4b7004a026c50181c909ee034c29189db0b320a6448789790436179a291c59913fe2b2c539892b132614c40c8821b0bca463c349829722ea1a5c57344f78392009425b8b2115ca26a449f84f704361ad40e88b748393009425b85e106ce026c28189db116627c450d811f140628840e4890e89ef026c54e44f583a2149226ac5a1108912de51284b7042314bc10844b793fe059c50c44b183a21a92246c45b02a9114e2298391071a3d52229d13d072a3d6221dc2ab16ce) (ReplayFast.packedGroup 6 0x122c0198ea3014a3d0c05490c90ad2079a02ec39105ce435a01cc0a51e8606e42c38593012236046c28039006e41dc7d480bf080900ce02e80c30066045205ec13b017900ce44190d50c0e029c1ce804d24a601740dc803303022282061c05d079a030c7d481170062220c1118060818706e404a80c301f208d482280ff0f62436486b839b069515a60dc81e103da079483b90c303020772176c1e103ca4c6c86141b985da43541ce81b921b217ac751834b2089080e10190d086971b3c1a542ed85da434c04b85c285db06e486c85eb1d4615a47a19045091613dc1e685890cc2190437184df071a437486b82ed09d6046a05ec0bd1f5117ae0528f4309ee11442f54653880e194607d8fd48c330e5486941b989ee06e4303cf43072a17ae86985d78722206c86b44ef890646e20dcc4ef21aa0f3405280a71d46162486985d7006601840188fa906d606e22ebc4ef0447088c86a4589814a3a8c86a83cd006a088c03044ef89ee025c6c08d8506ca13bc04745698812025c1ca87bf21a513de86d9045079a2b02019cea30fe600cc83b44098722435a1e6c097068e0f3486c8355069e434c3a490d4879b102404b84f7079a434a27bc3571d461146052844f872a3d0a225c38d21ad102632f90d50692434c05284091e8510d60818fd48813025c1c887bf21ad01f6023839121ae0b9c03e831307e63ea203ec31500fa131c83b40bd826604dc05e901283730fcc0dc43c78b7230f4411861486971bb442042b3a3fe10041ec42898d6e15a2096c0a108e604b2068c4590522051425b80d0848f176464741b9898e0c4208cc403023106562e085aa823f00c412341198696102436c86d10869021e1e7845080ab247c43089888037005c01485e10b12006c0da80550232021c15987e103be0f1c2b291ff0bd617a428484f70329015600b8027005246fc60386188037006c00b85890bae17840138029023e015428181b90cce181c2258a9d12462a845528a9f0a5214f42d6868d0ab24f7c0ef866f23f219b40df865305121b14290844f1531112e00b8589005206e43338a210c0e17840d48941128a14f414f8e0708961942303ca73125606a457345898bc201b404b87dd0c0d047e2f585e90a122da427b88df023e162200dc5eb0bd2005c2e3801b09ee2b342c4c5890bc21a2c3d5806d09fa3022170c16105c118be3178262830f0a7c0c347b58b32287a32bc65706b60d3c74e47b38cc60b8c15e86b481b3036450147ad9196239c47e82f311a91eae28585350f561324151855c8f571a3c2ae42a796f62dfc29e8b7c835b05c415381bf035915e62bc8a0c8f5303743d48455127614bc1f247a9895e272405a85db07cb06941f28cea8ec71d8c48747a7979e2adc0d489668f4b0bf445442b1812a0ac23d1c4eb11d91e8628480248f3f347c0c14125824a13323ccc095056235123cbc0630ba205ba134c26907f51e567b490b503da44923c8c87506a222123c7c5bd06e91e1e04788ed0c251e161a091468d030d0c47686808ac712842b147838db60d24442465d8db60ef41a58884895319741a8835722d1065e29c84a9032e13223c0c30316991c8e233872288a311842284481a4560ad424040538a6a139c02981b68eff128422847238b5e318c3bd87228ee716a451e4273808a040c139476d836e347c1e047698b3231423b1c19112f11c0e147870284db24540c8897e80cf16f42ce806704d91d86415881c8eaf054423c87888ea70c1c3a044c38b32130a3a6c3c9083e32023a0c4290b5a0c9c23389348e7b29645418a348e0342b41a88646823f047c57546f9899e02d2362c5990e810836039820c8b6f011c18b4567a3660ed43c5456580522cca2a4c5310b6d03c62d580f1089a059c2a440f181e2134c6984549889a157c07884d30b2e2edc5d985db0eca1bac38385650a91158e235873c8a93159c2e0859701720dfc61a918c81e302d44ff852f0b2e1bac2b385a913ea28e40788b3a834b165c0d285650ac629c2299c5df04090d7e52d80ed146d000e0e1800286b3178426a409f8a6e027a137c5af06bd0656113819484d70aac1374003873a000a02dc05b0df216ac060c2ab101d016e37c84d304d616ac1ac89c90182152402d891a818327241ac89ff0182016c4c240c183220302135c6f909a609ac1ac89c90d8a1c02135c4d3130627944fd853304d51cf61e7845087cb106c1f24737989637440e28d6e8df31be42698a630a5e24ec58386ea8e6b0a3c113924c818303042cb91a5125202d22e6d33d0eaa17642e643838706125a399c42d060613c2269c4fd09a51cae6858cea8e3317742ed8ba317810cf62d485a710c90c36187830d07ce17042f0859f067a12fc2ca46f9889a157a278c59709e21d542e485631a0113c637c84f089a711344ff84d30dd51b7e3f386df1d391c5e43982ab0ab2206238ad2010e1e0eea388c29124991c2668286848d4b0424352470385560b3a380c9ff0dd503c651c811f1169034e0ab80d3064e03c237ec5f7042d13c627886c2801b142c00646fb860624d237bc06f0aa219943d440ab8ab202aa373c395071a3cf236fc7e71d5206fc76040ab81560d32090c53702411abe36186af0f5909360df824c8b6f06441024285823e0f3c14241f1893e1e3c0f844c38612130a2dac5b5155e16cc56245b58b6a)) (q (ReplayFast.packedGroup 6 0x299c4af83271285048e42c8908823f138c531411d80aa356a08cc7bd022b26040b2857881ff05942a085cf052e081c3ae40f98352002207bcbed16960bcc58a40c78a1e01b40098043017b2b5c0894033894214f401940b386c2480203ec913032225f2030c2f90349017622c80f0809319a459b8d24806714b40e8822f030d00c61dc8930801341140048fa9006602f407b84891e8603e48698393026605a433e92750062435402e807c806303dc7a180f921a600cc1c9804d25960a4c01880b321ae36141728049062a116c0e3405da1aa017432f834f00c1017605990d705ba4b9494f80091f52099402e8a911d4500c605990d706f203fc86a834701ee3d0c05e848900123ea401983631d46031c01840ff868e03dc7a180bd0166435c01982dd01f2434c1b590d90806099436c867f018e1d9a02ec05d0179018608190d8806300c40a68060817b02cc86b839b0179031e0998392817b02f486c80091f52122c063811f1d45031e05990d706f20dbc07b80fe817b436c0638115017a03dc32f80ff8f5e3d0a05ed0db018e43540048fa9017a3a8c01880610c6e02cc86b83a30d9d02f605e80fe822b0dac07fd0d301f302cc22540c78166435c44183788167411405990d3259a0ebc1d890d521b60d2456040bb86920e74100840f0cd61b7428040b380123ea405d80b31e8502ee05d836b009a00cc92a820b05ce36141898193058d02ee05d870b21b502ee86c8485018e41140b486830dc602ec39f40c781f23d0c06381330c9d03e60048fa9016702cc82240f780123ea4059c13b0165031e86c80091f523a8c01881aa8187115c18840bb869e047486a40b38c321024061811d01664364822848b01763a8c1b18694818702cc86c90d5208a122c3a88ab30de502ce30c80b3017b00cc1b68b7281673a8c1ca90d3016600bc32083910dc6435c05e881b21b502f639f90448167197c08e840880fb3f54057820080bb100c207843521b101261c88313009a3d0a01dc357024e198201ac69b0935002601d90d5006a43640248033073a0d3c02e86f10dda4b943a58f43005e3a8c07d8fd5080e002202ec03b21aa00d486c8751208900ee01d8f430722031a01dc03300921d2a01ac0350076434c1f9803b21a6012401983930b0201747a14035888200d201dc03b009336146c0803500fa3d0c0198049066d01f601a813309060e54869807d1d46411405980bb829a00ba059c45909321e2c441865e80fb411401a839521a6042486c81330906125c03e90d5069e0e743288169080e002433c407d86c60ca201cc56d0e7900d603e90d3006a436401c8347208a02cc1b180fb21aa3f54203839d00121bb43a84009a47e498c198800901d102ce05990db00fa434c05d80f90bae3d0a05dcea3208a02cc86d807d21a600d486c8039068e04cc2eb8f430ece19fc31e885520ee045405d80b321b601f486980bd006636046c281470e9e1c9426381ff033a1e7c33a81888167411407b803880fb00d486c80c321b641140598fd501f63a8c03e81ae816703fc80980b300fa1daa07fc03b027e113a061d04505f200d401c80c31faa03ec8db83728187030c01d40f980661d2a061c03521b2122c05e81330ece19f433d929f24ea492c3dc839521aa3d0c1da813f202602cc23b93310246467423c816121a21e6c14c87b6806b00e401a836521a901f6099803a806b00e41b580ff1faa0424751839d006635fc6c190d3006a198416c82f10c6e18e49729263072a3d0c03e9013027e1d2a03ec2530816104c05993310c3e08c4252876f077d00ee019807c807300ec01980390e96113c869403b818600e4869844f006636140a3813f029200ec47d40c3818602f422340c3a1b202f44cd803921a600cc8ce80c3027a0e3486b83b11b3e11fa061d0db0b8e436401c90d30066411424381190a0643541a0834306ea005c05085bd00da11a201cc03300a2030c86a80f921b205b486d8403007105b607c80bd21b2266c06190d5069e2864329878f0d5103e605e84470a120c4201cca1906a600e2061c0bd00a215d205ec0bd01f204540618033027903e605e90d901f20d6c07d8ea281f302f486c80c301f243548db90db090a037434a90d721b62d945e8880281f302f486c834f018641142458a1c818702f486c80f921a605b486a83730ca6030a0b6c38d018f46fc86b40c3817a03e4869834721b20f6c06190d506d23a8c0638660818703e48698347017a43641ed841901861b6207cc347017a43641ed803307da0c2c1b783611d46435407c8f4304a21d2a07cc0f90806436c1c891a121ad03e601780c78c7a030e36884310916411205ec3f321a600cc06e807d8e96113a01cc06d1d4500ce27b90450066434c01c8ea30cc218f433f807d0066434c1e680391d46198432086e30c7a19fc82280bd1e86029c86491b90906137c0b690dd057a080a05ed045012a02f203ec4ef02d100e6019845121a500ce82280331d4602a4052804721923d0c01c90d9110643541ce80c300fa04247d4814b006e0bb49e6407da08a00cc7518047014a3d0c01c90d901860db405490c903720f3404a80f904ce031c7ea9013113e01f207cd0c9208a434416988ce818704cc09b813b20263ea41f98ad2807300cc75180a51e86411404a80bd00663a8c0528f430186017401c40c3a08a) (q (ReplayFast.packedGroup 6 0x119c089819d0376088424e822f0846088c0d4897510b214c4102422f8a9225e2111d0f520fa023c41e87628443279450f81a9064e108c874808f21e9044e233828f044e14dc05a87230d7e287a063c0330b1a46748ed811313d902f67cf83551f4900ce2c680bd006620dc51840bd8b1a02f42848a5c817b163405e91db13ce4674534852f0b32060413789fc817b163451f40338b1a28fc019858d233a476c4f38a6900d20604372829f13f901a68ed84970d521df48ce91db00d100ce019858d017a28c4063850f0a12288452e874d0169031e2c68033147d02f606680bc8067033405e80c7044216348ce91db0066044c4aa403380660b3c01980cd23b608bc08b40338442031c8ed858d037600240d4828f125a23fc0198950822706a409f40c7818e08848ce8a450226060449083c90a1e14245138a6305ae186c6364113818e03348ce82210b1a476c6b688bf022e044c3b882311241031e11180cd233a476c08b877d00d301a41c180c6846306a432781bb0aad088e111850f0a12286451e8307147a176429786ba845f0b5405480c68447060420e83c9019a051c233860501c6044a110c375019a168c2c691db0a1e14244ef89e71212276c4f28327017a27741e4841f060e0d741ef40bd8a120dd42c2850f07f620ec1fc85f723b602f416740dd856e0b4202ec0dd00ba07be0f780f080bb03742f2805d0da503762b6822101ba03c2110c0f10e32134c11189c907ca0882111c4d3083614fc17c87190b2e0a4c246807704461b040b383e50dd22ecc1cb8b9e8447088c212852f0829088e295852f176508863b986ea840f13ac1418c3c840715641e342018c4a002a0ffc537033906962be81a483f716a43c941d78a1e1e820e3c5230b6906f60ac88ba8373176c27a41af80e61bda0d5c36f0bc506962c5828682430a4c090419396fe2df4533856316d106465ef8abc8313131c1c98144830f21440de841082db09ec381414b816a05b450e818114b214ac0a587331459052e00c8a550296060452c87a901e1060600c850314a905b600c850514a9051e29e80b4803300640c3816d13c602d4250818114a61af438f86f5028e245a0c0c509003105b600c8509016a128400c8a5302da28b460b87270dfe06040c3c50f143906065168b05147505b604d801882c30abc161401994b2165c00c8c30829b191474c414b89fa294a0a4c8630e8e17f20a3c2d7147504fe0dd8008813302643ab82ca826f1da43aa412d90723252095c4b1016902b615c874711210286284800c813f008400886b9033500ee269803a80a714f42fe877b17dd00ee28484fd14ce00ec02983271485014e28480ad144900ee27e80ad0076027c09b8497068205243c5853500a60d0c0a68029002e4dac24d85091652028401392010836051c10c812d025624ec09f80b50a560b1209fca25027e1b6c1ab8874826f2b64029c0ad0f4500ee04f803b07324b341cd81d68077142427e84d314ce05240a380ad013e014c2ac849700761acc311813705c6052c005863f020a042c0e181a91ce607e472d414b89fa0cec17b81b6826f131c68281b70dbd00ee0a380530ab214d462a84fd0906448c76e803b0302459487384c70386496c8594053829213f404f8535090612542ae805302c2052c09b90e700761c3c8704137826e131c3878e11216504de24181370076418209bc4830076120c8b284a707124b3433a802701423d844d888eb026e40a20a5c1610a6a15740a38edd094e1c3c33a814b1dad058629a855d013e1e2c0a3816107220e347228ed7014e0e4a0b0c50909a6188c05686b3029213f40298147013e058425490eb098e070485b4161829213f402980ad0a12134c359862302da299c241816082db43b40e083572172131c8b541618a12195499593cf0dae1b540b0816c83034a9497293e30c6a42ca0b6cbd30a7a11ba0b0c46b06fe151a0a5c3951c89052604f8c98828f02b404f85350f5e051c263868f092e31540868452828f142426980ad0f5e027c24a8837092e1e2c084810d028e0a848e080951362068c45e4147813e125c0868535094e02b407bc7af08a502b6166809f8a12134c04f845f149e13f45338a43079e1dfc05a409f813e13f422f8509101a0cf42e587550e1a02d43fb88770ff5027e04f816d09a6142429a84fd14ce142c385808f015a11cc23a82c301ee12640a384d70012139c0dd830d00a5051e90b8221220103de27e850b011e299c22c8457026a014c00484d7228a0e447ab40ad89fa142c047809f02da134c0c481810a12299c385845f054e05241938481015a115c24786a7083e451a056c2190cb607ec88091450a3a03da04fc1810a7605b426981890a1220dc140823b0a6a13f4533850b08be167c047818702c2097412f814708e6027c55f9377144a20dc2418191026635b4085814b23f202b48e086b50cee0bfc0734191906e0a542fc848f022211c40314147854e051c35341878a7613f40c084d30a1220dc1408a670a161eec35382a708be051e0a38149064e107c37d41818a1205b42698181030d06262f08509030f13f4621418188e611d4138416d8a762b620a4c149177905a617a91a0829b129c1dd8715074a13220a4c4a1028e2efc32a852b0a7a1a720a3c5ad0b662efa07bc0f7177904fe27c87ac827b0ef41aa86da824f) (ReplayFast.packedGroup 6 0x307c037816300e610042ae86350a76022c025818300f2018c0a1838b2372175414b80ab020e48a44ff853f0cba15cc06b8cd91b56235461488ac81af27fc02e872a8157018c0a1845280f32ad41f4807902860434139825080f31d840058105050219dc17d823b03f200c405884a880972ad42fd819b0e62012c02280630ec2002c0828281015619dc11d82af015e039c33187b3054901ce29a84fd001e1a0460f806f02c60264284803b09a613243428a670b1e2204039855d00f214ec0274079836e01e40a18103021a1f5c1284079846a0b8c31f86b5037e08c2039c58f11020fec03880d680df003c29a84fd0d02142404c807b00761a242698a6700de01e407a8143041601cc2ae91b9037614ec04582230ba903d627e85350d021a24269803b144a299c4c4814b14860c9c211879480e7134c5128a43064e1b7c48f406f94ce1a24010807300de024442487c70fbe21ac0db82a1064e1f9c0f440798bc201ec2cf84bf07ce142401d841b09fa1a242698a67001e307c29a868101320c340e382810fde485c00480f900f2049c29d808b03521fcc193898f028644541628f56813301ec007803b0ab20ad4915808d88f2184a045ca1913fe10cc0b3804f14cd01ee0078c1f0a6a16fc2c1850b0d0217042dc82810b56161401d80790b7e16e453385c10a76182c0dd804f01f20024193829f229101e629a850b0d020a042d587ab00f2131c4408c2d04a101e65338079228a454426b813e80f3299c32a86b30c460c9c84f8ec9038204fa027ca1916fa1284143400f8a6a0d64007850909a60c3c04692170e1e01ea024c04f0299003e01d80790a9e180429a809901160ab428582710bc204bc27e859f055601241ac80650376142407a8963001e041c3ba80aa801f13f40e381630a6a00ec4b1813909921a14269858f001e289420d810d046a18fc17181bf024d04e60e38c2d029228943c188bc81eb022c15584fd007614d428481c70bc204bc2cf850b06b2019435182a901ea04e20b1c3d50c7504e62f38c2d0292068a07ac5e10116167c29a82a9055613f403c854f007602641568509038e06ec1ac86010a161dd405581090292299c51280c50012147c21181908117142c03c803b0a6a153c09785d508f2057c27e822f11da46e40b1835901160194284855905a60b442fb80f507fa0ffc17d841b038e275409c40f580f213f4476822f021603d403181c7029228920b1c38b00da010c2f384dc825f14d41ac807909fa16142c185a30c1a182c2dc85c10a161a4416588ed080215640978c2d029228940b182d305a2041c358416380c6002c0828163015501e629a80790ab9052602e89d480f301e415681690c2d01e60a4869109fa142c8ff834110e601e4138816908c60eea0b4c53502921a4433a88730a1213f41ac81c713fe2c340b4807b00ba0ba20a6c5e1199105262c1861302d21854156887300f200ec29a8359237207f4164817b08a5031647386550189049e4b3897112be049c224896c827322f43c88a24826b260c4bd826712f904ce2178a2c818b04cc5d284cb12be0aac15681bb155e48c43188af6817310fc01940ad895e02b40ce850304da03142fd80b9015a190c91582b5004a04d409c80a30152053209cc5d3014602a432b41358bf600941a38624818b02e405685fb004a12bc2818a0912fe067413680c5122a1ca410d869303960d6c2a140b9806602e415691cd0ab20b6205cc0ad05ca1d5c16b81491a56167414c85e104fe156c0ed85b904da33d4257819d006604d426a80b8826b17ec0128065026a117416383f102710a6613f829905a90b5e13f822b012e024419082998b720a4403285fb0a060b943ab81bb004a02b413684af033a00cc1a391eb05320b9c39382d70dfe1ebc0848b050272238a173c929179a2704431896485cb16e464342dd80660b662e982d2829310ec165814885af12bc0ce87f3122905660ac815b15b50b3e2e9800a840711d42e98496815b0cbc2fd82cf0a5e14dc012844303d6140c101855d0a760b5c4f08a4b060a02b216bc5fb004a255c4b284990e9a115c4a442cf8bf600941e1814a858f0f0c47440698f5e01a205cc5fb004a0d1c25783110a06189407b800a804b294405c82c7004a143c52742c78a161e845b440b9817229244ff84fd1496169c30740b993ee177c29780b90dd50b160f281ed21110af612f84b8854f2f644b581a915750a7e53387a70322118407ccaaf01f2257a14ccba1155203e44ab407b816a22f45278a0100f62622143cb6916fa021c5b842838076117213dc05d0b9d03262cc80c884df110c01942678b521082030c5cd00c2099c45f87a900c20d7c29885c70072348a030c0610a6205d2030c14b04ce109445a814b095e10bc01285310ada018466a4267826603c20d1c1a311be0f0c47942658aa20d3c36f425fa712085a129c29d106509461408452846b1c041ab8646846324e4451816512d908be0db86350d09088e12d8626844312742a441ff995a32bc2fc417f8506141c08d4149869a4732089d0b5069242c2063c4c503fd01f603e8a3c806709fc0194069842e01140bf4033806614240348a3d1226476c4ef919d148a031c4be81490169031e14782270a6e02d429e81f080d3143c063890f00d20f0c0c040c7818e17642878509006616348ed80690302)))) (q (q (ReplayFast.packedGroup 6 0x16746058c2100aa016c9bb40a7805e02342cf85a101320d5c5c74099805e167c2ce85590a22029c017808d0b3e15ec2bb85a106a20d5c1ad8099135e13ec1c3804d062e4ddc0148de105920cac0da4099814e00bc2ce85a10bda1e3470792cb02f6111c00b8566812302440f0802f0bde167c2ce85a10932266c6028d6f03e633ac02a40918b3e078403b85a1013202840488d5a813300bc2ce85a10bde167c2f8810b02aa0c44078805500b2358a048c1f3004a157c08f402f805e016c048802f04f201040504091812214140dd4091815617bc2cf86d301320d94020819d0ab20d1c0488c33001237846f98d5b0382222a048c02f015617bc369809900820d1c164810500b6167c0ce859d00aa02446a88d5f0486333a04cc0410ab22c2404c40ab805e010405885ef0da60da405540b180b60282055c02f059204041b88107161200e66778d991c0238642cd8cbe805f17bc369859d068e167c0208559033a08b49bb80a9005e2c2401c8054805f30846358d75005e4b943b740918b3e16740ce8055014230840858105012102862cf859d033a047204cc59f033a35bc6cc8c4b1c5a0e847084091999e18ac64e408d811a140c510808d0a1202d4050852b012214f404c85ad0f6a0cd408740a1812216b40468509143e1ed405580b50a520282055c1470121028606c810e812302445134099811a14244ff8a1f121e08844bc40918f4202360468019143d0236512827b0eaa12bc2cb89ff04221b0a040ca2d004a2e5c1e181d6804b27fc040801904f61d5403085970122018401280310132052c215808c8133016c0128031145a281402e80fe81232ffc47a408d80b6052c45c80ff141901862d5801900c101ee216813280f334c4361406184f61d54386859700c20abc601845f13fe0204361838f0a562e540988bc680c3018414985f500b6009429b803100f6048404b807903fa0a5c10c814b0b2e09ec3aa875f0d9a27fc046805d0e0a03b4502408d8d860afc2958b44810304dc13d407b80c20a4c2fa80310bc2490c03d8041058621742b2879f00f20f640d08377010501ee29b82931b0e07f2030c597004a09ec3aa802102d613940308d30807327240ba402581e216ac13d8755004a0a34018831f007611642f0829302420c6c2fa8041014612dc0408260804b009401d805d1392165c36184f1061234c2012c03b0b2e1c842fd85250d8617742b58b8d0d7a0092018c0310b7217042d585bf14ce023401e8039094601ec57e85a313d6298452780b5012202641478c89044e14ec0f8891e81330dfc4c481b91401024605a8a6114861d340ea8a24806316e42e085ab0b7e299c1408031027d023601d803880f716e40ca8a348073065401c403d893a12845f24039807216e451a85b91486052c2df8a67007a01ec530408b94ce01ee24e8056807316e401c40798baa0ee430a4073889a1b0a037c7a30ab9013e2e0807280931eec0b0855c803313f428484d314ce00ec00c850909a600f62858c0e8063247c0d489ea804714540ef801524aa097a003cc890046131c0a28007014213f429c887f0311008e285886f0a72089c003802301420a3c28c803b0b3e065c018810d020e1ebc0a281d3033217e4134845c8063142c0248539044e001c27e8031007623b411382bb03c20b8c407847d007a12a2025c7af02890126003850909fa142c29d8a1909a6064a018cb170aa5008e0038227051e14e4208821309fa028443f88aa800f008c29c85e1000e135407840238a72178400384d509fa089c01d859f02a6142c284880f0046071c0c3814b051e299c2ae853b11da00c4231804f018a108c0938049098e06ac1f78264809313f429c82270aba23b42cf8153057607840cb81df133e1ebc25482e3007b02c493640078092146411385390aba142c2a78007041200f411240498b3e0a0c0a9403d83be490c384400f88aa003a011c0c100431424037800f0bc217042cf8023004213041598594804300ec00784fd0b3e012c2e08049004600ec007850b133613f403c80210a6a01ec04b803c8043008455a81b704d6190c0d740798a1601e4008851680f3142c3d78049242e00ec007899b0a6a01ec0548079098219942698649144901e629a80790046170400785e10b3e165415984c880f3142c01185c1001e17842cf80470111008e28585c10bc2167c2c9859100461eac42b80790a9e1564048817d0079008e01d85c10b22012429a802300f6025c04585590119022e28585c1007613f43c3808b098e018c487859f0b2614d4024800f133616442f083c1004601ec04b83e304aa11e4601408b8a6a012401d800f0a16266c2c985910bc2167c27e85c10782008c03d809709a600f46d5822b0aa1008e007801100462ad41e9407b814607f40a882b48093170401d850b09fa003c4cd85e10b3e025415787bb180615640af876d04ee0bec2c8807900f601246d3407b807615442698daa80f30e2c5b9869080e70abc23d8c0280df00ec007850b088d012e2e085e10f1221cc13c876d1b2e1d5a01ec095001e142c01d85091336111c27e82f709a606dc0ee8cd91b5600f40a18abf0cca26ec4e889b7135a176c3c0403d99b2266c22385511022156414089ff0c2a097452c8111019a0f0c5ab803d1431003e28580990a1201ec0078535007617842cf84fd0d02) (q (ReplayFast.packedGroup 6 0x13c02980b4809f292c281802c807f143c046402d805a00fc5288a4f00c21ea4016803f14a2293c030800f149100fe01f8629149d00fe01f802d0bf600345e3403f9982293a016c03f0076292401f8039009e03c42cc8a4f03d6110c05689e10a06294452585d9053a16c4261802d08ae28aa027c0f1007e013c284852f1491013e297804e80bf0c1c046404f80762f2201fc03f0a122924056804f13c2294401c814b116e0ccc51c404f807e142452480ad14a2052c04d85030a1e28ac5258a390ea6023201cc039141100fe0788a4e807300e402d8a4e807300cc221850f011a02e40c08a39145614242818a49149602b4183874114a100be2848a488007166429780c9231e072425e86330ae20932000c08b0006013c0008101021a00bc1b4836f1416017c0358cef1c1e38ac05780ba805f000c02785ed0be200e42cf819d008a0c94083802f04be040405289c30a2600042bb857f056e09dc04840398002000c1b8805f007e01bc54080cd0002013c001802f0b3e17c42ce85ed1ade0da41b78e191c1e015410b80a5020233bc05780bb1c560adc01c84ed046d01be027805f00d7000c086808e80bf00042068b088003000c01785f10bda017c301800080bf2b84001400180061ebc001804f020e0434046803f0bde17c42ce85a102aa017c000806b1a5231ac6b7813b0d562bba035c03f0b3e167402a4001805e327465481ed0001017e2ce8988807f017c1dc85a1004a00bc2f8806b013e00fc5a0406b80be01bc066807b000601ac1dc80a302b623840784091800601ac0278101021a00bc2f8859d09562c8c06e407b811a01ec0278003005e167c2ce810d1ba214443d78ae1099613b46458d6f035a366203dc42715dd01be02780030bde1684037808d021a041c65f849900f501be048804f00de32fc02f845f0b42009429d85ef15fe1264236409186e2000a047c107197d01be083800280bf017c027806f021a000a037ca790295017e02780030bde0434249404f809e017c001836f1bbe0dc46f683691bc217bc2f885a10bda34d42458a2d07ba07fc07d818519b9017e02f87a31bc1017e0468b8b0692377a027c0030bde291c1b8804f1bc213ac0478494809f000c5238371011a167c2d0834904b2377a020c3550119000e001802f0bda157412b85ef000600bc2f6855d077201bc020857f0be2167416886d308f211dc0af804f151e0a046df8ddb00be0022045c02f0bda1572020c04100de0d1c001845f005e167c2f885a10bda1574282833b0a7606dc493820f002a00a40458c211ace0e7495292e506322cba045c59f0b3a168402a802515fe047a020c06f005e0d841b285050bda15742cf859d0b42028407588210aca01040458a470361022e707838d1c4101be045806f187e02345c583491875022e045806f805e17b4037408b811a0d5c046859f0b420c4404540038006024404c8347014e02ac6798cef06d6339433086410dc61cfc66540ab814e02641a380ab06d604146ef8def1a6a1f3433040ab814e02641a380911bda38ac1cf80fd14f232fc1e293ed1521029e0018091182a1bbc6254099812200bc2f6855d0bde16742d087a301321cec6254099811a17bc2ce85a10e762c62045ce0906a230ea02bc4eb0a21000e048802f0bda157429d808b031e000c02b859d0b3e2ed45de86550a41015e2cf8a3d0b42015c2d28af301ca2e1202bc52f0b4200941c28b88800700bc2f6855d0b3e022c2b280a1033a078419d80910a7616742d08099189e375470d8d9d0386000c05584d1014e015c4a940ab8b3e168401285a90b921d543908aff12aa09d44b74099881e0262050c3b70e8902660178dc5187e36341cf89368117024401785ed0aba14ec2cf85f10b3a168404c808b008213b449380eb041e028402a8025023e19642078dc5038a30fa050cd71081e359a045c0e30b3a168405080a70156022c4a940ab805e17b42ae853b01c6028405385a1004a0f442e4875b0e2602ac4a78955093a196420784da8157168401280e301420f4421080a78b3e2462050c02f0bda157429d859f0a961414276808d123216742d080a112a61d344b840a18aee15fc2d085ab04ee0a5c397895503f625ca04cc02f0bda15742cf859d0b4202642a5850509da0234020895b12be251c4ae8961060e169446840998b3a02442cf85a10132256c4af8947004a0f440724099805e16742cf8511012217b42ae85f10082249c075820f01320dac0508d711ace358c1cf92a5253e1062050c59f00f902660178736812317bc20d8491161101c6242814a80bf24f466e40418082017c61081c31aa1017e0e2805e808300bc6178d57038235ea01fc5f1005e08342ce899501e201c2017c559005e167c2ce851101320244017808d0b3e15ec2bb859d0b4201040ce80a109f60c7434a80a718a630846128c45074e01540b88025134a047c6258c330b4a041408586e1182a304416d803f015e48f2053c59f033a00bc2ce80a917061ebc03680172366035415a805b00a90286017804109e6029c0548417045a016c13c80a0814f167c04c802f011a168461f834914fd026601780910b3e16742d08041033a026418880d5026a0152048c59f03c2067404881e1005e02342f7859f0be216742d080a705461ebc63e805906aa03c43528c8a814f078404880a70b3e) (ReplayFast.packedGroup 6 0xe6011801f004200e4288403d804617842e980668073003c04d845c803f007c2e08012803f007c00940378622013a00fc01900ae007405a8023019200dc17c801e806f14a42ed86ba803f003c01680b50032015c00e852917e6008c2ed80c100b2144401c802f083610f4062803718e20a5c00f403980ae008c0648019003a02d400785e10a6e14445fc80790162063c016803d099a022c1b2801705de0ce40c580490d3e14ec2fb8039050a02741fb80ae80b305e400c805700ca008c02c83690a2101663278019003a0164046837100f2114c0808107047a1b6c06583bd110a0c2405c40598032008c2e240578032008c287808d0f0e026c13e919d062205e402c404ba0aa174c835403993f2021c05640358a1e0bf200ac05517f1004e02585b9001e015c2f080230a12005400987990a1e0234312806d009e1784030401580961384025843f009616e400780351a8a05740ac8adb2372008c287862500ae142400a85e116e601aa01ac04b00c6015c158850f0a1201bc1eb83d515ae48a401c8b73006a001201cc0230a1e18942848015998a0234017864f020e0e2c036878307fe00e400a85f30bee07d43de406f8096018c011850f0c4a01bc1fd8107005d01be02585b900ae0ac428785090bc22dcc41d8ad700d7027c0024057809600cc21f805680c3018418b4057809616e402b806b02f2142401985d30f5e0c44229406b8096142402b8311011a008c01985d30401018e21f804a80b303dc16740578a1e012a027c2cf00c5012e00c8023019200745f9852f0096015400380730126028405185df0d5d012e00e852f0046032424e8533014100c68448f3b03ca4252011c503001e0334282803e801f00b400780b5004600c4025861308be00ec00e88a70121012e007802d016a008c018837f018a00dc01d801d0a76152c30886c701921ce438d832d059a0232011c00f016a00ec00e84370046023200fc01f1459008e18284ce803f2814175806e800f203c00380d90a6e089c2ae801f012a0214288854b06f9007e11385370aba14ec00380d90036016400f806b003a0a3c28a81cd076602d200fc0d90046006c00382270a6e0c44223801e80470a3c0038537004a012a00fc55d00ae00ba00dc735051e14dc00f823f0c3a02d406c880f003600b411382bb03c2492496787af248219bc343838124d9007e016801f01b20a3c11380070a6e203c2ae847d0a22152c275854d0046013c98c801b2492490405b402388fa0a3c03480c3012a008a061c08d018612a41f783f510761a6205bc7af016d036605a8c89044e02144078297000e007429d85050192127c13c80a10126067c03940d78d7a023206ac0ab0146023c0a580a10b5e119c0c640d18032017200ec01d14c100de00e8036807b007401e40cd803a2962064c01d14cd015600e805480b3007402c40c5803a128a061c01d01bd02fe00e8128817b007426c40bb803a346a05cc01d043d02c600e880c815f00745c340ad803a2bda055c01d1485028e00e8a12814300745004093803a27aa048c01d1469023e00e8a6e80ff00744c44079803a22f2039c01d123d01be00e88e480bb0074545405b8692427a012c7af0d1e0af200ec4d3004a09ec3aa801d0126165c039402580b6052c0f7802480b70064012806f00ba16ac02d801d08aa283400e85c101fe22e2037c06f04f61d5400e8597139201e2037c0210b55007e00f8366803b09ec996801c803f01ac14885e10bd200b4113871105a20b549679319003e4b340a78107016d01ae6ac88371132001c035805b00b101ae0038899106e0c4403780d10f5e19c2029c41f011900fe1e1808c806f1a5c2ea861514ce117c29d877e806b0fb4326402786060232007c443001e143c28480a6801f143c0074011860a0232007c00f233a080c24b8d59005e05fc3d18027006a0b7c088400f8022467400785b90bc2120c01f8369011a1ebc08387a30f0e1a548e6824509fe081c0358017037a062c6b6813d0f7a02f42ff87bd00a6424c79c903d03c600dc0f3403f8932116424b803f001e050c8ce8107049201fa01fc00f007e14243de403f802200e401f407f8cba00fa029c7bd0dcd00e6089834f06aa42b2008c00f0a120672007c011001e00e42b2817f014230f201cc4ff0a1a1892008c011001e110c01784c7007e0d1c3d2402f80c60dcc0464011801e110c2dc85e1008a126422b808f0fc5003e0078229001e16e4221919d04061424281850f063e0b0c5a18787011a00440368062801f003c055877c801f110c8ce820d0406003c0518473092d003e221919d0efa080c2f985f7041e003c0e782de801f1df422c84570c9e110c281807f0222125c8ce82030c9e16e42f080f3093607ac05f811b001e02340298090802700540098017005e08e41ec8038815717cc37e40a78186126201acc3d08e6189410384f30e92069401a400f8a1a00cc1b9837b05be0c04002400d801e0032000c00107c1027e000812c813300042aa409180021e5a047c0010f3d022e0008124811300043b6407b800205ba037c001063501ae000821c80c3000441c405380020222027c0010bf100e60008594805f005400b84ac803b00b42cb801c805b00e4027802f0059013e027802d13c207ac4fb814b005a02b452885d90ed21ddc1318a38809f245401680ad14a2))) (q (ReplayFast.packedGroup 6 0x1c0008017001a002400980190246019403e829d001e473c68e877713062614390849d01ad00061c58ab523fe100402280010055005e85180250082427c900909c8023006c01a801f0042005c0548b83004a0104008402180c2001429b855d092e0ee42a9401180da19cc89d40098012015c01d400980c229a400481bb001b016401d400980c2248400481a900c200ec02c89ec800b00440108025008244ec00680048043006400e8310803f00d40034011806a018400c801b0076016400b911900221e8c1279147073a001c018913f0542011c00087dd0342416489a84b32775005e00d800701522e0c036913f002e00c43c24011803600642ae8537018e428c01f8980801f11ac0164007801e001c059804f228d003e0078041003e3b1a007d13f00423b32006c02522760ed40389140800f00940118ecc800300a404b8007015202940058019006a0cfc01787dd001e041c00085b700210006003800f020e000400683fe801f006401d8585001e000417e83f6801f001c01a8097005e002c3ee8029067e00642db800f0095004602580630022016c029806880b73ef48b3912120ca3d941ce813b0a35012e025915f0062456a025c041004a455a017c05900ba00ea003c019012e00a401a833f000e029c0174007812a00d404b800b08fe00a419f804b000e12240a5400780b6007c01180068097012c77080251dd1012e00f802322e10046031805f00cd001e0258006801b0034003400f8022003a02dc05b000d01a6008815680cf00440b94065802215e2031c011096901868ce800680bb09f400340598b7a001a02bc5bb000d01560088a0480a30044507404d80222432024c0111419010e0088a14807b00444ec403b86ea001a01cc445000d00ce2218006803b006c41b8036802716b42d78a3e8023001c287800704de00da002c0070a060d0a000c0070a1e001c2fb85f30022142400083750b0a001400e831507ea15940d581168003001c01c85d10002001c28185e90b2601ec00383eb005a115c00584770136116c0198013140e29144ef83231169004e230801311f200c48b8403988ae052a008c011000e00ec0168457001611dc22d8033013617cc28185090d02067401c8055216e009485f403988ca00e201dc007005a115c00584770136140c28481bb054e06744c084e920fd0046005852f000e12bc22d8033013600b42ee845700aa004425e40358a06001a000c0070136001400e85090bd217442878000803b006c34d80368037143c0034005800e143c0038017000a0fec021801b0a060d02002c00702ee0134023845708b60fd400e83750066026c01a80048073177402c8461002a2eda01ac007001611dc019879d0ee200f402b401d800e174408b401b80a200ba003c007007600dc2858007806a00b4055805d000e00742cc8241014100562978048800f028c01c80070036005201cc4fd0071012600886ba80730064003801b0016032405e80bb000e006c02440078016023c2ec800715fa034436580910dfe02ac0a58d3b079200742858038800f0244005800680b718240128e8e80b328fc23583aa80af002c45f814b1162094c45740558af2260408f8123023210e2027c01f1d9100f61de801f10e9001e003807f0076007405a84bb005900e604880d11336009e013862c806f00fc0a540358016023a018c349011900961a7808c80470d44046402186ae023200fc35b0119004e211808c801b142401a4007814200b4068808f000e00345f980a305362fdc055400d8076003457e80d1000e0352006c03b000e052c050808f0146003403c81650c5e02aa007c08d02ae034c25a80ef02e5002e007800b004214244e4400f8042143c0468509003e008c22a83110c4a013c010800f1a56025c287801f00da036c041400f8042178400f864b0526002c293850f0a12003c01287af00d208542ac8229239a0b8461e400f804600842878625003e115428480370119002e00980210a1e02342dc8509003e008c2f0800f08aa0c4413e919d0c4a02240058103007a05043d781090689003e01c80210a12003c018809b010100c602b8039004200c404d897a806300c402a821b0c4202d202bc0390042026c48840558072008404d89f280730084287808d007210a4684802c8073003c0a54021802600e401080bd017e004c01c802100460324024c01d093a01541024039803e115404880bf0032007401184c3019100c601880a3003e03840094031806200e40b68012807300c400f802d08aa143c046800f140a00e41e5814b0ade02d201cc50f0a12023400783c3167d00c628785090046004c38b8039009215e40ce9217051628343ac871f0e521c1c35089ef12ee02d40e884b1019e420c0fb821904b601dc0d9862509ae00c2024c0130e2e142450680130e2e142414587bb0a7600e42bc87590e3e1c1c4f7812b12ed00e60118a0e803f004c00f80230042012402b855900720aac16e8510807300e42f080570132007c14a4057816a003c011801f004201243dd8873011a17144e4829700b2176c02d85790f7a015c08a85610582260c4fd82890d91016e0ce808d0b82026c13e83110f0e016c84e40598bb6003c00f80210f7621cc4e482970b322fe402bc9810af20bac3de4049803e00840244039803e008401c80498a1e005605a80150039) (q (ReplayFast.packedGroup 3 0x400d8a3700be1be2000c001003a12bc00280090bb2006c01a800d053a2fbc2d887790e3a0ae4518805f000500364f385d90029002600580430032002401a805080130074024804d00aa051c000803d05721cb43908274800f0f240298026800b00d40a38a5d028e246c003852f0b3216c40a385d900120a743b282470e8645fc35683ad254a069c93a8545000a2fe40df91c5049608cc0744009828e0142003c147006a279a002c00f1181000602e8001000a00e401b40058066000601a80190036001c00280110002005c009800d001201840918065053a01d40ec8311225e44fc9678025068644ea009c01b0022) (ReplayFast.packedGroup 1 0xe800b0032006c0008911123224842ec891300a60ea2000c01b003a000400c800b145e298c2ec8a3d089a001a000c01d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38902 : (runProg 6 (evenMask 217) (s38902,get4 s38902 0) p38902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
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
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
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
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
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
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h26 h28 h30 h38 h40 h46 h64 h76 h80 h84 h87 h90 h93 h102 h104 h107 h109 h116 h117 h120 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s38902 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4290 u26 26) u90 90),(R Z7299 u80 80),(R u1 Z5 1)⟩,⟨Z1113,(R (R (R Z5338 u26 26) u90 90) u93 93),Z1113,Z1113⟩,⟨Z2193,Z5926,Z2193,Z2193⟩,⟨Z3230,Z6586,Z3230,Z3230⟩⟩,⟨⟨Z287,Z4654,Z7501,Z287⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5429 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6076,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3473,Z6773,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5064 u84 84) u107 107),(R Z7645 u28 28),(R u76 Z580 76)⟩,⟨(R u38 Z1718 38),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u116 Z2695 116),Z6240,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3716,Z6895,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5201 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,(R (R Z5753 u107 107) u109 109),Z1885,Z1885⟩,⟨(R u121 Z2954 121),(R Z6410 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4052 u84 84),Z7060,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4366,Z7347,(R u65 Z29 65)⟩,⟨(R (R (R Z1206 u8 8) u23 23) u56 56),(R (R Z5358 u26 26) u90 90),(R (R (R Z1206 u8 8) u23 23) u56 56),(R (R (R Z1206 u8 8) u23 23) u56 56)⟩,⟨Z2245,Z5974,Z2245,Z2245⟩,⟨Z3320,Z6658,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z331 71),(R Z4909 u84 84),(R Z7525 u28 28),(R u71 Z331 71)⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5450 u117 117),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R u57 Z2518 57),Z6118,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,Z6802,Z3534,Z3534⟩⟩,⟨⟨Z618,(R (R (R Z5087 u26 26) u84 84) u90 90),Z7708,Z618⟩,⟨Z1768,Z5592,Z1768,Z1768⟩,⟨Z2740,Z6278,Z2740,Z2740⟩,⟨Z3776,Z6926,Z3776,Z3776⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5243 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5791 u107 107) u109 109),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6446,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4108 u117 117),Z7088,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4488,(R Z7405 u80 80),(R u65 Z62 65)⟩,⟨Z1355,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z1355,Z1355⟩,⟨(R u76 Z2286 76),Z6004,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3359,Z6720,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z424 65),(R Z4958 u109 109),Z7563,(R u65 Z424 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5498,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2590 116),Z6160,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3609,Z6832,Z3609,Z3609⟩⟩,⟨⟨Z684,(R (R Z5134 u84 84) u117 117),(R Z7745 u28 28),Z684⟩,⟨(R Z1815 u107 107),Z5633,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2839,(R Z6324 u80 80),Z2839,Z2839⟩,⟨Z3825,Z6959,Z3825,Z3825⟩⟩,⟨⟨Z973,(R (R Z5288 u109 109) u117 117),Z973,Z973⟩,⟨(R u40 Z2035 40),(R (R Z5819 u109 109) u117 117),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u121 Z3057 121),(R Z6496 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R Z4170 u84 84),Z7160,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z4598 u107 107),(R Z7461 u80 80),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1375,(R (R Z5406 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2402,Z6036,Z2402,Z2402⟩,⟨Z3422,Z6745,Z3422,Z3422⟩⟩,⟨⟨(R Z491 u90 90),Z5001,Z7605,(R Z491 u90 90)⟩,⟨(R u1 Z1678 1),(R (R Z5524 u93 93) u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2638 u52 52),Z6198,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3658,Z6866,Z3658,Z3658⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5164 u84 84) u107 107),Z7783,(R u71 Z751 71)⟩,⟨(R u116 Z1847 116),(R Z5675 u107 107),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2937 57),Z6368,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3866,Z7009,Z3866,Z3866⟩⟩,⟨⟨Z1076,(R (R (R Z5319 u26 26) u90 90) u109 109),Z1076,Z1076⟩,⟨(R Z2159 u46 46),Z5846,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6542 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨Z4250,Z7232,Z4250,Z4250⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4300 u26 26) u90 90) u117 117),Z7308,(R u1 Z16 1)⟩,⟨Z1119,(R (R (R Z5344 u26 26) u90 90) u109 109),Z1119,Z1119⟩,⟨Z2200,Z5950,Z2200,Z2200⟩,⟨(R Z3234 u64 64),Z6602,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z296 u102 102),Z4672,Z7505,(R Z296 u102 102)⟩,⟨Z1464,(R Z5434 u107 107),Z1464,Z1464⟩,⟨(R u40 Z2463 40),Z6080,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3500,(R Z6782 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5073 u26 26) u84 84) u90 90),Z7661,(R u76 Z587 76)⟩,⟨(R u38 Z1729 38),(R (R Z5568 u93 93) u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6248,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3732,Z6901,Z3732,Z3732⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5206 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5760 u107 107),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2958 121),Z6418,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4060 u26 26) u90 90),(R Z7068 u80 80),(R (R Z4060 u26 26) u90 90),(R (R Z4060 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4402 u93 93),Z7370,(R u65 Z33 65)⟩,⟨(R u120 Z1224 120),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2253,Z5980,Z2253,Z2253⟩,⟨Z3324,Z6672,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z366 71),Z4930,Z7533,(R u71 Z366 71)⟩,⟨Z1585,(R (R Z5473 u107 107) u109 109),Z1585,Z1585⟩,⟨(R u121 Z2542 121),Z6126,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3548,Z6811,Z3548,Z3548⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5101 u84 84),Z7720,(R (R Z625 u5 5) u15 15)⟩,⟨Z1776,Z5610,Z1776,Z1776⟩,⟨(R u62 Z2777 62),(R Z6294 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3783,(R Z6934 u80 80),Z3783,Z3783⟩⟩,⟨⟨Z926,Z5252,Z926,Z926⟩,⟨(R u7 Z1995 7),(R Z5796 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),Z6460,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4124 u84 84),(R Z7097 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4508,(R Z7416 u80 80),(R u65 Z66 65)⟩,⟨Z1361,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1361,Z1361⟩,⟨Z2306,Z6008,Z2306,Z2306⟩,⟨Z3376,Z6731,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4971 u93 93) u109 109),(R Z7578 u28 28),(R u65 Z431 65)⟩,⟨Z1637,(R Z5505 u117 117),Z1637,Z1637⟩,⟨Z2611,Z6172,Z2611,Z2611⟩,⟨Z3615,(R Z6841 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z696,(R (R Z5149 u84 84) u109 109),(R Z7751 u28 28),Z696⟩,⟨(R u40 Z1819 40),Z5646,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2850 u23 23) u56 56),(R Z6336 u80 80),(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,⟨Z3837,(R Z6972 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5299 u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u57 Z2086 57),(R Z5826 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6509,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨(R Z4186 u84 84),(R Z7189 u80 80),(R Z4186 u84 84),(R Z4186 u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4614 u107 107),(R Z7468 u80 80),(R u76 Z182 76)⟩,⟨Z1381,(R (R Z5411 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2412,(R Z6044 u80 80),Z2412,Z2412⟩,⟨Z3428,Z6750,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5029 u109 109),Z7614,(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u65 Z1694 65),(R (R Z5528 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2644 116),Z6206,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3675,Z6878,Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R (R Z5171 u84 84) u109 109),Z7800,(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨(R u116 Z1854 116),(R Z5685 u109 109),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2941 57),Z6376,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3875,Z7018,Z3875,Z3875⟩⟩,⟨⟨Z1082,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1082,Z1082⟩,⟨Z2166,(R Z5864 u117 117),Z2166,Z2166⟩,⟨(R u126 Z3198 126),(R Z6547 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R (R (R Z4258 u26 26) u90 90) u93 93),Z7259,(R (R (R Z4258 u26 26) u90 90) u93 93),(R (R (R Z4258 u26 26) u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4316 u93 93),Z7320,(R u65 Z20 65)⟩,⟨Z1125,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1125,Z1125⟩,⟨Z2208,Z5958,Z2208,Z2208⟩,⟨Z3257,Z6620,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z318 71),(R Z4696 u117 117),(R Z7512 u28 28),(R u71 Z318 71)⟩,⟨(R u126 Z1542 126),(R Z5439 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6100,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3512,(R Z6787 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R (R Z5078 u26 26) u84 84) u90 90),Z7677,(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1759 u102 102),(R (R Z5577 u93 93) u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6258,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3738,Z6918,Z3738,Z3738⟩⟩,⟨⟨Z877,(R Z5222 u93 93),Z877,Z877⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5772,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u121 Z2962 121),Z6425,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4082,(R Z7073 u80 80),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4434 u107 107),Z7385,(R u1 Z37 1)⟩,⟨(R u57 Z1250 57),(R (R Z5377 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2264 u12 12),Z5988,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3337,Z6706,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4939 u26 26) u90 90),Z7542,(R u1 Z392 1)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5480 u107 107),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2566,Z6136,Z2566,Z2566⟩,⟨Z3575,Z6817,Z3575,Z3575⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z5107 u84 84) u93 93) u109 109),(R Z7734 u28 28),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1787 u3 3),(R Z5618 u107 107),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u62 Z2790 62),(R Z6304 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3789,(R Z6939 u80 80),Z3789,Z3789⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5268 u107 107),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u71 Z2018 71),(R Z5802 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),Z6469,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4136 u84 84) u93 93),Z7114,(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4562,(R Z7437 u80 80),(R u65 Z70 65)⟩,⟨(R Z1365 u28 28),(R (R (R Z5396 u26 26) u90 90) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2316 u46 46),Z6020,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3385,Z6735,Z3385,Z3385⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4983 u109 109),(R Z7588 u28 28),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5513 u93 93) u109 109),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2629,Z6180,Z2629,Z2629⟩,⟨Z3627,Z6848,Z3627,Z3627⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5153 u84 84) u117 117),(R Z7758 u28 28),(R Z702 u80 80)⟩,⟨(R u40 Z1825 40),(R Z5664 u109 109),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2868,Z6350,Z2868,Z2868⟩,⟨Z3854,Z6986,Z3854,Z3854⟩⟩,⟨⟨Z1032,(R Z5308 u117 117),Z1032,Z1032⟩,⟨(R u57 Z2099 57),(R Z5831 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u116 Z3106 116),Z6518,(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R Z4200 u93 93),Z7203,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4630 u109 109),(R Z7476 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1390,(R Z5418 u93 93),Z1390,Z1390⟩,⟨(R Z2427 u15 15),Z6052,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3445,Z6756,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z520 76),(R Z5035 u109 109),Z7620,(R u76 Z520 76)⟩,⟨(R u65 Z1701 65),(R Z5550 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2648 116),Z6220,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3691,Z6887,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5188 u84 84) u117 117),Z7827,(R u1 Z814 1)⟩,⟨(R u116 Z1864 116),Z5691,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z2946 57),Z6390,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3879,Z7031,Z3879,Z3879⟩⟩,⟨⟨Z1092,(R (R (R Z5328 u26 26) u90 90) u93 93),Z1092,Z1092⟩,⟨Z2175,Z5878,Z2175,Z2175⟩,⟨(R u126 Z3206 126),(R Z6560 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R (R Z4274 u26 26) u90 90),Z7279,(R (R Z4274 u26 26) u90 90),(R (R Z4274 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4340 u109 109),(R Z7333 u28 28),(R u65 Z25 65)⟩,⟨Z1182,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1182,Z1182⟩,⟨Z2214,Z5966,Z2214,Z2214⟩,⟨(R Z3261 u128 128),Z6638,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4720 u117 117),Z7518,(R u71 Z324 71)⟩,⟨Z1554,(R Z5446 u109 109),Z1554,Z1554⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6108,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3521,(R Z6796 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z599,(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z7693 u28 28),Z599⟩,⟨(R Z1763 u102 102),(R Z5586 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2731,Z6268,Z2731,Z2731⟩,⟨Z3760,(R Z6922 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z909,(R (R Z5231 u93 93) u117 117),Z909,Z909⟩,⟨Z1977,Z5781,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6434,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4092 u109 109),(R Z7078 u80 80),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4466,(R Z7399 u80 80),(R u1 Z41 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2280,Z5996,Z2280,Z2280⟩,⟨Z3352,Z6715,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4946 u26 26) u90 90),Z7551,(R u1 Z405 1)⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z5487 u109 109),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R Z2584 u52 52),Z6144,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3593,Z6823,Z3593,Z3593⟩⟩,⟨⟨Z657,(R Z5125 u84 84),(R Z7740 u28 28),Z657⟩,⟨Z1792,(R (R Z5628 u109 109) u117 117),Z1792,Z1792⟩,⟨(R u126 Z2816 126),(R Z6314 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3805,Z6951,Z3805,Z3805⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5277 u107 107) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2023 71),(R Z5809 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3045 121),Z6480,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7145,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4582,(R (R Z7449 u28 28) u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1370,(R (R Z5401 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u126 Z2390 126),Z6030,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3412,Z6740,Z3412,Z3412⟩⟩,⟨⟨Z473,(R Z4994 u109 109),(R Z7593 u28 28),Z473⟩,⟨(R u1 Z1663 1),(R (R Z5517 u93 93) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2633,Z6188,Z2633,Z2633⟩,⟨Z3647,Z6859,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5158 u84 84) u107 107),Z7770,(R u71 Z745 71)⟩,⟨Z1833,Z5671,Z1833,Z1833⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6360,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3861,(R Z6995 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R (R Z5314 u26 26) u90 90),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R (R Z2131 u107 107) u109 109),Z5838,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6532,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨Z4236,Z7221,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u38 Z266 38),(R Z4644 u109 109),Z7494,(R u38 Z266 38)⟩,⟨(R u76 Z1426 76),(R (R Z5423 u93 93) u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6064 u28 28),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3469,Z6761,Z3469,Z3469⟩⟩,⟨⟨(R Z545 u107 107),(R Z5052 u117 117),Z7637,(R Z545 u107 107)⟩,⟨Z1712,(R (R Z5558 u93 93) u107 107),Z1712,Z1712⟩,⟨Z2658,Z6232,Z2658,Z2658⟩,⟨Z3708,(R Z6891 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5196 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u38 Z1874 38),Z5697,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u121 Z2950 121),Z6404,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3883,Z7055,Z3883,Z3883⟩⟩,⟨⟨Z1103,(R (R (R Z5333 u26 26) u90 90) u93 93),Z1103,Z1103⟩,⟨Z2185,Z5902,Z2185,Z2185⟩,⟨(R (R u126 Z3210 126) u128 128),Z6576,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,⟨(R (R (R Z4282 u26 26) u90 90) u109 109),(R Z7294 u80 80),(R (R (R Z4282 u26 26) u90 90) u109 109),(R (R (R Z4282 u26 26) u90 90) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4292 u26 26) u90 90),(R Z7300 u80 80),(R u1 Z6 1)⟩,⟨Z1114,(R (R Z5340 u26 26) u90 90),Z1114,Z1114⟩,⟨Z2194,Z5930,Z2194,Z2194⟩,⟨Z3231,Z6588,Z3231,Z3231⟩⟩,⟨⟨Z290,(R Z4660 u117 117),(R Z7502 u28 28),Z290⟩,⟨Z1458,(R Z5430 u93 93),Z1458,Z1458⟩,⟨Z2454,Z6077,Z2454,Z2454⟩,⟨Z3475,(R Z6779 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5065 u84 84) u109 109),(R Z7646 u28 28),(R u76 Z581 76)⟩,⟨(R u38 Z1723 38),(R (R Z5564 u93 93) u109 109),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6242,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3719,Z6897,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5202 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,(R Z5754 u107 107),Z1888,Z1888⟩,⟨(R u121 Z2955 121),(R Z6411 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4054,Z7061,Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4392 u93 93) u109 109),(R Z7356 u28 28),(R u65 Z30 65)⟩,⟨(R (R (R Z1207 u8 8) u23 23) u56 56),(R (R (R Z5359 u26 26) u90 90) u117 117),(R (R (R Z1207 u8 8) u23 23) u56 56),(R (R (R Z1207 u8 8) u23 23) u56 56)⟩,⟨Z2247,Z5976,Z2247,Z2247⟩,⟨Z3321,Z6660,Z3321,Z3321⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4919 u84 84),(R Z7527 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1577 u15 15) u23 23),Z5452,(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨(R u57 Z2521 57),Z6120,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3545,(R Z6808 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5090 u84 84),Z7712,(R (R Z620 u5 5) u15 15)⟩,⟨Z1770,Z5596,Z1770,Z1770⟩,⟨Z2741,Z6280,Z2741,Z2741⟩,⟨Z3778,Z6928,Z3778,Z3778⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5246,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z6448,Z3018,Z3018⟩,⟨Z4114,Z7089,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4490,(R Z7412 u80 80),(R u65 Z63 65)⟩,⟨Z1358,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1358,Z1358⟩,⟨(R u76 Z2287 76),Z6005,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3372,Z6723,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),(R Z4962 u117 117),(R Z7568 u28 28),(R u65 Z427 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5499 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2598 116),Z6166,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3610,Z6833,Z3610,Z3610⟩⟩,⟨⟨Z686,(R Z5136 u84 84),(R Z7747 u28 28),Z686⟩,⟨(R Z1816 u107 107),Z5636,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2842,(R Z6326 u80 80),Z2842,Z2842⟩,⟨Z3830,(R Z6961 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z976,(R Z5291 u109 109),Z976,Z976⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z5821 u109 109),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u121 Z3059 121),Z6500,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4172 u84 84),(R Z7173 u80 80),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R Z4602 u107 107),(R Z7462 u80 80),(R (R Z164 u3 3) u8 8)⟩,⟨Z1376,(R (R Z5407 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2403,Z6038,Z2403,Z2403⟩,⟨Z3424,Z6747,Z3424,Z3424⟩⟩,⟨⟨Z493,(R Z5013 u109 109),Z7606,Z493⟩,⟨Z1680,(R Z5525 u93 93),Z1680,Z1680⟩,⟨(R u116 Z2640 116),Z6200,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3663,Z6870,Z3663,Z3663⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5165 u84 84) u109 109),Z7791,(R Z754 u80 80)⟩,⟨Z1848,(R Z5679 u107 107),Z1848,Z1848⟩,⟨(R u57 Z2938 57),Z6370,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3868,Z7010,Z3868,Z3868⟩⟩,⟨⟨Z1077,(R (R Z5320 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2160,Z5852,Z2160,Z2160⟩,⟨(R u62 Z3181 62),(R Z6544 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨Z4252,Z7241,Z4252,Z4252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4306 u26 26) u90 90),Z7309,(R u1 Z17 1)⟩,⟨Z1121,(R (R Z5345 u26 26) u90 90),Z1121,Z1121⟩,⟨Z2204,Z5954,Z2204,Z2204⟩,⟨Z3254,Z6604,Z3254,Z3254⟩⟩,⟨⟨(R Z297 u102 102),Z4676,Z7506,(R Z297 u102 102)⟩,⟨(R Z1469 u30 30),(R Z5435 u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u40 Z2472 40),Z6086,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3501,(R (R Z6783 u28 28) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),Z7667,(R u76 Z588 76)⟩,⟨Z1740,(R Z5570 u93 93),Z1740,Z1740⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6252,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3733,Z6909,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5207 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5761 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2959 121),Z6420,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4064,(R Z7069 u80 80),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4404 u93 93),Z7371,(R u65 Z34 65)⟩,⟨(R u120 Z1228 120),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2254,Z5982,Z2254,Z2254⟩,⟨Z3326,Z6690,Z3326,Z3326⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4933 u117 117),Z7535,(R (R Z386 u80 80) u104 104)⟩,⟨Z1586,(R Z5474 u107 107),Z1586,Z1586⟩,⟨(R u121 Z2548 121),Z6128,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,Z6812,Z3550,Z3550⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5103 u84 84) u93 93),Z7722,(R Z646 u93 93)⟩,⟨Z1777,Z5615,Z1777,Z1777⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6296 u80 80),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3784,(R (R Z6936 u28 28) u80 80),Z3784,Z3784⟩⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z5254 u117 117),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u7 Z1996 7),(R (R Z5798 u107 107) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z6464,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R (R Z4126 u26 26) u84 84) u90 90),Z7100,(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4510,(R Z7417 u80 80),(R u65 Z67 65)⟩,⟨(R Z1362 u28 28),(R (R (R Z5392 u26 26) u90 90) u109 109),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2308,Z6014,Z2308,Z2308⟩,⟨Z3378,Z6732,Z3378,Z3378⟩⟩,⟨⟨Z436,(R Z4977 u93 93),Z7581,Z436⟩,⟨Z1643,(R Z5509 u93 93),Z1643,Z1643⟩,⟨Z2613,(R Z6174 u80 80),Z2613,Z2613⟩,⟨Z3616,(R Z6842 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z699 u80 80),(R Z5150 u84 84),(R Z7753 u28 28),(R Z699 u80 80)⟩,⟨Z1820,(R Z5648 u117 117),Z1820,Z1820⟩,⟨(R u120 Z2856 120),(R Z6338 u80 80),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3839,Z6976,Z3839,Z3839⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5301,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2089 57),(R Z5827 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6510,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨(R (R Z4190 u26 26) u90 90),(R Z7195 u80 80),(R (R Z4190 u26 26) u90 90),(R (R Z4190 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4616 u107 107),(R Z7470 u80 80),(R u76 Z185 76)⟩,⟨Z1384,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1384,Z1384⟩,⟨Z2413,Z6046,Z2413,Z2413⟩,⟨Z3430,Z6751,Z3430,Z3430⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5031 u109 109),Z7615,(R (R Z517 u3 3) u12 12)⟩,⟨(R u65 Z1695 65),(R Z5530 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2645 116),Z6208,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3677,Z6884,Z3677,Z3677⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z5172 u84 84),Z7802,(R (R Z782 u8 8) u15 15)⟩,⟨(R u116 Z1858 116),(R Z5686 u109 109),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2942 57),Z6378,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3876,Z7023,Z3876,Z3876⟩⟩,⟨⟨Z1086,(R (R Z5325 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2167,Z5868,Z2167,Z2167⟩,⟨(R u126 Z3199 126),(R Z6548 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R (R (R Z4260 u26 26) u90 90) u93 93),Z7265,(R (R (R Z4260 u26 26) u90 90) u93 93),(R (R (R Z4260 u26 26) u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4322,(R Z7322 u28 28),(R u65 Z21 65)⟩,⟨Z1126,(R (R Z5350 u26 26) u90 90),Z1126,Z1126⟩,⟨Z2209,Z5960,Z2209,Z2209⟩,⟨(R Z3258 u128 128),Z6626,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4702,Z7514,(R u71 Z319 71)⟩,⟨(R u126 Z1546 126),Z5442,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6102,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3515,(R Z6789 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R Z7688 u28 28),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1760 u102 102),(R Z5580 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2722,Z6260,Z2722,Z2722⟩,⟨Z3754,Z6919,Z3754,Z3754⟩⟩,⟨⟨(R Z885 u26 26),(R Z5223 u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u38 Z1934 38),Z5773,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u121 Z2963 121),Z6426,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4084,(R Z7074 u80 80),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4450,Z7387,(R u1 Z38 1)⟩,⟨(R u57 Z1251 57),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2266 u12 12),(R Z5990 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3339,Z6708,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4940 u26 26) u90 90),Z7546,(R u1 Z398 1)⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5481 u109 109),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R Z2581 u52 52),Z6138,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3579,Z6818,Z3579,Z3579⟩⟩,⟨⟨Z652,(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z7735 u28 28),Z652⟩,⟨(R Z1788 u3 3),(R (R Z5621 u107 107) u117 117),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6308 u80 80),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3792,(R Z6940 u80 80),Z3792,Z3792⟩⟩,⟨⟨Z958,Z5271,Z958,Z958⟩,⟨(R u71 Z2019 71),(R (R Z5803 u107 107) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),Z6471,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4142 u84 84),Z7122,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4564,(R Z7438 u80 80),(R u65 Z71 65)⟩,⟨(R Z1366 u28 28),(R (R Z5397 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2318 u46 46),Z6026,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3386,Z6737,Z3386,Z3386⟩⟩,⟨⟨(R Z462 u12 12),(R Z4987 u117 117),(R Z7589 u28 28),(R Z462 u12 12)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5514 u93 93),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2630,Z6182,Z2630,Z2630⟩,⟨Z3642,Z6849,Z3642,Z3642⟩⟩,⟨⟨Z703,(R Z5155 u84 84),(R Z7765 u28 28),Z703⟩,⟨Z1827,Z5665,Z1827,Z1827⟩,⟨(R (R Z2877 u87 87) u117 117),Z6352,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨Z3858,Z6988,Z3858,Z3858⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5309 u117 117),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u57 Z2100 57),(R (R Z5833 u109 109) u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u116 Z3117 116),Z6520,(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R Z4224 u109 109),(R Z7205 u28 28),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4632 u109 109),(R Z7478 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1391,(R Z5419 u93 93),Z1391,Z1391⟩,⟨Z2435,Z6056,Z2435,Z2435⟩,⟨Z3446,Z6757,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z522 76),Z5040,Z7622,(R u76 Z522 76)⟩,⟨(R u65 Z1703 65),(R (R (R Z5551 u93 93) u107 107) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2649 116),Z6222,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3692,Z6888,Z3692,Z3692⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5189 u84 84) u117 117),Z7837,(R u1 Z817 1)⟩,⟨(R Z1866 u104 104),Z5692,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2947 57),Z6392,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3880,Z7037,Z3880,Z3880⟩⟩,⟨⟨Z1095,(R (R (R Z5330 u26 26) u90 90) u93 93),Z1095,Z1095⟩,⟨Z2177,Z5886,Z2177,Z2177⟩,⟨(R u126 Z3207 126),(R Z6566 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R (R Z4276 u26 26) u90 90),Z7282,(R (R Z4276 u26 26) u90 90),(R (R Z4276 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4342,Z7337,(R u65 Z26 65)⟩,⟨Z1193,(R (R (R Z5355 u26 26) u90 90) u109 109),Z1193,Z1193⟩,⟨Z2242,Z5968,Z2242,Z2242⟩,⟨Z3317,Z6642,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z326 71),Z4730,(R Z7522 u28 28),(R u71 Z326 71)⟩,⟨Z1557,Z5447,Z1557,Z1557⟩,⟨Z2507,(R Z6112 u80 80),Z2507,Z2507⟩,⟨Z3522,Z6798,Z3522,Z3522⟩⟩,⟨⟨Z605,(R (R (R Z5083 u26 26) u84 84) u90 90),Z7699,Z605⟩,⟨(R Z1764 u102 102),Z5588,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2732,Z6269,Z2732,Z2732⟩,⟨Z3762,Z6923,Z3762,Z3762⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5239 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5784 u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6436,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4094,Z7082,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4478 u107 107),(R Z7400 u80 80),(R u1 Z43 1)⟩,⟨Z1341,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1341,Z1341⟩,⟨(R u76 Z2281 76),Z5998,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3353,(R Z6716 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4948 u26 26) u90 90) u117 117),Z7553,(R u65 Z415 65)⟩,⟨Z1606,Z5488,Z1606,Z1606⟩,⟨Z2585,Z6146,Z2585,Z2585⟩,⟨Z3594,Z6825,Z3594,Z3594⟩⟩,⟨⟨Z663,(R Z5128 u84 84),(R Z7741 u28 28),Z663⟩,⟨Z1797,(R Z5630 u109 109),Z1797,Z1797⟩,⟨Z2825,(R Z6316 u80 80),Z2825,Z2825⟩,⟨Z3806,Z6952,Z3806,Z3806⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5283 u107 107),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z2024 u104 104),(R Z5810 u107 107),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3046 121),Z6484,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4160 u84 84) u109 109),Z7146,(R (R Z4160 u84 84) u109 109),(R (R Z4160 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4590 u107 107) u109 109),(R Z7455 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1372,(R (R Z5402 u26 26) u90 90),Z1372,Z1372⟩,⟨(R u126 Z2393 126),Z6031,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3413,Z6741,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z477 76),Z4995,(R Z7594 u28 28),(R u76 Z477 76)⟩,⟨(R u1 Z1666 1),(R Z5520 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),Z6192,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3649,Z6860,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5159 u84 84) u107 107),Z7772,(R u71 Z746 71)⟩,⟨(R u40 Z1836 40),(R (R Z5672 u107 107) u109 109),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6362 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3862,(R Z6997 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5315 u26 26) u90 90),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2136,(R Z5839 u117 117),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6534 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4240 u117 117),Z7223,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z4646 u109 109),Z7495,(R u38 Z267 38)⟩,⟨Z1427,(R Z5425 u93 93),Z1427,Z1427⟩,⟨(R (R Z2450 u107 107) u109 109),Z6068,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3470,(R Z6764 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z574 76),(R Z5053 u117 117),Z7639,(R u76 Z574 76)⟩,⟨(R u38 Z1713 38),(R (R Z5559 u93 93) u109 109),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2665,(R Z6234 u80 80),Z2665,Z2665⟩,⟨Z3710,Z6892,Z3710,Z3710⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5198 u26 26) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u38 Z1876 38),Z5700,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u121 Z2951 121),Z6406,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3884,Z7056,Z3884,Z3884⟩⟩,⟨⟨Z1104,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1104,Z1104⟩,⟨Z2186,Z5906,Z2186,Z2186⟩,⟨Z3211,Z6577,Z3211,Z3211⟩,⟨(R (R (R Z4284 u26 26) u90 90) u109 109),(R Z7295 u80 80),(R (R (R Z4284 u26 26) u90 90) u109 109),(R (R (R Z4284 u26 26) u90 90) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4294 u26 26) u90 90),(R Z7301 u80 80),(R u1 Z7 1)⟩,⟨Z1116,(R (R Z5342 u26 26) u90 90),Z1116,Z1116⟩,⟨Z2196,Z5939,Z2196,Z2196⟩,⟨(R Z3232 u64 64),Z6592,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z294,Z4666,Z7503,Z294⟩,⟨Z1459,Z5431,Z1459,Z1459⟩,⟨(R u40 Z2459 40),Z6078,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3489,(R Z6780 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5069 u84 84) u117 117),(R Z7649 u28 28),(R u76 Z582 76)⟩,⟨(R u38 Z1724 38),(R (R Z5565 u93 93) u109 109),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6244,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3722,Z6898,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5203 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u5 5),(R (R Z5757 u107 107) u117 117),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u121 Z2956 121),(R Z6412 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4056,Z7062,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4396 u93 93),(R Z7359 u28 28),(R u65 Z31 65)⟩,⟨Z1222,(R (R Z5361 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2248,Z5978,Z2248,Z2248⟩,⟨Z3322,Z6664,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4921 u26 26) u90 90),(R Z7530 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1578 u15 15) u23 23),Z5453,(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R u57 Z2522 57),Z6122,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3546,Z6809,Z3546,Z3546⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5093 u84 84) u107 107),Z7714,(R (R Z621 u5 5) u15 15)⟩,⟨Z1771,Z5597,Z1771,Z1771⟩,⟨Z2744,Z6284,Z2744,Z2744⟩,⟨Z3780,(R Z6932 u80 80),Z3780,Z3780⟩⟩,⟨⟨Z917,Z5248,Z917,Z917⟩,⟨(R u7 Z1992 7),(R (R Z5794 u107 107) u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),Z6452,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4116,Z7091,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4492,(R (R Z7413 u28 28) u80 80),(R u65 Z64 65)⟩,⟨Z1359,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1359,Z1359⟩,⟨(R u76 Z2288 76),Z6006,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3373,Z6724,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),Z4965,Z7572,(R u65 Z428 65)⟩,⟨Z1633,Z5501,Z1633,Z1633⟩,⟨(R u116 Z2599 116),Z6168,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3613,Z6835,Z3613,Z3613⟩⟩,⟨⟨Z687,(R Z5137 u84 84),(R Z7748 u28 28),Z687⟩,⟨(R Z1817 u107 107),(R Z5639 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z6328 u80 80),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨Z3833,Z6964,Z3833,Z3833⟩⟩,⟨⟨Z982,(R Z5294 u117 117),Z982,Z982⟩,⟨(R (R u40 (R Z2055 u8 8) 40) u56 56),(R Z5822 u109 109),(R (R u40 (R Z2055 u8 8) 40) u56 56),(R (R u40 (R Z2055 u8 8) 40) u56 56)⟩,⟨(R Z3069 u107 107),Z6506,(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7178 u28 28),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R Z4604 u107 107),(R Z7464 u80 80),(R (R Z165 u3 3) u12 12)⟩,⟨Z1377,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1377,Z1377⟩,⟨Z2404,Z6040,Z2404,Z2404⟩,⟨Z3425,Z6748,Z3425,Z3425⟩⟩,⟨⟨Z509,Z5019,Z7609,Z509⟩,⟨(R u65 Z1689 65),(R Z5526 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2642 116),Z6202,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3668,Z6871,Z3668,Z3668⟩⟩,⟨⟨Z774,(R (R (R Z5168 u84 84) u109 109) u117 117),Z7797,Z774⟩,⟨(R u116 Z1852 116),(R Z5680 u109 109),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z2939 57),Z6372,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3873,Z7012,Z3873,Z3873⟩⟩,⟨⟨Z1079,(R (R Z5321 u26 26) u90 90),Z1079,Z1079⟩,⟨(R Z2161 u46 46),(R Z5858 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6545 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨(R (R Z4254 u26 26) u90 90),Z7242,(R (R Z4254 u26 26) u90 90),(R (R Z4254 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4308 u26 26) u90 90),Z7314,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1123,(R (R Z5346 u26 26) u90 90),Z1123,Z1123⟩,⟨Z2206,Z5956,Z2206,Z2206⟩,⟨Z3255,Z6606,Z3255,Z3255⟩⟩,⟨⟨(R Z298 u102 102),(R Z4680 u117 117),Z7508,(R Z298 u102 102)⟩,⟨(R Z1470 u30 30),Z5437,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6090,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3503,(R Z6785 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5075 u26 26) u84 84) u90 90),Z7674,(R u76 Z592 76)⟩,⟨Z1746,(R Z5571 u93 93),Z1746,Z1746⟩,⟨(R u116 Z2706 116),(R Z6254 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3735,Z6910,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z856 65),Z5210,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5762 u109 109),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u121 Z2960 121),Z6422,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4068 u93 93),(R Z7070 u80 80),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4408 u93 93) u117 117),Z7377,Z35⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5375 u26 26) u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2256,Z5984,Z2256,Z2256⟩,⟨Z3328,Z6698,Z3328,Z3328⟩⟩,⟨⟨Z387,Z4935,Z7539,Z387⟩,⟨Z1589,(R Z5476 u107 107),Z1589,Z1589⟩,⟨(R Z2556 u117 117),(R Z6130 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3572,Z6814,Z3572,Z3572⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5105 u84 84) u93 93),Z7727,(R (R Z649 u93 93) u109 109)⟩,⟨Z1779,Z5616,Z1779,Z1779⟩,⟨(R u62 Z2781 62),(R Z6300 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3786,(R Z6937 u80 80),Z3786,Z3786⟩⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5256,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u7 Z1997 7),(R Z5800 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),Z6466,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R (R Z4128 u26 26) u84 84) u90 90),Z7101,(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4554 u107 107),(R Z7428 u80 80),(R u65 Z68 65)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z6016,Z2310,Z2310⟩,⟨Z3382,(R Z6733 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z440,(R Z4978 u93 93),Z7582,Z440⟩,⟨(R Z1654 u128 128),(R Z5511 u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2625,(R Z6176 u80 80),Z2625,Z2625⟩,⟨Z3619,(R Z6844 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z700 u80 80),(R Z5151 u84 84),(R Z7755 u28 28),(R Z700 u80 80)⟩,⟨Z1822,(R Z5649 u117 117),Z1822,Z1822⟩,⟨(R u120 Z2857 120),(R Z6340 u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3840,Z6978,Z3840,Z3840⟩⟩,⟨⟨Z1023,Z5305,Z1023,Z1023⟩,⟨(R u57 Z2091 57),(R (R Z5828 u109 109) u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6511,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R (R Z4192 u26 26) u90 90),(R Z7196 u80 80),(R (R Z4192 u26 26) u90 90),(R (R Z4192 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4618 u107 107),(R Z7471 u80 80),(R Z190 u84 84)⟩,⟨Z1388,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1388,Z1388⟩,⟨(R Z2423 u15 15),Z6048,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3441,Z6752,Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z5032 u109 109) u117 117),Z7617,(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u65 Z1698 65),(R Z5531 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2646 116),Z6212,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3689,Z6885,Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z5176 u84 84),Z7812,(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1859,Z5687,Z1859,Z1859⟩,⟨(R u57 Z2943 57),Z6380,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3877,Z7024,Z3877,Z3877⟩⟩,⟨⟨Z1088,(R (R Z5326 u26 26) u90 90),Z1088,Z1088⟩,⟨Z2171,(R Z5871 u117 117),Z2171,Z2171⟩,⟨(R u126 Z3204 126),(R Z6554 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R (R Z4262 u26 26) u90 90),Z7266,(R (R Z4262 u26 26) u90 90),(R (R Z4262 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4334 u107 107),Z7326,(R u65 Z22 65)⟩,⟨Z1127,(R (R Z5351 u26 26) u90 90),Z1127,Z1127⟩,⟨Z2210,Z5962,Z2210,Z2210⟩,⟨(R Z3259 u128 128),Z6628,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4706,Z7515,(R u71 Z320 71)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5444,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6104,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3517,Z6794,Z3517,Z3517⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R Z7690 u28 28),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1761 u102 102),(R (R Z5582 u93 93) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2723,Z6262,Z2723,Z2723⟩,⟨Z3756,Z6920,Z3756,Z3756⟩⟩,⟨⟨Z887,(R (R Z5227 u93 93) u109 109),Z887,Z887⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5775 u117 117),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u121 Z2964 121),Z6427,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4086 u107 107),(R Z7075 u80 80),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4454 u117 117),Z7392,(R u1 Z39 1)⟩,⟨(R u121 Z1276 121),(R (R Z5380 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2267 u12 12),(R Z5992 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3341,Z6713,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4943 u26 26) u90 90) u107 107),Z7548,(R u1 Z401 1)⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z5483 u109 109),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R Z2582 u52 52),Z6140,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3589,(R Z6819 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z653,(R (R Z5114 u84 84) u93 93),(R Z7737 u28 28),Z653⟩,⟨(R Z1790 u3 3),(R Z5624 u107 107),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6310 u28 28) u80 80),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3801,(R Z6942 u80 80),Z3801,Z3801⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z5273 u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2021 71),(R Z5805 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),Z6472,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4144 u84 84),(R Z7131 u28 28),(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4566,(R (R Z7446 u28 28) u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1368,(R (R Z5398 u26 26) u90 90),Z1368,Z1368⟩,⟨(R Z2320 u46 46),Z6028,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3388,(R Z6738 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z467 76),Z4989,(R Z7590 u28 28),(R u76 Z467 76)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5515 u93 93),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2631,Z6184,Z2631,Z2631⟩,⟨Z3644,Z6850,Z3644,Z3644⟩⟩,⟨⟨(R Z704 u80 80),(R Z5156 u84 84),(R Z7767 u28 28),(R Z704 u80 80)⟩,⟨(R u40 Z1829 40),Z5666,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6356,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3859,(R Z6993 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5312,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u121 Z2117 121),(R (R Z5834 u109 109) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u128 128),Z6522,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨Z4226,(R Z7217 u28 28),Z4226,Z4226⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4636 u109 109) u117 117),Z7489,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1392,(R Z5421 u93 93),Z1392,Z1392⟩,⟨Z2437,Z6060,Z2437,Z2437⟩,⟨Z3447,Z6758,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z525 76),(R Z5043 u117 117),Z7627,(R u76 Z525 76)⟩,⟨(R u65 Z1704 65),(R (R Z5552 u93 93) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z6224,Z2651,Z2651⟩,⟨Z3696,Z6889,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5193 u26 26) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1871,(R Z5694 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2948 57),Z6398,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3881,Z7047,Z3881,Z3881⟩⟩,⟨⟨(R Z1098 u30 30),(R (R (R (R Z5331 u26 26) u90 90) u93 93) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2180,Z5890,Z2180,Z2180⟩,⟨(R u126 Z3208 126),(R Z6568 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R (R (R Z4278 u26 26) u90 90) u107 107),Z7287,(R (R (R Z4278 u26 26) u90 90) u107 107),(R (R (R Z4278 u26 26) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4348,Z7339,(R u65 Z27 65)⟩,⟨(R (R Z1203 u8 8) u23 23),(R (R Z5356 u26 26) u90 90),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨Z2243,(R Z5970 u80 80),Z2243,Z2243⟩,⟨Z3318,Z6644,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4905 u26 26) u84 84) u90 90),(R Z7523 u28 28),(R u71 Z327 71)⟩,⟨Z1560,Z5448,Z1560,Z1560⟩,⟨(R u57 Z2509 57),Z6114,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z6799,Z3524,Z3524⟩⟩,⟨⟨Z606,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z7705,Z606⟩,⟨Z1765,(R Z5589 u107 107),Z1765,Z1765⟩,⟨Z2735,Z6271,Z2735,Z2735⟩,⟨Z3763,Z6924,Z3763,Z3763⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5241,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5788,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6438,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4100,Z7084,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4480 u107 107),(R Z7403 u80 80),(R u1 Z44 1)⟩,⟨Z1352,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1352,Z1352⟩,⟨(R u76 Z2283 76),Z6000,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3355,Z6717,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4950 u26 26) u90 90),Z7556,(R u65 Z418 65)⟩,⟨Z1614,Z5492,Z1614,Z1614⟩,⟨(R Z2586 u52 52),Z6148,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3596,(R Z6829 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5130 u84 84) u109 109),(R Z7742 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1813 u107 107),(R Z5631 u109 109),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2836,(R Z6318 u80 80),Z2836,Z2836⟩,⟨Z3823,Z6953,Z3823,Z3823⟩⟩,⟨⟨(R Z969 u87 87),(R Z5284 u107 107),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u40 (R u38 Z2031 38) 40),(R (R Z5812 u107 107) u117 117),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u121 Z3048 121),Z6492,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4162 u84 84),Z7148,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4594 u107 107),(R Z7457 u80 80),Z141⟩,⟨Z1373,(R (R Z5403 u26 26) u90 90),Z1373,Z1373⟩,⟨(R (R Z2396 u102 102) u109 109),Z6032,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3415,Z6742,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z479 76),Z4996,(R Z7596 u28 28),(R u76 Z479 76)⟩,⟨(R u1 Z1672 1),(R Z5522 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u52 52),(R Z6194 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3651,Z6863,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5161 u84 84) u107 107) u117 117),Z7776,(R u71 Z748 71)⟩,⟨(R Z1842 u52 52),(R Z5673 u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6364 u28 28),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨Z3863,Z7002,Z3863,Z3863⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5317 u26 26) u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2151,Z5842,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6536 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨Z4246,Z7224,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4648 u109 109),Z7497,(R (R Z268 u5 5) u8 8)⟩,⟨(R u76 Z1430 76),(R Z5426 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2451 u109 109),Z6070,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3471,Z6767,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z575 76),Z5056,(R Z7643 u28 28),(R u76 Z575 76)⟩,⟨Z1714,(R (R Z5560 u93 93) u109 109),Z1714,Z1714⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6236 u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3712,Z6893,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1877 38),(R Z5703 u117 117),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u121 Z2952 121),Z6408,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3885,(R Z7058 u28 28),Z3885,Z3885⟩⟩,⟨⟨Z1105,(R (R (R Z5335 u26 26) u90 90) u93 93),Z1105,Z1105⟩,⟨Z2187,Z5918,Z2187,Z2187⟩,⟨Z3228,Z6579,Z3228,Z3228⟩,⟨(R (R Z4286 u26 26) u90 90),(R (R Z7297 u28 28) u80 80),(R (R Z4286 u26 26) u90 90),(R (R Z4286 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4298 u26 26) u90 90) u117 117),(R Z7303 u80 80),(R u1 Z15 1)⟩,⟨Z1118,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1118,Z1118⟩,⟨Z2198,Z5942,Z2198,Z2198⟩,⟨(R Z3233 u64 64),Z6600,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z295 u102 102),Z4670,Z7504,(R Z295 u102 102)⟩,⟨Z1461,Z5433,Z1461,Z1461⟩,⟨Z2461,Z6079,Z2461,Z2461⟩,⟨Z3498,(R Z6781 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z586 76),(R Z5072 u84 84),Z7654,(R u76 Z586 76)⟩,⟨Z1726,(R Z5567 u93 93),Z1726,Z1726⟩,⟨(R u116 Z2700 116),Z6246,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3729,Z6900,Z3729,Z3729⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5759 u107 107),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2957 121),Z6416,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4058 u26 26) u90 90),Z7064,(R (R Z4058 u26 26) u90 90),(R (R Z4058 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4400 u93 93),Z7364,(R u65 Z32 65)⟩,⟨(R u120 Z1223 120),(R (R Z5362 u26 26) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2250,Z5979,Z2250,Z2250⟩,⟨Z3323,Z6670,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z363 71),(R Z4929 u109 109),Z7532,(R u71 Z363 71)⟩,⟨(R (R Z1579 u15 15) u23 23),Z5472,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u121 Z2541 121),Z6124,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3547,Z6810,Z3547,Z3547⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R (R Z5094 u84 84) u109 109),Z7719,(R (R Z623 u5 5) u15 15)⟩,⟨Z1773,(R Z5608 u107 107),Z1773,Z1773⟩,⟨Z2772,Z6292,Z2772,Z2772⟩,⟨Z3782,(R Z6933 u80 80),Z3782,Z3782⟩⟩,⟨⟨Z919,(R Z5249 u107 107),Z919,Z919⟩,⟨(R u7 Z1993 7),(R (R Z5795 u107 107) u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),(R Z6456 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4120,Z7096,Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4494,(R Z7415 u80 80),(R u65 Z65 65)⟩,⟨Z1360,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1360,Z1360⟩,⟨(R Z2289 u107 107),Z6007,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3375,Z6725,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),(R Z4967 u93 93),Z7574,(R u65 Z430 65)⟩,⟨Z1634,Z5502,Z1634,Z1634⟩,⟨(R u116 Z2602 116),Z6170,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3614,(R Z6840 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z695,(R (R Z5148 u84 84) u107 107),(R Z7750 u28 28),Z695⟩,⟨Z1818,Z5642,Z1818,Z1818⟩,⟨(R (R Z2849 u23 23) u56 56),(R Z6334 u80 80),(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,⟨Z3835,Z6965,Z3835,Z3835⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5296,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2083,(R (R Z5824 u109 109) u117 117),Z2083,Z2083⟩,⟨Z3071,Z6508,Z3071,Z3071⟩,⟨(R Z4184 u84 84),Z7182,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R (R Z4608 u107 107) u117 117),(R Z7465 u80 80),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨Z1379,(R (R Z5410 u26 26) u90 90),Z1379,Z1379⟩,⟨Z2407,(R Z6042 u80 80),Z2407,Z2407⟩,⟨Z3427,(R Z6749 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5027 u107 107),Z7612,(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u65 Z1692 65),(R Z5527 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2643 116),Z6204,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3670,Z6873,Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R (R Z5170 u84 84) u109 109),Z7799,(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1853,(R Z5681 u109 109),Z1853,Z1853⟩,⟨(R u57 Z2940 57),Z6374,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3874,Z7016,Z3874,Z3874⟩⟩,⟨⟨Z1080,(R (R Z5322 u26 26) u90 90),Z1080,Z1080⟩,⟨Z2164,(R Z5859 u117 117),Z2164,Z2164⟩,⟨(R u126 Z3197 126),(R Z6546 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R (R Z4256 u26 26) u90 90),(R Z7251 u28 28),(R (R Z4256 u26 26) u90 90),(R (R Z4256 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4310 u26 26) u90 90),Z7316,(R u65 Z19 65)⟩,⟨Z1124,(R (R Z5347 u26 26) u90 90),Z1124,Z1124⟩,⟨Z2207,Z5957,Z2207,Z2207⟩,⟨Z3256,Z6614,Z3256,Z3256⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23),Z4692,Z7511,(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u15 15) u23 23)⟩,⟨(R u126 Z1541 126),Z5438,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2481,Z6092,Z2481,Z2481⟩,⟨Z3505,(R Z6786 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5076 u26 26) u84 84) u90 90),Z7675,(R (R u76 Z593 76) u80 80)⟩,⟨Z1758,(R Z5576 u93 93),Z1758,Z1758⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6256 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3737,Z6911,Z3737,Z3737⟩⟩,⟨⟨Z864,Z5220,Z864,Z864⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z5766 u109 109),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u121 Z2961 121),Z6424,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4076,(R (R Z7072 u28 28) u80 80),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4416 u93 93),Z7384,(R u1 Z36 1)⟩,⟨(R u57 Z1248 57),(R (R Z5376 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,Z5986,Z2259,Z2259⟩,⟨Z3333,Z6700,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4937 u26 26) u90 90),Z7540,(R u1 Z389 1)⟩,⟨Z1598,(R Z5479 u107 107),Z1598,Z1598⟩,⟨Z2560,(R Z6132 u28 28),Z2560,Z2560⟩,⟨Z3574,Z6815,Z3574,Z3574⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z5106 u84 84) u93 93) u107 107),(R Z7733 u28 28),(R (R Z650 u93 93) u109 109)⟩,⟨Z1782,(R (R Z5617 u107 107) u109 109),Z1782,Z1782⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6302 u80 80),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3787,(R Z6938 u80 80),Z3787,Z3787⟩⟩,⟨⟨(R (R Z942 u3 3) u23 23),Z5257,(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨(R u71 Z2016 71),(R Z5801 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3030 57),Z6468,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4132 u84 84),Z7112,(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4560 u109 109),(R Z7430 u80 80),(R u65 Z69 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5395 u26 26) u90 90) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2313,Z6018,Z2313,Z2313⟩,⟨Z3384,Z6734,Z3384,Z3384⟩⟩,⟨⟨Z447,Z4979,Z7584,Z447⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5512 u93 93) u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2626,Z6178,Z2626,Z2626⟩,⟨Z3620,(R Z6847 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z701 u80 80),(R Z5152 u84 84),(R Z7756 u28 28),(R Z701 u80 80)⟩,⟨(R u40 Z1823 40),(R Z5663 u107 107),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u120 Z2859 120),(R Z6348 u80 80),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3841,Z6985,Z3841,Z3841⟩⟩,⟨⟨Z1028,Z5306,Z1028,Z1028⟩,⟨(R u57 Z2095 57),(R Z5830 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6512,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨Z4196,(R Z7199 u80 80),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4624 u109 109),(R Z7475 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1389,(R (R Z5417 u26 26) u90 90),Z1389,Z1389⟩,⟨(R Z2425 u15 15),Z6050,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3443,Z6753,Z3443,Z3443⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5034 u109 109),Z7619,(R (R Z519 u3 3) u15 15)⟩,⟨(R u65 Z1700 65),(R Z5549 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2647 116),Z6218,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3690,(R Z6886 u80 80),Z3690,Z3690⟩⟩,⟨⟨Z811,(R Z5182 u84 84),Z7820,Z811⟩,⟨(R u116 Z1860 116),Z5688,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2945 57),Z6386,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3878,Z7026,Z3878,Z3878⟩⟩,⟨⟨Z1089,(R (R (R Z5327 u26 26) u90 90) u93 93),Z1089,Z1089⟩,⟨Z2173,Z5874,Z2173,Z2173⟩,⟨(R u126 Z3205 126),(R Z6558 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R (R Z4266 u26 26) u90 90),Z7275,(R (R Z4266 u26 26) u90 90),(R (R Z4266 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4336 u107 107),Z7332,(R u65 Z23 65)⟩,⟨Z1128,(R (R Z5353 u26 26) u90 90),Z1128,Z1128⟩,⟨Z2212,Z5964,Z2212,Z2212⟩,⟨(R Z3260 u128 128),Z6632,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4716 u117 117),Z7516,(R u71 Z322 71)⟩,⟨Z1553,(R Z5445 u107 107),Z1553,Z1553⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6106,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3519,Z6795,Z3519,Z3519⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z7691 u28 28),(R (R u76 Z598 76) u80 80)⟩,⟨Z1762,(R (R Z5583 u93 93) u117 117),Z1762,Z1762⟩,⟨Z2729,Z6264,Z2729,Z2729⟩,⟨Z3757,Z6921,Z3757,Z3757⟩⟩,⟨⟨Z897,(R Z5230 u93 93),Z897,Z897⟩,⟨(R (R u38 Z1949 38) u46 46),Z5777,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6428,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4088 u107 107),(R Z7076 u80 80),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4462,(R Z7398 u80 80),(R u1 Z40 1)⟩,⟨(R u121 Z1277 121),(R (R Z5381 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2279,Z5994,Z2279,Z2279⟩,⟨Z3351,Z6714,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4944 u26 26) u90 90) u109 109),Z7549,(R u1 Z404 1)⟩,⟨(R Z1604 u87 87),(R Z5486 u109 109),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R Z2583 u52 52),Z6142,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3591,Z6820,Z3591,Z3591⟩⟩,⟨⟨Z654,(R (R Z5119 u84 84) u109 109),(R Z7738 u28 28),Z654⟩,⟨(R Z1791 u3 3),(R Z5625 u109 109),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6312 u28 28) u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3803,Z6947,Z3803,Z3803⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5275,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2022 71),(R Z5806 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3034 57),Z6478,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4150 u84 84),Z7139,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4570,(R (R Z7447 u28 28) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1369,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1369,Z1369⟩,⟨(R u126 Z2386 126),Z6029,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,Z6739,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z470 76),Z4992,(R Z7591 u28 28),(R u76 Z470 76)⟩,⟨Z1659,(R Z5516 u93 93),Z1659,Z1659⟩,⟨Z2632,Z6186,Z2632,Z2632⟩,⟨Z3645,Z6856,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5157 u84 84) u107 107) u109 109),Z7769,(R u71 Z742 71)⟩,⟨(R u40 Z1831 40),Z5670,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u120 Z2908 120),Z6358,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3860,(R Z6994 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R (R (R Z5313 u26 26) u90 90) u93 93),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u121 Z2119 121),(R Z5837 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3124,Z6524,Z3124,Z3124⟩,⟨Z4228,Z7220,Z4228,Z4228⟩⟩⟩,⟨⟨⟨Z247,(R Z4642 u109 109),(R Z7491 u28 28),Z247⟩,⟨Z1393,(R (R Z5422 u93 93) u107 107),Z1393,Z1393⟩,⟨(R (R Z2448 u107 107) u109 109),(R Z6062 u28 28),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3458,Z6760,Z3458,Z3458⟩⟩,⟨⟨Z531,(R Z5047 u117 117),(R Z7633 u28 28),Z531⟩,⟨Z1706,(R (R Z5557 u93 93) u107 107),Z1706,Z1706⟩,⟨Z2656,Z6230,Z2656,Z2656⟩,⟨Z3707,Z6890,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5195 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1873 38),Z5696,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u121 Z2949 121),Z6400,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3882,Z7054,Z3882,Z3882⟩⟩,⟨⟨(R Z1101 u30 30),(R (R (R (R Z5332 u26 26) u90 90) u93 93) u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2183,Z5898,Z2183,Z2183⟩,⟨(R u126 Z3209 126),Z6572,(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨(R (R (R Z4280 u26 26) u90 90) u107 107),(R Z7293 u80 80),(R (R (R Z4280 u26 26) u90 90) u107 107),(R (R (R Z4280 u26 26) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4356 u117 117),(R Z7343 u28 28),(R u65 Z28 65)⟩,⟨(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R Z5357 u26 26) u90 90),(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R (R Z1205 u8 8) u23 23) u56 56)⟩,⟨Z2244,(R Z5972 u80 80),Z2244,Z2244⟩,⟨Z3319,Z6652,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4907 u84 84) u93 93),(R Z7524 u28 28),(R u71 Z329 71)⟩,⟨Z1566,Z5449,Z1566,Z1566⟩,⟨(R u57 Z2512 57),Z6116,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,Z6800,Z3525,Z3525⟩⟩,⟨⟨Z609,(R (R (R Z5086 u26 26) u84 84) u90 90),Z7706,Z609⟩,⟨Z1766,Z5591,Z1766,Z1766⟩,⟨Z2738,Z6272,Z2738,Z2738⟩,⟨Z3775,Z6925,Z3775,Z3775⟩⟩,⟨⟨(R Z913 u84 84),Z5242,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5790 u107 107) u109 109),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6440,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4104,Z7087,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4486,(R Z7404 u80 80),(R u1 Z45 1)⟩,⟨Z1353,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1353,Z1353⟩,⟨(R u76 Z2284 76),Z6002,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3357,Z6719,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4951 u26 26) u90 90),Z7561,(R u65 Z421 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5493,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2589 116),Z6154,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3608,Z6831,Z3608,Z3608⟩⟩,⟨⟨Z683,(R Z5132 u84 84),(R Z7744 u28 28),Z683⟩,⟨Z1814,Z5632,Z1814,Z1814⟩,⟨Z2837,(R Z6322 u80 80),Z2837,Z2837⟩,⟨Z3824,Z6955,Z3824,Z3824⟩⟩,⟨⟨Z971,(R Z5285 u109 109),Z971,Z971⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5816 u107 107),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u121 Z3055 121),(R Z6494 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4168 u84 84),Z7154,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z4596 u107 107),(R Z7458 u80 80),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z1374,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1374,Z1374⟩,⟨Z2401,Z6034,Z2401,Z2401⟩,⟨Z3417,Z6744,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z481 76),Z5000,Z7599,(R u76 Z481 76)⟩,⟨(R u1 Z1677 1),(R (R Z5523 u93 93) u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2637 u52 52),(R Z6196 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3656,Z6865,Z3656,Z3656⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5163 u84 84) u107 107),Z7778,(R u71 Z749 71)⟩,⟨Z1846,(R Z5674 u107 107),Z1846,Z1846⟩,⟨(R u57 Z2933 57),Z6366,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3864,Z7003,Z3864,Z3864⟩⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z5318 u26 26) u90 90) u107 107),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2157 u46 46),Z5845,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6538 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨Z4248,(R Z7228 u28 28),Z4248,Z4248⟩⟩⟩,⟨⟨⟨Z285,Z4650,Z7498,Z285⟩,⟨(R u76 Z1439 76),(R (R Z5427 u93 93) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2452 u107 107),Z6074,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3472,Z6772,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z576 76),(R Z5063 u84 84),(R Z7644 u28 28),(R u76 Z576 76)⟩,⟨(R u38 Z1717 38),(R (R Z5561 u93 93) u109 109),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u116 Z2694 116),Z6238,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3713,Z6894,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1879 38),Z5707,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z2953 121),(R Z6409 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3886,Z7059,Z3886,Z3886⟩⟩,⟨⟨Z1108,(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),Z1108,Z1108⟩,⟨Z2188,Z5922,Z2188,Z2188⟩,⟨Z3229,Z6580,Z3229,Z3229⟩,⟨(R (R Z4288 u26 26) u90 90),(R Z7298 u80 80),(R (R Z4288 u26 26) u90 90),(R (R Z4288 u26 26) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38902 ok38902)
