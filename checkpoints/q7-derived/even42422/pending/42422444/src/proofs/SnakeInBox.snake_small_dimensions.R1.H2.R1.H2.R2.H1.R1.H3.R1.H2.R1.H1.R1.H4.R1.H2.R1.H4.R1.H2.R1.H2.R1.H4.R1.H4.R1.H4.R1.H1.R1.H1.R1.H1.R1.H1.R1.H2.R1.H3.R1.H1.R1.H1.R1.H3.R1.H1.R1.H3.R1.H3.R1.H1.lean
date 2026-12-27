import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s30144 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9060286522) (lf 155653) (lf 155653)) (node (lf 95668988559498) (lf 112155958018100) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 1130500272888872972) (lf 7449731143) (lf 7449731143)) (node (lf 206716307144792) (lf 855785093665898508) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 6346382602072256233604) (lf 136347495645195) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 1035927976699183158) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51133398212635) (lf 1130511270421233712) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522845) (lf 891813893100847152) (lf 3522845) (lf 3522845))) (node (node (lf 100065692762246) (lf 918820093004709916) (lf 100065692762246) (lf 100065692762246)) (node (lf 4228309039) (lf 9150503900445091135552) (lf 4228309039) (lf 4228309039)) (node (lf 130307497681093) (lf 10066591766) (lf 130307497681093) (lf 130307497681093)) (lf 3440973)) (node (node (lf 53330676293661) (lf 1008900880974020652) (lf 53330676293661) (lf 53330676293661)) (node (lf 126457663250566) (lf 1117004865827848268) (lf 126457663250566) (lf 126457663250566)) (node (lf 130307430383788) (lf 15570649130) (lf 130307430383788) (lf 130307430383788)) (lf 3359103))) (node (node (node (lf 1204363) (lf 105562444988480) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 7114276916) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223437) (lf 1130525562327777302) (lf 6510223437) (lf 6510223437)) (node (lf 2105595) (lf 1044946174157078548) (lf 2105595) (lf 2105595))) (node (node (lf 1433735) (lf 774704904928591900) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 1116998268757737530) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1130522266477199422) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 1071971072872398928) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897477251082) (lf 9150593952646429409308) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691389105) (lf 9150611986836148224064) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219110) (lf 90170288537626) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3318163)) (node (node (lf 11476983971) (lf 94565114232876) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1026943867054456922) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315529777) (lf 108864402407486) (lf 7315529777) (lf 7315529777)) (lf 1035913683047514123))) (node (node (node (lf 11074183301) (lf 9060433992) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 1035927976698921014) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 138000118136864) (lf 1728659) (lf 1728659)) (node (lf 141303889002688) (lf 7969885235038023893014) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1204243) (lf 819740899860201500) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 123151745466426) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690018337) (lf 1130534363252768862) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359035) (lf 1071984269159415896) (lf 3359035) (lf 3359035))) (node (node (lf 10478164982626875818004) (lf 1116987273641361452) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13356277955) (lf 123151745499208) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 12751192096) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359083)) (node (node (lf 94569074278532) (lf 918834384642424884) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928820162629) (lf 1117019159479009382) (lf 59928820162629) (lf 59928820162629)) (node (lf 13651122103079349665842) (lf 15570878534) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1008900883591462956))) (node (node (node (lf 1269899) (lf 112157300195339) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 1035927976699035702) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 1130500274633703462) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326221) (lf 999917870841004064) (lf 3326221) (lf 3326221))) (node (node (lf 1220629) (lf 8412580074508629049372) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 1117019159478976570) (lf 34638576115755) (lf 34638576115755)) (node (lf 6913040483) (lf 9932374036) (lf 6913040483) (lf 6913040483)) (lf 3227973)) (node (node (lf 2080595991) (lf 1008900880973905964) (lf 2080595991) (lf 2080595991)) (node (lf 15369543875) (lf 1035940071327055948) (lf 15369543875) (lf 15369543875)) (node (lf 13355938164705535279146) (lf 118758262374436) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3375481)) (node (node (lf 3288653861) (lf 105557948629044) (lf 3288653861) (lf 3288653861)) (node (lf 130306155323533) (lf 16845717546) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147495) (lf 7453160222693544607756) (lf 8121147495) (lf 8121147495)) (lf 126450682724363)))) (node (node (node (node (lf 286739) (lf 112159514787898) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 1035940071326974004) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 138001058529300) (lf 14966989007) (lf 14966989007)) (node (lf 136905775325369) (lf 7453376395475658784780) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7527046286980775231620) (lf 125351439925259) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 9150593966940080570422) (lf 3691421747) (lf 3691421747)) (node (lf 12765570287955625001034) (lf 1130525564072607792) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277089) (lf 1044949474571059248) (lf 3277089) (lf 3277089))) (node (node (lf 5972877333) (lf 1026906483659030556) (lf 5972877333) (lf 5972877333)) (node (lf 105565935550638) (lf 1035933474257289280) (lf 105565935550638) (lf 105565935550638)) (node (lf 128108474179749) (lf 96767089967126) (lf 128108474179749) (lf 128108474179749)) (lf 3359063)) (node (node (lf 1335331) (lf 1116987273641525292) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 7114276950) (lf 48933703852103) (lf 48933703852103)) (node (lf 909415) (lf 118759067680816) (lf 909415) (lf 909415)) (lf 3473791))) (node (node (node (lf 1597587) (lf 105558888153099) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 123152416636980) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 1130494776270176282) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105533) (lf 8191048005539336503318) (lf 2105533) (lf 2105533))) (node (node (lf 1695919) (lf 864776894657495068) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 123151745351738) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087639) (lf 1130514570432561222) (lf 6376087639) (lf 6376087639)) (node (lf 3457325) (lf 8191327250706466537534) (lf 3457325) (lf 3457325))) (node (node (lf 711654513434574986) (lf 9150620974244193681436) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 141300197695665) (lf 112156226453576) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608643239) (lf 12349292570) (lf 128108608643239) (lf 128108608643239)) (lf 3490145)) (node (node (lf 15235113123) (lf 94565114265644) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 125351439925338) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 202317522141232) (lf 15570812990) (lf 202317522141232) (lf 202317522141232)) (lf 94561490010123))) (node (node (node (lf 1105927) (lf 126450682888199) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 864791189785149494) (lf 3154468903) (lf 3154468903)) (node (lf 14564237461) (lf 138002265882656) (lf 14564237461) (lf 14564237461)) (node (lf 3285391) (lf 101165404782618) (lf 3285391) (lf 3285391))) (node (node (lf 3422740499) (lf 864776894657544220) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322647) (lf 136347495612474) (lf 135802505322647) (lf 135802505322647)) (node (lf 12986944728738600517712) (lf 84671790792716) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506491)) (node (node (lf 103914386186381) (lf 7527091331768779194412) (lf 103914386186381) (lf 103914386186381)) (node (lf 13624729795) (lf 136347495645256) (lf 13624729795) (lf 13624729795)) (node (lf 136355080093924) (lf 13959299104) (lf 136355080093924) (lf 136355080093924)) (lf 3506539)) (node (node (lf 1026915284114751620) (lf 1026920777309929524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947140) (lf 138000118751274) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023603) (lf 15570911306) (lf 2023603) (lf 2023603)) (lf 3892740107))) (node (node (node (lf 42334217805837) (lf 123154362794070) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 918834385582129206) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 1130517866820010022) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260687) (lf 828759099465662500) (lf 3260687) (lf 3260687))) (node (node (lf 10537312403) (lf 85767678918684) (lf 10537312403) (lf 10537312403)) (node (lf 1414164371814629402) (lf 105559156654144) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789635) (lf 96766955749396) (lf 15369789635) (lf 15369789635)) (lf 3342663)) (node (node (lf 6375596055) (lf 864785691287486508) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 1026932871938129996) (lf 15369543813) (lf 15369543813)) (node (lf 7315742821) (lf 12349390886) (lf 7315742821) (lf 7315742821)) (lf 3473785)) (node (node (lf 19864616996) (lf 1008911876090232884) (lf 19864616996) (lf 19864616996)) (node (lf 1062963875027697804) (lf 16845930564) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974935) (lf 7453178237092054122508) (lf 974935) (lf 974935)) (lf 136347495333899)))) (node (node (node (node (lf 1106053) (lf 126450682773515) (lf 1106053) (lf 1106053)) (node (lf 11068532859376786292772) (lf 123151745466420) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714443) (lf 1130493676490096662) (lf 16040714443) (lf 16040714443)) (node (lf 136904835801273) (lf 8781559983183671934988) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1187975) (lf 136347495776267) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 105557948629050) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287405265141786) (lf 138002266783818) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309863) (lf 999903583229689918) (lf 3309863) (lf 3309863))) (node (node (lf 153937533648916) (lf 1008892084881145884) (lf 153937533648916) (lf 153937533648916)) (node (lf 105015575691422) (lf 1026926274868363328) (lf 105015575691422) (lf 105015575691422)) (node (lf 1044961022799544484) (lf 108861718052886) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3359067)) (node (node (lf 3422871587) (lf 8412634126500250615852) (lf 3422871587) (lf 3422871587)) (node (lf 1477229061658452036) (lf 123152416637014) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 16040902830) (lf 13154844740) (lf 16040902830) (lf 16040902830)) (lf 85765799510027))) (node (node (node (lf 2483134469) (lf 105562445135936) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 126450951569460) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912791199888) (lf 1130507970409906202) (lf 114912791199888) (lf 114912791199888)) (node (lf 7986733119) (lf 7305703369191469744150) (lf 7986733119) (lf 7986733119))) (node (node (lf 5435957261) (lf 85767947190300) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 136347495497786) (lf 101717107957927) (lf 101717107957927)) (node (lf 123160269275294) (lf 1130525565817438282) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424565) (lf 1044949476047454278) (lf 3424565) (lf 3424565))) (node (node (lf 1286173) (lf 864785690750517292) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151792) (lf 112157300195400) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 135805324288199) (lf 114359544709146) (lf 135805324288199) (lf 135805324288199)) (lf 3391845)) (node (node (lf 55528894275619) (lf 9150593961442522431532) (lf 55528894275619) (lf 55528894275619)) (node (lf 113263322349706) (lf 136347495776346) (lf 113263322349706) (lf 113263322349706)) (node (lf 958547) (lf 118760409858116) (lf 958547) (lf 958547)) (lf 864785690750451723))) (node (node (node (lf 1237127) (lf 7114129419) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 8486367065097252634678) (lf 7449468967) (lf 7449468967)) (node (lf 14094467220) (lf 1130496975964553252) (lf 14094467220) (lf 14094467220)) (node (lf 3482023) (lf 7969885237237047148570) (lf 3482023) (lf 3482023))) (node (node (lf 10403094675) (lf 1008892084880883740) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 136347495645242) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025179345) (lf 96766418878476) (lf 123710025179345) (lf 123710025179345)) (lf 3350935)) (node (node (lf 103364630364300) (lf 8412535047308448284716) (lf 103364630364300) (lf 103364630364300)) (node (lf 15235375299) (lf 1117015860944044104) (lf 15235375299) (lf 15235375299)) (node (lf 16644907236) (lf 15972810784) (lf 16644907236) (lf 16644907236)) (lf 3408241)) (node (node (lf 88859811120685952352403462) (lf 4832313396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114897932) (lf 9933070356) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859795) (lf 122060286967896) (lf 1859795) (lf 1859795)) (lf 4832264199))) (node (node (node (lf 81000834017453136398098442) (lf 126453166162006) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4362477613) (lf 100061598629942) (lf 4362477613) (lf 4362477613)) (node (lf 8120901719) (lf 138001058709546) (lf 8120901719) (lf 8120901719)) (node (lf 3408153) (lf 1044931881579446308) (lf 3408153) (lf 3408153))) (node (node (lf 3691175955) (lf 1035913683047874588) (lf 3691175955) (lf 3691175955)) (node (lf 12953559197) (lf 105560230395968) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 108861583835156) (lf 1876069) (lf 1876069)) (lf 3490121)) (node (node (lf 14966579355) (lf 8265006130714777223212) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 8412724216084984234060) (lf 56630687899719) (lf 56630687899719)) (node (lf 893005) (lf 118758396592166) (lf 893005) (lf 893005)) (lf 3219847)) (node (node (lf 58827831877675) (lf 112155286896692) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 14496473176) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 7010501415318493364236) (lf 7986667575) (lf 7986667575)) (lf 864791188308672523)))) (node (node (node (node (lf 1597573) (lf 9329000506) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 136347495612468) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 138001058545686) (lf 1712209) (lf 1712209)) (node (lf 1121531562716496056) (lf 101165002129428) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1302667) (lf 774704903586414620) (lf 1302667) (lf 1302667)) (node (lf 1387172460461703204) (lf 1008911876090232890) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321741) (lf 138004682702958) (lf 6510321741) (lf 6510321741)) (node (lf 3457321) (lf 999907981276201030) (lf 3457321) (lf 3457321))) (node (node (lf 50031738724379) (lf 1116978477548650524) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028256) (lf 8412724209487914467392) (lf 175926223028256) (lf 175926223028256)) (node (lf 56631493189671) (lf 122055857782806) (lf 56631493189671) (lf 56631493189671)) (lf 3490139)) (node (node (lf 11208532131) (lf 94564040491052) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 1117018059967332438) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 14497022040) (lf 131407076245678) (lf 131407076245678)) (lf 85770967253020))) (node (node (node (lf 4630814725) (lf 5771952135) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486540) (lf 100060390441014) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 1130525562596212762) (lf 1728595) (lf 1728595)) (node (lf 210014640521278) (lf 972878684648833046) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 11879456909) (lf 1116978477548339228) (lf 11879456909) (lf 11879456909)) (node (lf 135802505339063) (lf 1035940071326974010) (lf 135802505339063) (lf 135802505339063)) (node (lf 14966964382) (lf 127557308424272) (lf 14966964382) (lf 14966964382)) (node (lf 3359031) (lf 8191327257303536304202) (lf 3359031) (lf 3359031))) (node (node (lf 51129237069845) (lf 94564040212524) (lf 51129237069845) (lf 51129237069845)) (node (lf 5033730115) (lf 125351037157448) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 11006148640) (lf 135805189808295) (lf 135805189808295)) (lf 3359079)) (node (node (lf 6778429477) (lf 9150620983040286703660) (lf 6778429477) (lf 6778429477)) (node (lf 44535388921869) (lf 9150621011627589025888) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 111063962566726) (lf 974899) (lf 974899)) (lf 918828891043889196))) (node (node (node (lf 221195) (lf 112156226453515) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 100061330079798) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 1130517866685792292) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 122058139484192) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 864776895194464284) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 1117015860944044090) (lf 12886417590) (lf 12886417590)) (node (lf 140752589668568) (lf 122055186694156) (lf 140752589668568) (lf 140752589668568)) (lf 3473729)) (node (node (lf 2214846491) (lf 94562832302124) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 136347495776328) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 12349374500) (lf 61030076604459) (lf 61030076604459)) (lf 3539313)) (node (node (lf 1035923583015338118) (lf 123151745237044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871749) (lf 16845586458) (lf 130305886871749) (lf 130305886871749)) (node (lf 991349) (lf 15973810286) (lf 991349) (lf 991349)) (lf 9060401204))) (node (node (node (lf 95118293049477) (lf 123154631229530) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 100062672371766) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120901705) (lf 1130517867088445482) (lf 8120901705) (lf 8120901705)) (node (lf 3277083) (lf 1044957170347261988) (lf 3277083) (lf 3277083))) (node (node (lf 5838921751) (lf 918820091930968092) (lf 5838921751) (lf 5838921751)) (node (lf 4362592315) (lf 8265060184905422045248) (lf 4362592315) (lf 4362592315)) (node (lf 107598678076771388835266596) (lf 122055723565076) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260747)) (node (node (lf 999903581552459926) (lf 9150449846254446313516) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821735768159698950) (lf 1026932872340865100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315497005) (lf 12349423658) (lf 7315497005) (lf 7315497005)) (lf 3441021)) (node (node (lf 90068884532267569981440010) (lf 125351037042740) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 2056424) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 7453250294686092181516) (lf 2039929) (lf 2039929)) (lf 100062672109575))))) (node (node (node (node (node (lf 286725) (lf 4832313355) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 112156226453556) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1130514566540247052) (lf 7449862223) (lf 7449862223)) (node (lf 141303956299961) (lf 972878683977744396) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 7526974222789667537028) (lf 1035951066443415563) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105564995960976) (lf 100062672404534) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232909905995) (lf 1130512369932877872) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178785) (lf 127555698294832) (lf 3178785) (lf 3178785))) (node (node (lf 100066162565254) (lf 9150503880653881835548) (lf 100066162565254) (lf 100066162565254)) (node (lf 96111964126363120197550110) (lf 105559156768832) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 125909316706469) (lf 90170020102166) (lf 125909316706469) (lf 125909316706469)) (lf 3457357)) (node (node (lf 4362346513) (lf 1026915279751938092) (lf 4362346513) (lf 4362346513)) (node (lf 1035941177349128326) (lf 123151745499222) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 12349472816) (lf 1957999) (lf 1957999)) (lf 3383707))) (node (node (node (lf 1335435) (lf 918839886160166976) (lf 1335435) (lf 1335435)) (node (lf 103915460059277) (lf 136347495645236) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510223433) (lf 1130534358420930582) (lf 6510223433) (lf 6510223433)) (node (lf 2056429) (lf 1044957169273520148) (lf 2056429) (lf 2056429))) (node (node (lf 1695879) (lf 9150359765465805717532) (lf 1695879) (lf 1695879)) (node (lf 30239992635415) (lf 112155286896698) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690034775) (lf 999903578733396030) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 127557845844056) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897410068490) (lf 1026906484061798428) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197744825) (lf 9150620994035402981440) (lf 141300197744825) (lf 141300197744825)) (node (lf 13208400242012120989734) (lf 91269800181786) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3375457)) (node (node (lf 12013854883) (lf 1116987273641639980) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 1035951066443415642) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 202317522370640) (lf 111063425695806) (lf 202317522370640) (lf 202317522370640)) (lf 85769020735495))) (node (node (node (lf 13221666949) (lf 6040387595) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 100062672142390) (lf 3288719399) (lf 3288719399)) (node (lf 14564352197) (lf 138000520839200) (lf 14564352197) (lf 14564352197)) (node (lf 3195139) (lf 8191291199919214952470) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 819740900128636956) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 125351037157434) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332689952801) (lf 138004683096174) (lf 53332689952801) (lf 53332689952801)) (lf 3391803)) (node (node (lf 10478164982626875817996) (lf 819749694074175532) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13624713411) (lf 125351037190216) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266164902) (lf 13153894432) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391851)) (node (node (lf 125355869642914) (lf 100061329932340) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388872717) (lf 2056309) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 130855172161606) (lf 2056439) (lf 2056439)) (lf 1008900880973791243))) (node (node (node (lf 1400971) (lf 1117004865827602439) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 100062672257078) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 1130507971215212582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162383) (lf 127557845057568) (lf 3162383) (lf 3162383))) (node (node (lf 3556941843) (lf 8486367050803601473564) (lf 3556941843) (lf 3556941843)) (node (lf 34638576115739) (lf 136347495776314) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181475939) (lf 90169885884436) (lf 7181475939) (lf 7181475939)) (lf 3342661)) (node (node (lf 4228112411) (lf 1026915279751823404) (lf 4228112411) (lf 4228112411)) (node (lf 15369609413) (lf 112157300277324) (lf 15369609413) (lf 15369609413)) (node (lf 13355929156955920744490) (lf 15570599972) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3408249)) (node (node (lf 162730942447652) (lf 918839882200645684) (lf 162730942447652) (lf 162730942447652)) (node (lf 130305886822541) (lf 16845766704) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147479) (lf 6272586616372495335436) (lf 8121147479) (lf 8121147479)) (lf 7113965575)))) (node (node (node (node (lf 548883) (lf 5771837451) (lf 548883) (lf 548883)) (node (lf 59926403964965) (lf 112157300195380) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040730831) (lf 1130507970007253012) (lf 16040730831) (lf 16040730831)) (node (lf 141303956185305) (lf 7969885229540465754124) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 253963) (lf 1117018060974129252) (lf 253963) (lf 253963)) (node (lf 3959857203) (lf 1026920777712959542) (lf 3959857203) (lf 3959857203)) (node (lf 12765570287955625000986) (lf 1071953476190060592) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293473) (lf 8191327243009885143088) (lf 3293473) (lf 3293473))) (node (node (lf 5972959255) (lf 1035913683047989276) (lf 5972959255) (lf 5972959255)) (node (lf 105565935550622) (lf 105560230510656) (lf 105565935550622) (lf 105565935550622)) (node (lf 130307497435301) (lf 12349259798) (lf 130307497435301) (lf 130307497435301)) (lf 3408215)) (node (node (lf 2617548835) (lf 918828887755554860) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 136347495645270) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960551) (lf 122057602613296) (lf 7449960551) (lf 7449960551)) (lf 3506559))) (node (node (node (lf 1597603) (lf 105562445103168) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 1117015860944044084) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556881) (lf 1130496975293464602) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941693) (lf 101165136347158) (lf 1941693) (lf 1941693))) (node (node (lf 7600842271574581133446) (lf 85766739230748) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 125351037042746) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087583) (lf 1130517868967493702) (lf 6376087583) (lf 6376087583)) (node (lf 3522861) (lf 7674755370644922777670) (lf 3522861) (lf 3522861))) (node (node (lf 86871888846986) (lf 1116978477548781596) (lf 86871888846986) (lf 86871888846986)) (node (lf 869299194305118384) (lf 1008918473160097864) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 135805726957799) (lf 104463939911706) (lf 135805726957799) (lf 135805726957799)) (lf 3514795)) (node (node (lf 8338730055520019054755) (lf 1116987273641672748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 1117018059967332442) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 202317387923504) (lf 108864805060676) (lf 202317387923504) (lf 202317387923504)) (lf 94567328546860))) (node (node (node (lf 188423) (lf 126452897726536) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 864791190053584950) (lf 4228243499) (lf 4228243499)) (node (lf 14497235140) (lf 114357061681184) (lf 14497235140) (lf 14497235140)) (node (lf 3293443) (lf 855785094605422618) (lf 3293443) (lf 3293443))) (node (node (lf 5570224147) (lf 85766739279900) (lf 5570224147) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 123151745499194) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12986944728738600517664) (lf 9395503116) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522875)) (node (node (lf 103914386137229) (lf 819749695953223724) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161600707) (lf 1026943867054456904) (lf 14161600707) (lf 14161600707)) (node (lf 15638249700) (lf 14496235552) (lf 15638249700) (lf 15638249700)) (lf 3539307)) (node (node (lf 125355869642884) (lf 100062672109620) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344237589254090412032012) (lf 138000521404464) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056419) (lf 118761215164496) (lf 2056419) (lf 2056419)) (lf 9328607284))) (node (node (node (lf 80999653353768227677749252) (lf 123151745466379) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 401455) (lf 8265060179407863906358) (lf 401455) (lf 401455)) (node (lf 6510288983) (lf 1071947978631921702) (lf 6510288983) (lf 6510288983)) (node (lf 3293455) (lf 7010555471708161441828) (lf 3293455) (lf 3293455))) (node (node (lf 10537312389) (lf 85767947354140) (lf 10537312389) (lf 10537312389)) (node (lf 1414164371814563866) (lf 1008911876090298432) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789603) (lf 12349243412) (lf 15369789603) (lf 15369789603)) (lf 3408201)) (node (node (lf 6375858207) (lf 7527136367765052981292) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878448541828) (lf 1035940071327088716) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742797) (lf 107763280150566) (lf 7315742797) (lf 7315742797)) (lf 3506553)) (node (node (lf 1400875) (lf 1026926274868150324) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 16845946950) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974903) (lf 8191048000041778364428) (lf 974903) (lf 974903)) (lf 136348770959412)))) (node (node (node (node (lf 1138821) (lf 7114014727) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786292748) (lf 125351037157428) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972615) (lf 1130494776001740822) (lf 14966972615) (lf 14966972615)) (node (lf 1153058410315186392) (lf 8191327223218675843084) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1302673) (lf 774704901304713244) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 918839882200645690) (lf 12282388643) (lf 12282388643)) (node (lf 6510321755) (lf 138002669437008) (lf 6510321755) (lf 6510321755)) (node (lf 3375401) (lf 1071961177267748926) (lf 3375401) (lf 3375401))) (node (node (lf 153937533730838) (lf 1026906483659063324) (lf 153937533730838) (lf 153937533730838)) (node (lf 1581121) (lf 1035933474257322048) (lf 1581121) (lf 1581121)) (node (lf 1062975421309026468) (lf 111060741341206) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391835)) (node (node (lf 6644097059) (lf 8486421102795223040044) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 1117015860944044118) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 13289062470) (lf 131407076245678) (lf 131407076245678)) (lf 85771235573788))) (node (node (node (lf 4630618117) (lf 1008911876090232843) (lf 4630618117) (lf 4630618117)) (node (lf 6936768500368374268044) (lf 1117019159478976564) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322190992) (lf 1130512368456482842) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7449862207) (lf 8191147084731138834454) (lf 7449862207) (lf 7449862207))) (node (node (lf 3288604689) (lf 1008892084880834588) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957911) (lf 112156226453562) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034212510) (lf 1130534361910591562) (lf 15034212510) (lf 15034212510)) (node (lf 3473717) (lf 1044957172628963398) (lf 3473717) (lf 3473717))) (node (node (lf 18143888236565) (lf 94562832252972) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231119024) (lf 1117004865827602504) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 135805324288167) (lf 118757591285786) (lf 135805324288167) (lf 135805324288167)) (lf 3424613)) (node (node (lf 3557138469) (lf 1026915280154820652) (lf 3557138469) (lf 3557138469)) (node (lf 1679437) (lf 1026943867457142880) (lf 1679437) (lf 1679437)) (node (lf 958515) (lf 122058944790596) (lf 958515) (lf 958515)) (lf 864785695783780396))) (node (node (node (lf 1368199) (lf 9329000520) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 864791191127326774) (lf 7449600047) (lf 7449600047)) (node (lf 14497120404) (lf 1130500274499485732) (lf 14497120404) (lf 14497120404)) (node (lf 3514795) (lf 127554354970656) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 1026906483658801180) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1026943867054456890) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345441489) (lf 12349177868) (lf 141302345441489) (lf 141302345441489)) (lf 3375425)) (node (node (lf 846763051944411276) (lf 819749697295401004) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8338874188302428700867) (lf 125351439925320) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030211084363) (lf 91270471270436) (lf 61030211084363) (lf 61030211084363)) (lf 3441009)) (node (node (lf 127005875298467) (lf 112155286782004) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 16845537300) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 15571026008) (lf 1859763) (lf 1859763)) (lf 9060286516))) (node (node (node (lf 95118293082253) (lf 7114244107) (lf 95118293082253) (lf 95118293082253)) (node (lf 532529) (lf 1008906378532274230) (lf 532529) (lf 532529)) (node (lf 66526963769417) (lf 1130507971483648042) (lf 66526963769417) (lf 66526963769417)) (node (lf 3424537) (lf 8781442902787499622436) (lf 3424537) (lf 3424537))) (node (node (lf 5838659603) (lf 85769021095964) (lf 5838659603) (lf 5838659603)) (node (lf 12684992669) (lf 1116998268757803072) (lf 12684992669) (lf 12684992669)) (node (lf 13134604257418382426180) (lf 111060607123476) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162443)) (node (node (lf 12819095703) (lf 8412580083304722071596) (lf 12819095703) (lf 12819095703)) (node (lf 56630687883331) (lf 8486511192379956658252) (lf 56630687883331) (lf 56630687883331)) (node (lf 892973) (lf 122056931524646) (lf 892973) (lf 892973)) (lf 3375485)) (node (node (lf 90067113590792198824411146) (lf 5771952180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 16846094424) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 7674584201973245181964) (lf 16712130791) (lf 16712130791)) (lf 100064618414134)))) (node (node (node (node (lf 1204359) (lf 136347495383051) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 123151745499188) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465225) (lf 1130507970141470742) (lf 5436465225) (lf 5436465225)) (node (lf 1153058409375531192) (lf 972878684514615316) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1433739) (lf 774704903854850076) (lf 1433739) (lf 1433739)) (node (lf 1387172460461703188) (lf 1026926274868150330) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321693) (lf 1130512370872401982) (lf 6510321693) (lf 6510321693)) (node (lf 3522857) (lf 127556637884486) (lf 3522857) (lf 3522857))) (node (node (lf 50031738740763) (lf 8412724189696705167388) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926222913568) (lf 8486511185782886891584) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 15570485270) (lf 61029808136231) (lf 61029808136231)) (lf 3539291)) (node (node (lf 11476967587) (lf 1008900880974135340) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 126450951569494) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449976913) (lf 14899675230) (lf 7449976913) (lf 7449976913)) (lf 85770967367708))) (node (node (node (lf 10000375941) (lf 9060401224) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 100061329965110) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 1130534358689366042) (lf 6107619411) (lf 6107619411)) (node (lf 17249018081) (lf 999900282413105174) (lf 17249018081) (lf 17249018081))) (node (node (lf 14026940557) (lf 7084369465202851627036) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 112157300195386) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 1071971068376105040) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 8191327260602071187536) (lf 3408183) (lf 3408183))) (node (node (lf 51129237069837) (lf 1008900880973856812) (lf 51129237069837) (lf 51129237069837)) (node (lf 5033746499) (lf 126450683002952) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394310) (lf 11140382752) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408231)) (node (node (lf 55528894341157) (lf 1116987273641803820) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132458688581) (lf 1117015860944126048) (lf 51132458688581) (lf 51132458688581)) (node (lf 811091) (lf 114362497499206) (lf 811091) (lf 811091)) (lf 94567060389932))) (node (node (node (lf 352267) (lf 112159514902604) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 100061598515254) (lf 16040468655) (lf 16040468655)) (node (lf 47834326425623) (lf 1130525563267301412) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195149) (lf 127556636950560) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 864776896133988380) (lf 14161207443) (lf 14161207443)) (node (lf 16644513974) (lf 125351439925306) (lf 16644513974) (lf 16644513974)) (node (lf 140752589668560) (lf 15570403340) (lf 140752589668560) (lf 140752589668560)) (lf 3506497)) (node (node (lf 2214846487) (lf 918828887084318764) (lf 2214846487) (lf 2214846487)) (node (lf 11953832472922519257092) (lf 112156226535500) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 58830516477995) (lf 107763145932836) (lf 58830516477995) (lf 58830516477995)) (lf 3359091)) (node (node (lf 1035927981061849222) (lf 125351036928052) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 2056224) (lf 112713566560397) (lf 112713566560397)) (node (lf 958565) (lf 828743704692031500) (lf 958565) (lf 958565)) (lf 5771788299))) (node (node (node (lf 112710479093893) (lf 125351037190155) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751766673) (lf 1116992771199778870) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950553) (lf 1130525563669954602) (lf 16711950553) (lf 16711950553)) (node (lf 3293467) (lf 1071984265669754916) (lf 3293467) (lf 3293467))) (node (node (lf 84023517546408279781031942) (lf 8265060165114212745244) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592311) (lf 8412634137495366893632) (lf 4362592311) (lf 4362592311)) (node (lf 13134604257418382180388) (lf 15570468884) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3342667)) (node (node (lf 4362346527) (lf 918828887084433452) (lf 4362346527) (lf 4362346527)) (node (lf 113263053914246) (lf 9150611993433217990732) (lf 113263053914246) (lf 113263053914246)) (node (lf 15906676941) (lf 108863060230186) (lf 15906676941) (lf 15906676941)) (lf 3473789)) (node (node (lf 783720904639398026) (lf 126450682888244) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 16846274670) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583256) (lf 8191120057635816423436) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 100064618692662))))) (node (node (node (node (node (lf 548869) (lf 9328721978) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 1008918473160097844) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 1130488178797658132) (lf 14027448523) (lf 14027448523)) (node (lf 136905775456473) (lf 1071957875780075532) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7527046280383705464964) (lf 123152416636939) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995944592) (lf 1116992771199811638) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909840411) (lf 1130514568956166192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 1044939578966261808) (lf 3211553) (lf 3211553))) (node (node (lf 819742003734659206) (lf 85767947468828) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691372719) (lf 1008911876090413120) (lf 106115691372719) (lf 106115691372719)) (node (lf 130307766132933) (lf 91269531746326) (lf 130307766132933) (lf 130307766132933)) (lf 3178833)) (node (node (lf 6510092321) (lf 1035922479140896812) (lf 6510092321) (lf 6510092321)) (node (lf 44535120453701) (lf 125351037190230) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960551) (lf 107763951239216) (lf 7449960551) (lf 7449960551)) (lf 3408255))) (node (node (node (lf 1597579) (lf 918839882200645643) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 1026943867054456884) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436416017) (lf 137999044313114) (lf 5436416017) (lf 5436416017)) (node (lf 2056381) (lf 828747003898052630) (lf 2056381) (lf 2056381))) (node (node (lf 1433759) (lf 819740897712701468) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 5771952186) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338139) (lf 1130525565012131902) (lf 6510338139) (lf 6510338139)) (node (lf 3375405) (lf 1071978769453793374) (lf 3375405) (lf 3375405))) (node (node (lf 87421711769747) (lf 9150611967044938924060) (lf 87421711769747) (lf 87421711769747)) (node (lf 141300197744817) (lf 1116998268758081600) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777123) (lf 93468823470106) (lf 131407277777123) (lf 131407277777123)) (lf 3408225)) (node (node (lf 15235080355) (lf 1008900880974168108) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 123152416637018) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317522370608) (lf 114361960628286) (lf 202317522370608) (lf 202317522370608)) (lf 85769020735499))) (node (node (node (lf 13221798021) (lf 123154362794056) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 1116992771199549494) (lf 4228259887) (lf 4228259887)) (node (lf 14564352149) (lf 16845832224) (lf 14564352149) (lf 14564352149)) (node (lf 3219847) (lf 8191327228716233981974) (lf 3219847) (lf 3219847))) (node (node (lf 1812111379) (lf 8264961085922410414108) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 126450683002938) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555735073) (lf 81373255860236) (lf 53332555735073) (lf 53332555735073)) (lf 3440955)) (node (node (lf 86322065875085) (lf 7084369473998944649260) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 126450683035720) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 13288128544) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441003)) (node (node (lf 1026915284114751620) (lf 100061598367796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132727140365) (lf 137998105485324) (lf 51132727140365) (lf 51132727140365)) (node (lf 2023651) (lf 114362765934666) (lf 2023651) (lf 2023651)) (lf 94565113888779))) (node (node (node (lf 1663115) (lf 1117004867103031372) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 1116992771199664182) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 1130512369261789222) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 127558247759904) (lf 3211535) (lf 3211535))) (node (node (lf 1946329093) (lf 864776897476165660) (lf 1946329093) (lf 1946329093)) (node (lf 34638576050203) (lf 918839882200711232) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 91269397528596) (lf 7181492323) (lf 7181492323)) (lf 3211591)) (node (node (lf 6375596059) (lf 94565114003500) (lf 6375596059) (lf 6375596059)) (node (lf 13758931077) (lf 1117004865827684428) (lf 13758931077) (lf 13758931077)) (node (lf 1941613) (lf 93469628776486) (lf 1941613) (lf 1941613)) (lf 3424633)) (node (node (lf 19864535076) (lf 105558888153140) (lf 19864535076) (lf 19864535076)) (node (lf 1062963875027697860) (lf 2056376) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121147447) (lf 828747003226963980) (lf 8121147447) (lf 8121147447)) (lf 9060565044)))) (node (node (node (node (lf 548899) (lf 6040272907) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 1117004865827602484) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 1130488178931875862) (lf 13893198023) (lf 13893198023)) (node (lf 141303956185273) (lf 8191264172823892541452) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 81605370723245044590002182) (lf 126450951569419) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187619) (lf 1035927976967716918) (lf 3557187619) (lf 3557187619)) (node (lf 12765570287955624935450) (lf 1130534360165761072) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211559) (lf 909831590682116158) (lf 3211559) (lf 3211559))) (node (node (lf 5972959253) (lf 85769021210652) (lf 5972959253) (lf 5972959253)) (node (lf 105565935485086) (lf 1116998268757917760) (lf 105565935485086) (lf 105565935485086)) (node (lf 1062977070778040516) (lf 104463671476246) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3424599)) (node (node (lf 2885984291) (lf 918828888023990316) (lf 2885984291) (lf 2885984291)) (node (lf 12101460473106039095364) (lf 1026943867054456918) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7449960527) (lf 15570698288) (lf 7449960527) (lf 7449960527)) (lf 3539327))) (node (node (node (lf 7158066364012550996100) (lf 105559156588551) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 125351439925300) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159329751244) (lf 1130500273828397082) (lf 123159329751244) (lf 123159329751244)) (node (lf 140754267504828) (lf 1044925283570057238) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 2214731789) (lf 918820090991247388) (lf 2214731789) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 126450682888250) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376054863) (lf 1130534361642156102) (lf 6376054863) (lf 6376054863)) (node (lf 3375413) (lf 8191264204709729747014) (lf 3375413) (lf 3375413))) (node (node (lf 85772310036618) (lf 819749693805723692) (lf 85772310036618) (lf 85772310036618)) (node (lf 9445602264933595545776) (lf 1026932871938015304) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407277777095) (lf 108861986488346) (lf 131407277777095) (lf 131407277777095)) (lf 3539297)) (node (node (lf 1351717) (lf 8412724198492798189612) (lf 1351717) (lf 1351717)) (node (lf 113263389532298) (lf 126450951569498) (lf 113263389532298) (lf 113263389532298)) (node (lf 974965) (lf 111063828348996) (lf 974965) (lf 974965)) (lf 94561892663307))) (node (node (node (lf 319495) (lf 126450682888203) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 8265006136212335362102) (lf 7449468971) (lf 7449468971)) (node (lf 14497235092) (lf 138003608223776) (lf 14497235092) (lf 14497235092)) (node (lf 3318163) (lf 972878684917268506) (lf 3318163) (lf 3318163))) (node (node (lf 3422773267) (lf 918820090991296540) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 125351037190202) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12986944728738600452128) (lf 90169349013516) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3277119)) (node (node (lf 86321998758028) (lf 819749696221659180) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 1035951066443415624) (lf 15235342531) (lf 15235342531)) (node (lf 136355080093924) (lf 14898937888) (lf 136355080093924) (lf 136355080093924)) (lf 3285391)) (node (node (lf 1368103) (lf 1116992771199516724) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 138001460928574) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056403) (lf 122059750096976) (lf 2056403) (lf 2056403)) (lf 105557411659787))) (node (node (node (lf 81000833945388945089052676) (lf 125353386082390) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362477613) (lf 918834386655871030) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882121) (lf 1130534359494672422) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 7305703376888051138596) (lf 3326223) (lf 3326223))) (node (node (lf 85771907383428) (lf 1008892084880998428) (lf 85771907383428) (lf 85771907383428)) (node (lf 1414162721943142426) (lf 1026926274868215872) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 104463537258516) (lf 15504007363) (lf 15504007363)) (lf 3424585)) (node (node (lf 10671579287) (lf 864785692227010604) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 112157300310092) (lf 1630279) (lf 1630279)) (node (lf 7315742765) (lf 108862791794726) (lf 7315742765) (lf 7315742765)) (lf 3539321)) (node (node (lf 25841543503907) (lf 105560230330420) (lf 25841543503907) (lf 25841543503907)) (node (lf 1062963875027648652) (lf 16845979722) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7986798679) (lf 8781343810401557757964) (lf 7986798679) (lf 7986798679)) (lf 100059450884107)))) (node (node (node (node (lf 1204357) (lf 9060565050) (lf 1204357) (lf 1204357)) (node (lf 11068532857727317475340) (lf 126450683002932) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714439) (lf 1130496975025029142) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410315186360) (lf 828744804740546580) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1433745) (lf 774704902646890524) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 105558888153146) (lf 12282388627) (lf 12282388627)) (node (lf 6241869901) (lf 138003608961118) (lf 6241869901) (lf 6241869901)) (node (lf 3408169) (lf 1071964475802632260) (lf 3408169) (lf 3408169))) (node (node (lf 153937533730836) (lf 1035913683048022044) (lf 153937533730836) (lf 153937533730836)) (node (lf 35738356162593) (lf 105560230543424) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062977070777794724) (lf 114359276273686) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3440987)) (node (node (lf 3422904355) (lf 918828889097732140) (lf 3422904355) (lf 3422904355)) (node (lf 50033081294923) (lf 1035953265466703958) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040706222) (lf 13557497930) (lf 16040706222) (lf 16040706222)) (lf 864776894657298443))) (node (node (node (lf 2483200005) (lf 1035933474257109003) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488486564) (lf 136347495776308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123159329751184) (lf 1130514567479771162) (lf 123159329751184) (lf 123159329751184)) (node (lf 210014640652382) (lf 855785094336987158) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5436088337) (lf 1026906483658752028) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 1008918473160097850) (lf 105015777091751) (lf 105015777091751)) (node (lf 123160269275294) (lf 999913474338046032) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506485) (lf 1071984267951456326) (lf 3506485) (lf 3506485))) (node (node (lf 18143888236557) (lf 918828887084269612) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620096901296) (lf 6040502344) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 128108608413863) (lf 122056126218266) (lf 128108608413863) (lf 128108608413863)) (lf 3457381)) (node (node (lf 6778363941) (lf 9150611975841031946284) (lf 6778363941) (lf 6778363941)) (node (lf 44535388921925) (lf 9150612004428334268512) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 15570862148) (lf 974947) (lf 974947)) (lf 94562832187399))) (node (node (node (lf 1630343) (lf 136348502523976) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 9150449851752004452406) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 138001058660388) (lf 52232775721031) (lf 52232775721031)) (node (lf 3547567) (lf 108863999754272) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 85769020981276) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1035951066443415610) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564909264) (lf 108861046964236) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3408193)) (node (node (lf 103364630315148) (lf 9150404810258172526636) (lf 103364630315148) (lf 103364630315148)) (node (lf 1613893) (lf 1117018059967332424) (lf 1613893) (lf 1613893)) (node (lf 59930564976683) (lf 93469494558756) (lf 59930564976683) (lf 59930564976683)) (lf 3457393)) (node (node (lf 127005875364007) (lf 5771837492) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323595) (lf 10067288086) (lf 130306155323595) (lf 130306155323595)) (node (lf 1728691) (lf 130856380121176) (lf 1728691) (lf 1728691)) (lf 4832264203))) (node (node (node (lf 112710479126669) (lf 136348502523990) (lf 112710479126669) (lf 112710479126669)) (node (lf 401425) (lf 1026920777310191670) (lf 401425) (lf 401425)) (node (lf 6510288969) (lf 1130512369530224682) (lf 6510288969) (lf 6510288969)) (node (lf 3490073) (lf 936849888569327652) (lf 3490073) (lf 3490073))) (node (node (lf 3691241495) (lf 1116978477548503068) (lf 3691241495) (lf 3691241495)) (node (lf 105565801250972) (lf 918839882871832640) (lf 105565801250972) (lf 105565801250972)) (node (lf 13134604257418382426148) (lf 114359142055956) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195211)) (node (node (lf 14966579351) (lf 8486367059599694495788) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 1008918473831350348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693645) (lf 15570616358) (lf 7315693645) (lf 7315693645)) (lf 3391869)) (node (node (lf 90068884478223274941366282) (lf 6040387636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 16846143582) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 7010528436916257636364) (lf 16712130743) (lf 16712130743)) (lf 100064886849590)))) (node (node (node (node (lf 1335431) (lf 136348770959418) (lf 1335431) (lf 1335431)) (node (lf 130304007577771) (lf 125351037190196) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750395977) (lf 1130514567211335702) (lf 53331750395977) (lf 53331750395977)) (node (lf 893021) (lf 999900282278887444) (lf 893021) (lf 893021))) (node (node (lf 1695883) (lf 8264916049926136627228) (lf 1695883) (lf 1695883)) (node (lf 11363716796102272647188) (lf 1035933474257109050) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241755165) (lf 1130514569895690302) (lf 6241755165) (lf 6241755165)) (node (lf 3195179) (lf 1071965575314260038) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 8486511165991677591580) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691421881) (lf 1008911876761583680) (lf 106115691421881) (lf 106115691421881)) (node (lf 65427854647335) (lf 130851950936086) (lf 65427854647335) (lf 65427854647335)) (lf 3178845)) (node (node (lf 12013838499) (lf 1026915279752052780) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 1117019159478976598) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449976881) (lf 1900728) (lf 7449976881) (lf 7449976881)) (lf 85767946993675))) (node (node (node (lf 11074117765) (lf 5771952139) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 100061598400566) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151171) (lf 137999715434528) (lf 5839151171) (lf 5839151171)) (node (lf 17249018049) (lf 1071957876451164182) (lf 17249018049) (lf 17249018049))) (node (node (lf 14027202705) (lf 819740898920677404) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669479) (lf 1117004865827602490) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690051153) (lf 1130525566756962392) (lf 53332690051153) (lf 53332690051153)) (node (lf 3424567) (lf 1071984268622544976) (lf 3424567) (lf 3424567))) (node (node (lf 18143888187405) (lf 1026915279751774252) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 7114244168) (lf 5570617411) (lf 5570617411)) (node (lf 9076870068535266394278) (lf 11811553312) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424615)) (node (node (lf 125905692565667) (lf 864791188308672564) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132458688525) (lf 9150621013826612281444) (lf 51132458688525) (lf 51132458688525)) (node (lf 811059) (lf 118760544075846) (lf 811059) (lf 811059)) (lf 94563771711499))) (node (node (node (lf 614411) (lf 1008918476045942860) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 1008906378532159542) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 1130534359360454692) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 972888576092618784) (lf 3260685) (lf 3260685))) (node (node (lf 12013756563) (lf 864776896402423836) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 1117018059967332410) (lf 136352328261814) (lf 136352328261814)) (node (lf 140752589619408) (lf 82473304375316) (lf 140752589619408) (lf 140752589619408)) (lf 3522881)) (node (node (lf 4228128799) (lf 94563771826220) (lf 4228128799) (lf 4228128799)) (node (lf 13758931139) (lf 1008918473160179788) (lf 13758931139) (lf 13758931139)) (node (lf 13355938164705535475786) (lf 108862657576996) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3391859)) (node (node (lf 1035927981531652230) (lf 7114014772) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323589) (lf 16845668388) (lf 130306155323589) (lf 130306155323589)) (node (lf 958517) (lf 6272568601973985820684) (lf 958517) (lf 958517)) (lf 6040223755))) (node (node (node (lf 112711552835717) (lf 126450683035659) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995961004) (lf 1008906378532306998) (lf 105564995961004) (lf 105564995961004)) (node (lf 16644833497) (lf 1130534359763107882) (lf 16644833497) (lf 16644833497)) (node (lf 3326235) (lf 7010555475006696325162) (lf 3326235) (lf 3326235))) (node (node (lf 819742003734659206) (lf 8412634117704157593628) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228341815) (lf 8486421113790339317824) (lf 4228341815) (lf 4228341815)) (node (lf 128108474425541) (lf 130851816718356) (lf 128108474425541) (lf 128108474425541)) (lf 3375437)) (node (node (lf 4362346525) (lf 94563771940908) (lf 4362346525) (lf 4362346525)) (node (lf 1035941177349128326) (lf 1035940071595622476) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676909) (lf 111062083518506) (lf 15906676909) (lf 15906676909)) (lf 3506557)) (node (node (lf 95669055742090) (lf 7114129460) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731147) (lf 1130493675819008012) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161204) (lf 8781415867995595816972) (lf 206716307161204) (lf 206716307161204)) (lf 100062672109579))))) (node (node (node (node (node (lf 548871) (lf 112155286781963) (lf 548871) (lf 548871)) (node (lf 26941055131661) (lf 1026932871938015284) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 1130496974890811412) (lf 14027448519) (lf 14027448519)) (node (lf 136905775456441) (lf 7453340366678639755276) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7527046286980976582794) (lf 1117015861950873696) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 1008906379203444790) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 1130517867491098672) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244321) (lf 8191246178216592326704) (lf 3244321) (lf 3244321))) (node (node (lf 2214780949) (lf 1008892084881113116) (lf 2214780949) (lf 2214780949)) (node (lf 106115691372703) (lf 1026926274868330560) (lf 106115691372703) (lf 106115691372703)) (node (lf 130307766132901) (lf 93468555034646) (lf 130307766132901) (lf 130307766132901)) (lf 3342673)) (node (node (lf 87046201075363972919820304) (lf 94565114118188) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166964805) (lf 126450683035734) (lf 48933166964805) (lf 48933166964805)) (node (lf 909419) (lf 108863462883376) (lf 909419) (lf 909419)) (lf 3441023))) (node (node (node (lf 1335443) (lf 105562176667712) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 1035951066443415604) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553310987325458780586000) (lf 1130493676758532122) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105581) (lf 7010456384819777716246) (lf 2105581) (lf 2105581))) (node (node (lf 1695903) (lf 85765799706652) (lf 1695903) (lf 1695903)) (node (lf 65424633159703) (lf 6040387642) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338135) (lf 1130534361105285182) (lf 6510338135) (lf 6510338135)) (node (lf 3391789) (lf 130857454469230) (lf 3391789) (lf 3391789))) (node (node (lf 711654513434574986) (lf 1035913683316555804) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115557171377) (lf 112155958018120) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643271) (lf 96767358402586) (lf 128108608643271) (lf 128108608643271)) (lf 3440993)) (node (node (lf 12013887651) (lf 1026915279752085548) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 1117015860944044122) (lf 113813212455107) (lf 113813212455107)) (node (lf 1657385143260282928) (lf 118760007204926) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 1116978477548142599))) (node (node (node (lf 882795696851353733) (lf 125353386082376) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 7449485359) (lf 864791188845625398) (lf 7449485359) (lf 7449485359)) (node (lf 14161584277) (lf 138001460477984) (lf 14161584277) (lf 14161584277)) (node (lf 3227907) (lf 8781650060673777647638) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 819740901202378780) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 7114244154) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287299617) (lf 82472767504396) (lf 53332287299617) (lf 53332287299617)) (lf 3473723)) (node (node (lf 103914386186389) (lf 819749695013699628) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235326147) (lf 7114276936) (lf 15235326147) (lf 15235326147)) (node (lf 136904835916005) (lf 13556596768) (lf 136904835916005) (lf 136904835916005)) (lf 3457387)) (node (node (lf 125355399856260) (lf 1008906378532012084) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132458639373) (lf 137999716098084) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023635) (lf 122059347443786) (lf 2023635) (lf 2023635)) (lf 94567328989228))) (node (node (node (lf 1155085) (lf 9060434006) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 918834385313693750) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348809) (lf 1130514568285077542) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244303) (lf 7010528450110397169700) (lf 3244303) (lf 3244303))) (node (node (lf 3557007381) (lf 918820090991411228) (lf 3557007381) (lf 3557007381)) (node (lf 1414164371814629418) (lf 105558888218688) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504023779) (lf 93468420816916) (lf 15504023779) (lf 15504023779)) (lf 3227975)) (node (node (lf 4228112407) (lf 1116987273641410604) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 1008918473160212556) (lf 125907840311429) (lf 125907840311429)) (node (lf 893035) (lf 96768163708966) (lf 893035) (lf 893035)) (lf 3449251)) (node (node (lf 19864616998) (lf 105559156588596) (lf 19864616998) (lf 19864616998)) (node (lf 936861435992506508) (lf 16845881406) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974951) (lf 7010456379322219577356) (lf 974951) (lf 974951)) (lf 7113965579)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154631229498) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068262641749675245580) (lf 6040502324) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972619) (lf 137998775877654) (lf 14966972619) (lf 14966972619)) (node (lf 141303956054201) (lf 1044946173620207628) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1187979) (lf 1117019159478976523) (lf 1187979) (lf 1187979)) (node (lf 3557187603) (lf 1116992771199942710) (lf 3557187603) (lf 3557187603)) (node (lf 12765561280206010400794) (lf 138001461477438) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227943) (lf 936853188446388286) (lf 3227943) (lf 3227943))) (node (node (lf 1261056276323024916) (lf 1116978477548617756) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 864796144030826654) (lf 1008911876090445888) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1062977070778040484) (lf 107762206408726) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3490135)) (node (node (lf 2886000675) (lf 8265060173910305767468) (lf 2886000675) (lf 2886000675)) (node (lf 1477229061658452038) (lf 1035951066443415638) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 16040902862) (lf 12752191550) (lf 16040902862) (lf 16040902862)) (lf 9060401163))) (node (node (node (lf 1409392645) (lf 105559156588555) (lf 1409392645) (lf 1409392645)) (node (lf 103915460010125) (lf 1117018059967332404) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322190992) (lf 138001058578458) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986864191) (lf 1044926383081701398) (lf 7986864191) (lf 7986864191))) (node (node (lf 3288473613) (lf 85767678754844) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091763) (lf 7114129466) (lf 105015777091763) (lf 105015777091763)) (node (lf 15034212558) (lf 1130517869235929162) (lf 15034212558) (lf 15034212558)) (node (lf 3391797) (lf 8191291226307494019142) (lf 3391797) (lf 3391797))) (node (node (lf 86871821664394) (lf 94561892728876) (lf 86871821664394) (lf 86871821664394)) (node (lf 1153027620231151800) (lf 1035940071326974024) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407277777063) (lf 111061009776666) (lf 131407277777063) (lf 131407277777063)) (lf 3375461)) (node (node (lf 3557072931) (lf 1008900881645305900) (lf 3557072931) (lf 3557072931)) (node (lf 112163810721930) (lf 1117019159478976602) (lf 112163810721930) (lf 112163810721930)) (node (lf 958563) (lf 114362363281476) (lf 958563) (lf 958563)) (lf 94567328596012))) (node (node (node (lf 581639) (lf 7114129415) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 8412580088802280210486) (lf 4228243495) (lf 4228243495)) (node (lf 118761350267028) (lf 138004682096672) (lf 118761350267028) (lf 118761350267028)) (node (lf 3449251) (lf 8191210137324945391642) (lf 3449251) (lf 3449251))) (node (node (lf 10134659219) (lf 85767947239452) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 7114276922) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12986944727638820388896) (lf 93467883945996) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3309887)) (node (node (lf 103364630364308) (lf 8264961094718503436332) (lf 103364630364308) (lf 103364630364308)) (node (lf 14161633475) (lf 123152416637000) (lf 14161633475) (lf 14161633475)) (node (lf 16644907238) (lf 1900576) (lf 16644907238) (lf 16644907238)) (lf 3375473)) (node (node (lf 6912663591) (lf 105557411708980) (lf 6912663591) (lf 6912663591)) (node (lf 100344827939107644646129676) (lf 16845471756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056371) (lf 15570960464) (lf 2056371) (lf 2056371)) (lf 105562444922932))) (node (node (node (lf 81000834017446539126980612) (lf 126450683002891) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 401453) (lf 9150503894947532996662) (lf 401453) (lf 401453)) (node (lf 5973401673) (lf 1130500274902138922) (lf 5973401673) (lf 5973401673)) (node (lf 3227927) (lf 7969786163542802956324) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 1026906483658915868) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 1035933474257174592) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 107762072190996) (lf 15504007331) (lf 15504007331)) (lf 3457353)) (node (node (lf 12819095707) (lf 864785692495446060) (lf 12819095707) (lf 12819095707)) (node (lf 47834058006599) (lf 1117004865827717196) (lf 47834058006599) (lf 47834058006599)) (node (lf 893029) (lf 114360350015526) (lf 893029) (lf 893029)) (lf 3187075)) (node (node (lf 32438747504683) (lf 1116998268757737524) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 16846028880) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 101164465258508) (lf 7986798647) (lf 7986798647)) (lf 864791188308672519)))) (node (node (node (node (lf 1335429) (lf 7114014731) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786243596) (lf 7114244148) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040845519) (lf 1130500273559961622) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315055288) (lf 828747003763834900) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1695889) (lf 7527046286976412385308) (lf 1695889) (lf 1695889)) (node (lf 100067571941522) (lf 105559156588602) (lf 100067571941522) (lf 100067571941522)) (node (lf 6241869853) (lf 130854232694894) (lf 6241869853) (lf 6241869853)) (node (lf 3424553) (lf 972886383511928902) (lf 3424553) (lf 3424553))) (node (node (lf 1269787) (lf 85769021243420) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 1116998268757950528) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 118757322850326) (lf 1892455) (lf 1892455)) (lf 3473755)) (node (node (lf 6644129827) (lf 9150503889449974857772) (lf 6644129827) (lf 6644129827)) (node (lf 50032947060803) (lf 125351439925334) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407076245678) (lf 13960151120) (lf 131407076245678) (lf 131407076245678)) (lf 85766739034119))) (node (node (node (lf 4630683653) (lf 105560230330379) (lf 4630683653) (lf 4630683653)) (node (lf 8707655931444491223180) (lf 864791188308705334) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123159329734800) (lf 1130517866014703642) (lf 123159329734800) (lf 123159329734800)) (node (lf 210014640652350) (lf 936849887629803542) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5436219409) (lf 85769020932124) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 1026932871938015290) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269275294) (lf 1130525566220091472) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522869) (lf 8191291228506517274698) (lf 3522869) (lf 3522869))) (node (node (lf 15944730714125) (lf 94563771777068) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 123151745466440) (lf 4765294659) (lf 4765294659)) (node (lf 127008828350631) (lf 15570518042) (lf 127008828350631) (lf 127008828350631)) (lf 3539301)) (node (node (lf 3557072901) (lf 1035922479409578028) (lf 3557072901) (lf 3557072901)) (node (lf 51132727140427) (lf 1035951066711900256) (lf 51132727140427) (lf 51132727140427)) (node (lf 974931) (lf 130855037943876) (lf 974931) (lf 974931)) (lf 94567060275244))) (node (node (node (lf 106507) (lf 112159246434380) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 918834384642572342) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 1130514568150859812) (lf 52232775720983) (lf 52232775720983)) (node (lf 3383707) (lf 118759604551712) (lf 3383707) (lf 3383707))) (node (node (lf 10403111059) (lf 1116978477548388380) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 123152416636986) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709958062288) (lf 111060070252556) (lf 123709958062288) (lf 123709958062288)) (lf 3440961)) (node (node (lf 1302559) (lf 864785690750566444) (lf 1302559) (lf 1302559)) (node (lf 55530236715075) (lf 126450951569480) (lf 55530236715075) (lf 55530236715075)) (node (lf 61030076801099) (lf 96768029491236) (lf 61030076801099) (lf 61030076801099)) (lf 3482023)) (node (node (lf 819750800901554310) (lf 6040272948) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082829) (lf 16845553686) (lf 114912724082829) (lf 114912724082829)) (node (lf 1126035161941164210) (lf 15571075166) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 112155286732811))) (node (node (node (lf 112711552868493) (lf 123151745499147) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477585) (lf 1035927976699150390) (lf 4362477585) (lf 4362477585)) (node (lf 8120967257) (lf 1130514568553513002) (lf 8120967257) (lf 8120967257)) (node (lf 3195163) (lf 999900283352629284) (lf 3195163) (lf 3195163))) (node (node (lf 5838725143) (lf 918820091662532636) (lf 5838725143) (lf 5838725143)) (node (lf 1564735) (lf 918839883140268096) (lf 1564735) (lf 1564735)) (node (lf 13134604253569890156580) (lf 118757188632596) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3244363)) (node (node (lf 14966841503) (lf 864785693569187884) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 9150593979034708475980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693613) (lf 96768432144426) (lf 7315693613) (lf 7315693613)) (lf 3416479)) (node (node (lf 90068884532267570048622602) (lf 123151745351732) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 1900661) (lf 7449747535) (lf 7449747535)) (node (lf 16577781943) (lf 7305676342096147333132) (lf 16577781943) (lf 16577781943)) (lf 1035927976698888203)))) (node (node (node (node (lf 1597575) (lf 105562176553024) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 126450683035700) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448841) (lf 1130517865746268182) (lf 5436448841) (lf 5436448841)) (node (lf 208914994790492) (lf 1044939577087213588) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1302663) (lf 8412490002516081475612) (lf 1302663) (lf 1302663)) (node (lf 1387172460461588500) (lf 105560230330426) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12839366271999406604316) (lf 1130517868430622782) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3244331) (lf 1071967774337515594) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 1008892085552283676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691421873) (lf 1026926275271098432) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012121219142) (lf 10335027226) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342685)) (node (node (lf 15235063971) (lf 1035922479141011500) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 136347495776342) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449747505) (lf 15973417070) (lf 7449747505) (lf 7449747505)) (lf 1008892087498440732))) (node (node (node (lf 13221601413) (lf 9328836680) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1008906378532044854) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 137999849668640) (lf 1728707) (lf 1728707)) (node (lf 17248821441) (lf 8191210135125922136086) (lf 17248821441) (lf 17248821441))) (node (node (lf 114361021636748) (lf 7527091322972686172188) (lf 114361021636748) (lf 114361021636748)) (node (lf 135802102669463) (lf 6040502330) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690018385) (lf 1071978764957499486) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522871) (lf 1044957173836922968) (lf 3522871) (lf 3522871))) (node (node (lf 51129505521685) (lf 94565113954348) (lf 51129505521685) (lf 51129505521685)) (node (lf 6644359235) (lf 136347495612488) (lf 6644359235) (lf 6644359235)) (node (lf 8781695141208057757862) (lf 1507360) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457383)) (node (node (lf 125905692565637) (lf 100060390408244) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132727140421) (lf 1117018059967381604) (lf 51132727140421) (lf 51132727140421)) (node (lf 679987) (lf 122059079008326) (lf 679987) (lf 679987)) (lf 94564040146955))) (node (node (node (lf 1155211) (lf 1035940071326973963) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 1026920777310076982) (lf 12819226795) (lf 12819226795)) (node (lf 65426780905495) (lf 1130496976098770982) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293453) (lf 999910174259494944) (lf 3293453) (lf 3293453))) (node (node (lf 14161240211) (lf 8265006121918684200988) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 126450951569466) (lf 16644571321) (lf 16644571321)) (node (lf 1859683) (lf 84672327663636) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 6375612447) (lf 94564040261676) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 1026932871938097228) (lf 125907840311491) (lf 125907840311491)) (node (lf 13355938164705535475754) (lf 114360215797796) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3252619)) (node (node (lf 8486322024707295297670) (lf 136347495383092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 16845684774) (lf 114912724033677) (lf 114912724033677)) (node (lf 991351) (lf 828744804203675660) (lf 991351) (lf 991351)) (lf 125351036878859))) (node (node (node (lf 112711552966797) (lf 7114276875) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318457409680) (lf 1026920777310224438) (lf 97318457409680) (lf 97318457409680)) (node (lf 52233044189259) (lf 1130507971886301232) (lf 52233044189259) (lf 52233044189259)) (node (lf 3490077) (lf 855785096081817648) (lf 3490077) (lf 3490077))) (node (node (lf 86871553228934) (lf 8486421093999130017820) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228341807) (lf 918839884214009920) (lf 4228341807) (lf 4228341807)) (node (lf 128108474425509) (lf 84672461881366) (lf 128108474425509) (lf 128108474425509)) (lf 3391821)) (node (node (lf 6509830173) (lf 94564040376364) (lf 6509830173) (lf 6509830173)) (node (lf 126457193447558) (lf 9150621000632472748108) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906480301) (lf 122057199960106) (lf 15906480301) (lf 15906480301)) (lf 3539325)) (node (node (lf 94569476931722) (lf 136347495497780) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 1130496974353940492) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583256) (lf 7010555458514021908492) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 105557411708939))))))
set_option maxRecDepth 524288 in
private def p30144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7c2848bed0c8e2fa419c8037001d3e567ca8c0d02b2303a7d7c58717f53146134864497fb07d404686490d3926de6288bfd17fd19165fd864507fa10047d0464597f631a45ed80b3009a091c0038faf17c2016c04686650c8a1a747d8824704de063c02d85cb0b8607d42ac8bed1f423c7428d8545136d3ec60c7805b048e080c37c81f50ab22fb46008c909f5f018c12f81fd0df2087c7d34fad98ee3c7463a4fab831e146c0e84fa98ebe1a3a7d3c1e117b93146106820718a13e960b982b71f4701440814fa197da3c745f54c69800e2f7a337c59f18d103ee025808d0cde03ea7cfc299034a0ba27cec7830d810b1e05782c718022f3a7cdc0a706213e660598bda9f2f177414c8f470bf93e560ad816118492ff61028bfc9f27319c28d8ca88cb71dc432d4ee78b82187c773875a9f23195c31c4f8f9da21cba7c6c03d01013c1e3b8869c936f161c4db4c9382b204d4046806d18cb198c3b7865898b7161c56f4c01880a300262bc3fd080232a2629c66701190dd604683750cce1b9e3af86e6984f01340278c649803017c78343a387fa10046428f1d1905001e5fd800717ca1be40e5826300a6189415a831103ae0264053815702ee05bc0158189033205441d883a3184e310c6168c0118a631bc6448c85026a1214104889a984f012c6498c57184e08141038bfc98af012c62d8c56992718940a88bff18a230ac6208c7718f6083409a848511350e8e0b9809903963e3c60a400784c6014c003819907462f92337c66f0ebe199a648c59f17dd31c602c805b18550b1e05b8bee800f098c3128621000e0c3418882b50669001e5ee8be317f6098c02f8f8b000e0b1c0c6816f02e605dc0ab80a70c4a188c11a8053040a0e8c02f859f1832324c0258c271e0e32421d1c2b503ad0b1e131805303ae0ad463840078c4a188c131805f1f1608d45fd8017004e00ac7bc8f910126029c0ab8177010a02041d883b30262001c0b98f8c800f009c7bc81890c4a188c1318f8b046a016c12682c70096001c62d8c2d191232140638403090a15641d18f81023d19e63a6867898b708145f68c27849a016c1fe8559135207d434e86450cca02340598c25090a3132003cc53184e30f462d8c57018e02cc0034f9184c60c4415a8be4858f189431182631f1608d47c78311056a0b1c60c4f8f804e3de401580a702ee05cc1d88c171822303460e8c21040a156424289a89f1b30546208c6f185631ec63b80b3048e01640638007880612140034f8b834208027c4c1b917193e1e15a83089f0b1dc433b46f98c4a188c11c823d00c6097c37c4f83847a1be60cd82008c931dc43324007823e19dc33c86450c92199437c808d000e0e7a7c0c6790e9a1be27b7c08d1ede1a0a7bfc06102553df6312862106123dee188825906693de60b78f548397018c0e54f0787ae0eb2348c0651e0d193632686909eef1ddc3a14f75856e03f27b9c0b904fd072e12f81fc8387070c00b81ca9ee3018406b812e9edf1dbc3314f6d87fe0fec6568f1d19653dae0498f69812a0c427b3c05304c63d960cc81d69ec7014c131819903b11d562d286518ca21d527b0c4a109b53d7e2ef86371ebb3b4c2fd4f5b80aa0d041bf4f59803200ac0e04f578c6e195e3c086570ee71dcc30f4f5580c204ba7a9c41309713b5608c8c3a8967177c76a437d86821884259837d0617104c26a4309861602941844f3b814e0c3235fc47308463c8232ac6550d7d069679d86c08347068c0d285d69e5f0bc47974f5181f2345a7a7c49b02fe132a7a6c5e10bf53d2e08c81409e93177c31c4f359e6a1b027a3c7630d5f1ddc357464f8eca193c36b83168bdb17b41b884609e7f05dc79f830c9e8b17d431e82d70c2d3d0e0ce802c9e8317ac31c46b98f061ae279fc0a9096d1ac635883190c9e1b5a79ec7811e771e0c3564f398536067e30f819f0d6119d607c82aa8ca7194c33a4f3788de345a388c7830e213cd63c187609e67193c35e82aa8e131e0c3844f318ece1ac2797c07502a13cb62f8846b01f2118a795c27703060c6a794c25d03f53c9e2bd836307c93c9623d863b0c253c8e31a85a30f021e0c3a74f218bf610de26487650ece1c9a216c42d012e10da78fc0d301d90ea61a483a89e3b0194206834907613c6e06780ec8c3718ec30d4f1981da009c0e34f1785de18b278ac3891b813c4e02a837a9e23149c29885d69e1f0274051802c9e1b176c27d8f0b8c3e1ccc0cfc7670ef106760ce819f0bad3c260328bf51e0f103c1d84f05882e02aa781c5f30c31133625284cc9e031dbc38243a980ca10341d44eff881210d477ec09309693bee5f6848517e93be603283431df112ce203805506820df2257c4b3014e12ba77cc3d3080a0ea277bc40706f53bd630f83170eea1ddc36a4ef38afe1734778c2f30c593bbe2e68eed85e218b2775c495073215ac774c4890c3e1c44773c7830ee53b9613081fc9dc717642fe84f51dc31d8c398c7770e613b7e108861f0d521d5c3bd4edd8b9a3b6e2bf862c9db3124c2454ed78bb2177c2a285831dab17f431b8ed38ec23b463c187808bff17642f184710bfd04a606f81289d9f176423986009d9b17642f285fe9d9710fc220802c9d9315cc13885aa9d8f124c251843b09113b167628a5908e629ca762c46908da29722fdc5d90bf53b0e20f842316ed) (ReplayFast.packedGroup 6 0x1d0c3bb90298f0a18d2655c4171fb932a605484b8994f40a46548c7507e2329c655502987f20fcc63b8ca7195d409e122824f18c1409620b84b8a047031c15280faa043146c56f4fe784aa3f9a80fc5571dcd405e80b83b0a03b025c141501b8c6632ca80cc5170b21404e0318201003a1894311806303fa0804055819b2025405e00f80aaa02b081401b5013817608f2808c06304c2080401584110761329e20582610b2919b6336808c873b0e74639824d194d301e6208133180d403e049900d814a09fa7b6c2e31dcd0e761258f6c801b092c172800b001a048c1ce81f8995b18cc63d4c5798ae32b41fc8cb28cc7198c046500b98fe0914639500985ca130c54c5007a00e09441298c62a00f31b41278ca68ebb1ddc3ae85c094770bec51d4ffd85f63ff2802ca4b05fa2a5a801c4a91529400602080ec9fff0b941814fad814e02942ca4c798c42016c02b805d18822ffc63b8fad1802117426d8c79098621aa63fc24b048231fa7b6c25318f9100e2018f6c9ffb0be451e4ffb8e9a1b327fccc7f054a305a7fbcfc7153d1926007808d0c92190a351c7210d453fd60678fee9f63066c7d84ff384aa1652080c05102013fc605484349fdf01440ba80fe8dc31d7c3704fed833608e27f5c0cf0d3d1ba636886e89fd30c841414fe780be086c0fe4fdd84b61652632cc6501193f6e332808c9e0302342138f010cc53f6663782e518fd04ae031812a9f9706bc18d4fb180c608640ff4f9f856a0cc27c6ca8f17e507ce17281f29f17124c21d84a3091530160298c049efb05bc7b7c25906193d9605287fa9943016c0f94c8f8bb23f72608cf5501a20552606c26d0635302617c83168ffb0954100464b846a08ec05c864a8d871ddc36147fb81260a0a3fcc61105bd1b0638386d10cc10dee02a840706820dea32fc6a30e42197a325c25705050e5e02f80b904523e320d7c7650dad022e17c808a8257068412e820082072f643fd8bd30d82040c3fd8bdb020e0bf417f8a831ee23f1c7e682f7025606bc0b88c210c6612946068c22835f18843128fc71f9a0bdc7f0833082572a0c3fe87f91ee2018431086251f8e3f3417b83311822272c0d781b70366254c13c8c0902563d540aa807f0052030410d8a6d075e305460e81f5072e1a8c00787210c9530267b88c08988b095c0eb4c2f8bfa306e30f87630eee1dd260cc3630a252f3635986998eae1a623fdc6c102061fec5ec80611ee23ef40688f55014a05c45e686210c4a3f1c7e682f70662188c5e78c19054a2f7c6028f8b17ba2f8411d82091f9530665fa8fc71f9a0bdc5418633094a2fec606cc19150d2f366108bcd05fa29e25e6c2fd09522a0a563cf6f030d2a3e5eb810b17b51fee17e87fa902b0144067810082072f345638c0d151e30e40ba881502052a3e5478ace98331894310833109b6302e12d8fb6958f3dc45e686c1158e03447aa80a51813029c0b88c210c6616546114ac7979a3dc42e6844d158e0b6c60c4ac7959e11ec56384af1f61301612b8f64979b290c07c8ac68d831b045e68c1b186230146058107188d301656780d11eaa05c45478ca4979b30bc3608a4313ba0c245e68fdb0c4a30140a780e711a92f367ba8bd8951f12a456346c19efa1b040d6808b13951b063608fd91efa2a3c5ec816f0622097c52983210c4a188c11a89cb12a6177414581b31f3d2a3e3608c1918123112360cc8f1efa272c5e68c1b1efa172c311828b05d21b043c186ad0ec20a6414d81ad03722a2c2878fdd151e18440848ca09fbb177c2fe4f7d9fb20a447ee81ad1efa0c245e68f9f13d93df67f38c8f185f3df40b78c2e9fcf2f9c7ed8bd89fcb151c29e4fe180c204bc0958625004e005406881c1045205527efc7850e271ddc3894fdd8bd60a447f08fdf0bba0ba436086c50d961e0c3b386df0d5a1af43c68299055206e40e78fe51fba18e27f2cf410b96188c7f28fe3175a12a45cd4fe5975212a45cb4fe38a8e143a7efcfe31e823f7c3c24fe3944212a450b4fe18bd617642fe87631fbf1ddc3618fba9fb73dc4190816f0622099c5eb80f50c8b19145f14fd99fb60a447ec4fdd976212a45cf4fdb93960a2c7ecc2e90d821e0c3698fd784e60c5a3b2c7670ec919ae335808c983730c47b88c1a983330647b88c2e9fab118c31c8fd38e1e1cac3c54c09820e30bc7ba8c089fa31774083829a9f931774145829a9f8f0c4c7e48fc69f9f259417c89769f9b3f2454f4fcb92ca0bf44a94fc985fa0be45294fc785f6290a7e2c5e9094e18e27e1c28b05313efe0308fbe9f8305bc1884fbf83fe07f401380a51ea93dc60b68f709f7b0184068814502593eee14882fd05d13ee61338fb7881616523c0c7830f023d2201bc03717c93ed677d8bd89f67105c2ca4c6988ba031c07d4037806e31a415a8bde98d300dc1348c690957099c25583109f6312a46104faf84ce16527bac0d11ef1022e2ee808a806f00dc00a869f1f4e2f6c5eb8041038b041c5e94037838a00dc34fc05102e63dd201bc03704ce160c17b8bc317b62f5c5fc810702162f4c5f9861108922fa42c884b30a5a26245f58595070a102c5f744ab814e16520e2c02703823e9a045c28b1f3d00de628808b02ae090c02681cb1f5e26a44b28fa7023612ac5f08bf917b2063c7aa81f5004e005401480c101a21a7c0e28f0917a6)) (q (ReplayFast.packedGroup 6 0x3f612b852f0b2100365f386210c4a003419880fd025607e46428c4918ee0c541728a9f178a40b42c38cb283f303f400686210c4a0cc40fc44818126025c25c41f982562f8c540902d03f100365f38bed096a120407e812b18e2058c095839d04ae014c5fd8be107fa15641728819159e204c00687710cca1b940468c39184a05d45eb855717d604ac5f082e5204614d45fc455787fa0cec409858906f2116477f84d117e512d624080fd04ae3eca240cbe709023072243c3fb07fa3302240c0fd0256302c5f082e515bd0e8e0318ee481fb2f6407e8be6873709842cc42e399222f8a07ec67701fa18942e785c30c420cc41d182e3190a32cc6248315203632c40ba82d5090d0b8e1d180a50132188431280fd066219dc6238175073607f4346821f05c630fc62181e118790b8e2e785c305aa0b8c18a8481090f161c7e64481989a31b2171c5cf0b860b546308bcb191a3fe417185871f8d0b8e7fe8481090e0b8c7e6439b8b9e170c16a86210c4a0cc481384b5073630fc6208c4f181e0a94546439b9ffa1204243816300b20c540598fcd0736308c025808d0cd21d34366858d0ab2155c2a98bc918be0a940fb8a370bd23db22c6c16318da31f41528ffe896b411c7ec8ff68747188431280fd066219dc81381630746319c6428cb31892013418a866f203632c462c8c85189202cc02c86251806054434681350152239425a858d09762b1a337cc8518920c5465986210c4a0cc463b82e50b0e2a7a1d1c0fd0cee0e8c5f18c470cde30c2171c5570aa60b8c51b466f98ae12e463684090cdd315e62b8c598972018c054840903fa087c2cf81e118b1315e25c8063015207f410f8c4d83c23172623c677183930c6654868d80c618943118f8303f90e8e310862501fa0cc433b83a303f32fec5f08bdb0ab20b940fc43a3a04e411c6308c6f1fb20e8c6468813159e2a7c31982fb001a32243b8868d1ea63eac641467781fa19dc03182610402066c610cbe31f4e2f7a33bcfad0ced2f1654b9003196119de33b840b0972188431280fd06622a065f08be317b63ed417290048cef2f84172902515bd03f65ec8be717da03f480386250b9e170c33b82d515023ec47f3815100b22f7c5eb8bfb17b62f745e7804d054a0ff40188135015a231c649839911852a062e785c30cee0b5454080fd9f5a03f256fc62109b63ed45fa8bef17b6130c5654a8d85ca2f12540ca8d17c119de07e80a71fba05d460e40fd97b22f9c02c867701fa018c12a8201003a07f41018fe71f62058c56f8c2115022fb2610c0bd080e02aa540cbfb07fa2f7c0268a8095bf058c02c8ade8c5f10ec77542e385c618bc7734adf8cee315c61380fd00c60954100801d03fa080c7f38fb118422b7c612c0bd081202aa610c677183b2fec5e3c63317e919de5ec80fd1fe610545f380590cee302c07e806304aa07f41018fe71f6207ac6138ca715bf2fb4540cbdf17de2f745e7824f00620ee4058811b98ca01ba07ec5cb0b8603f433b8bd902c6329464e8c6318e62fec7a985590a8a326c820851b02362b7a33bc677186232ac61046779956329207ec0fd0cee2f645408c1d17ce2f1c65986331ea632c25e3c5cf0b862f1a60ecbe70b8619dc2e5854515022f642e780fd05aa0b946128c67183a32cc7c982a514813096540867717b2173c2e180fd178f0b54546c2e517be2f5c5e38bfa950319dc5ec85cf0b8603f416a8c7318ee317c60a8c7d054a2a047a98cac950331f45e485cb0b8631d42a2904314822a0454682e3090e120431785570aa63b9a33bc67717b118c631882e1201519de07e8be11956173c2e182d517be2f5c5f38fb5207103f65f080fd17b2172c2e18bdf17ce2fb45fd82e50ab22b3c7da8f530a8a40845f540fd981619dc6238c37184a02d407e8fdc988f3f746058be10cee105c07e8c47195e327c62680b5196d32be65780b51891327e172862109b612148194c47993e02d46234c3997b602d45f74c078156008407f46778cee092c1248c628cef30e463940fd882a309c20b83ef18e2023433286670cd21dc43af874d0cee1a3c3668c0701fa025c091c25b050503f620b904505422f645f3805101fa3ed409150458626105461390491ffe41146145049882a309c631904584b6063c80c81d0980f19943b8867718e631dc6158c7b090a301a815c4112055308e8228c22a08f321463785591919402e241847f1dcd31fe63f900b18dd41162ac8c14a08731f428d8c5e9873093c62f4c2182ce05ac6108f71187141066318bfb0b96170c2a28c9b0a362eb281fc7590dbe1b7418d5005862a2a5a7fecffd20090e8e1d18c8ca07b3c742a2503b82c60564623503985ca0a9451e4247848e2fea81bc08d0dea199265bc417081632da81acba5094e2e22819cacb094e2afa652c16302ca3292818cba50b162e8a37ac7710de90eb603283ac980f028c07f812382c602a404e8059004e030406782010246047c1728c06a05f02e434e43b180ca0ec2811c58918b5091e123825118c12f1e1528bc58ab2290a34ec05304ae02aa006c6770d3a1bd400641f9862a2a7a0fbc16300b2408a0cbc097015209fa006c2e50496058c02c8487090200342ac83a103f220640fb83b30af200240c68197032a080c317811d026201a47738bc5178e00f4044502d882e40ae13285948e87) (ReplayFast.packedGroup 6 0x119402c805d0926129465887130e4a06142654f058e82158277fc88308f61f82426c34907051f863f0884c9def13cc773c7210e8922362b0888c90bf177438f43cf9c4e0f3a426c85f10993b9638f8e298ca216aa709c0bb0109217e43e805d00ae114c22684391c5221bc38a87190e2617a425486970e1a1e2c392846f08c618e47728883095e124c2648eb91c2610741ed885e9dcb171c408888f0c76185c07785d50b8e204444782f701f21fdc16b82d5106a073413981e69d6f1d8c6474ead8ad231d2714c05900ba10e4714887c892312a424845618ace1582175c2f905d53aae64787650bb2393e2b8871c9c7f17342284c9386c61142646c28905f60aaa408c5df0bfa1d8c3618c928fc303843f08c8d102138a624884a910dd323664686c51e623f222b0c5870ac1323602c805b1919389e39c86fc996f1c942644cb389d600b2658c4a5091932be12f830c995b10842b883cc995703ac2284ca989d613a40164c9380b2016c6494ca780ba016c2b38560994b09c41094c9f8e821c7a64ecf9d05d9326e381871699272044646c7e119130a2c1764c7980ba015c63c4c7580ba016c63a4c858eca1d1263ecc1b0bf531e621083cc98eb138c2b14c7384be3f02638c015038131be31583e498db00fc0414c67875a0ec41a183ec98cb01040e3416782ce0584632416782ce389c0b48e4e82cf059c0b1816b1c5131960b281631c7d164e205859298c715fc1f54c5f812e02542ca4c5d84b209fa037c0b100660f0c0374c5984fe315e0548430989f024c13f4c4d82e603fa624c0bd04fd311e20484b6988b31141fa83ff1d55311675b83f31d590d361a6834b0bad310612c8321187930fe2038382987b02f41414c3180a205cc0554c258e66308e01380ec983b0c9c3164c1389261c72607c0bd08612f2e116862c979305dc5e442c985920b0c2eb4bc984ce3c125e3c41307012f161a08bc388263c4a56fc28b05cd2a361e1806c95030dac01581c690270a6435786d5062d1ff630885508ff70254049830c846308c4117862c86470c8c316478386823c4a3bfc02b06d51df634181868ef700740e0423781260c42119c2370c5608ca3bcc56f0dfd1dde133830c8eeb1c14213477182e63e8a3b7c50903850d1e05d83df01090d161a383450bad1d9e3ad875f8e5213223abc0cf01fd0b4e308854e85970b2c2e482d28d431a847fd83028237015c08d474d815a324a0f9c05b03e51d1e2508c7883ef093c0fb437d80aa0df239ec0411e311cce02081c089ef176c27b44f98bb613e208ec059023901be02b806e83eb016c0fa411f80b2047a035c05700d50e8602e83a086f3013c1bc4377809e0dda090c0590241074602681d0873f01741cf406d80ae01b2038c05700e10a762ee829c8537177414d429f8bba0a7a14cc5dd05310e9602e83a48bfb17642fe46018bb2180227dc5db09f513ce2ed84f289eb176c27a472b8ece1cf2386c7670e191bb63b386ec8d7b1d9c35e46978ece1a5a339c7670ce51c863b387328dff1ddc39046f38eee1bfa353c7770d4d003e3af800e8cc71dbc33146df8ede1bca36ec6df0db91b2e36f86ca8d6f1b7c35b46ab8dbe1aaa34dc6df0d351a0636f86808e531cac39447198e561c62387c72b0e1d1bc639586f08cff1cac33f47418eae1d1a39fc7570e7d1c0e3ab87028ddf1d5c37747358eae1cd22e0c7830b811ce63c187408da31e0c39c46478da2191a383c6d10e0d1b8e36886e28d131d3434446438ee2190a30fc77f0c3d1d6e3be861e8e431dd430f471f8ef6187a38ec7790c3d17063ad85c0893f1c7424f46478e3e127a007c647001d190e321800e8df70b940b1824b060519a60ac86688dcb014c62246cf8bba3f0a366c0631e511aa60208f1e8d1f015477b408980be0222042c05f0109075e02981d6875701941d543af80ca0eba0efc05303bd076e02981da83b3014c0ec41dd80a60772100c063040107ee03181fa83fb018c0fe41ff80c607fa082c0510209020e02f80828103017c040408780be021a07fc05101fd04a60308128824f0184093412d80c204b21bfc05506fd0e0602a83808d1b0e4c07e467780c61ff2337c57b0c5919a602c80c502660472333c3df0861199635986318eae1aa22ccc57f0469163631f855b85de3b6a2abc0950b2d15562bf83e4870701541c143338c2211f2195c7210d9d07e61998629065507162c48bac831b1b4437d40fd97ca003412c83210ff60c32006c00d17c9023602b80af041a00c4035400d97ce2fb404680fd025618843128331001a3dc45f18bd717b60c540e28be117c62f0c31286231f7a03445e782391eaa081c7e7896f02e2255c2aa855b0c622fd207ec00d1ee2173c2e182d50c421894046833105b102365f381f904ae014c0068bed01fa2fec0468bc7025f01840b88c24811b04ac5f083fd04963dc45eb804b17b6057402e8c39011a19943b886431ee22f5c025805d00c218cc5fa81711ea604bc7f08beb018203445ee833b17a6063401a800e81fb03f45fc41f997ce00347b885cf0b860b540fc44b58096013460941f9822e040c7b8806117be2fb45ed8bd7049e057415281f917f615645f082550402009c7aa8171178d07e602e804d04b6302c5f78c3907e20234333875f0d1e07e40e88189031e08045f041f984b64062006c00d17b1))) (q (q (ReplayFast.packedGroup 6 0x2f44024878f10ea0a8c153824f054a314c07d86e70016032406583790a3a146487b42a797a212ca151c51b04a2314c373837900160cfc19e80fb054e0a8c87bc5fb0b821d8287accf7071233d286dc4bb21b543ce31682f101d9436e42590db21e50796359869903c943ce42584230146024421a847d1b9543c6271856909e943be273850ea147428c6ba46f18c020e44378876aa1db15442a784e70a2543ae05080910aa215f413f50e980b21d32873c2f105bd4396425847ca1c7142463245438d5e0a7a29fc5430b8a14fa870c14b0101437e284908ea1bb177c31a50db88e6119c43a50d98afe01fc1f64f4985f23d2286bc09f00363d5286ac0a1013e0c7418750d38ec643463578298a17306e43675057a0ae1802857d0af19c2331409a8cdea15f42bc66581371a3d42be09e81331991425e0dd857709f5212e85790b921a218444259097070a364422490b4a12f184484b509f8d623f22425c84b21724344308909f1a7d434604f80a3096e375a867c0511a3541960d9856d20c933be02a8cf1070a33ba425d0b910961844051809f096e366a84dc4931f2103d607c8d0a81e303d407886489097212c834c5f505ae41a2425d0b9215e212c0288e2f1a360e146da844919f6424e0838d4e9c5f01546e0484b8fe6014484d8053109638ba716d04d038d212e3e98051002200740e7884b0be6424c42381c7037238b285cd0c121723742866c2731b11432e682810b1a75204e1448812a19309cc18d50c783c23622862d0490531430e17b82d4a1834304434847510754306235846f108942fe02a80511ba2346422c8dbea17b09cc41350bb88b220ea85cc0a3013e12da85bcd990216342a857c0a3013e12dc85750b59a7e33ac02890b3820e342a858cd15020e33d2857d08d1b9921f60288d191a9a041c67c472390fa1c8a856c5950a8542ae2c48634a1530bec7a090a7862e429636e878ca14707846c650a185e6223284fc845030a207a84ecf310e4d426e07c883aa13302840488282a12f01546c950958fe6073c425509380aa014c848c4e70a81423e008801d038d4236051809108691bde2e885d503551b861f883b5073e0d6c37086f6870710541c1467b8a6a3f622abc0970aad197e1ed81f386860eaa004c1a303ad000e17282070006047400080090cbd000e33d86790d4619740f9800300d5197e120865ea1170d442eb4f0781a6005c07641f580ba15640c7826f03ea3c1c13a8fdaa1130bcc843cc1102a1421638f87410ab91c5e3a08716a10703fc16a4c0780a2301a840c63f1e2d41fe2fa854b0c2541de27184f28e871d0c39a84f50b6a16f42fe8f4705391d0e3598769053a16e42fe45bb8c4e0cc22dbc567094a41dc2dd85b70e86157283ecbfb04ce164283bc4a50ace3bfc83b507b8ea216aa77bc56f0b0e138c77b855ca0f303a40aa50778926129424450758b0e13e4271872f0e721572839c58509ca1572838c2f30afe01fc11c506f865a09a42d250418bba4102836c7210ea541ae2f990698c7a1852833c0e10539419638e8f310531418e23d8616a0c3107c2d1505f8676192282ec2f102a1416e7d384caa0b31d8c2fe4e199da218da6edce191c2e04d46ed50578ec61abc7e450558536414e35b876d0bf541462b2862ca09f127424b885aa09b15f43164ff780be018c11c82330afa3fda825c4f520931cd435950478512039c14d504585120a6a821c5d905fa12ca6ffc209040a37fa820c19f0d9d39ae3b186af0d9d37c66f882071cd540e62f28c2f8bb230ba819c2f1204940b627184f4a04f0e6424446758be219d2812c05f00c20542811c01300460702292c5250bad408638f86510b45406e2b681f105da157c80cc7410d8d1d563aa871ea0171c7c39a84f2a00b08e404d808f05053fde0098023038d1f1e2b385730f8d0aae2f282aa9e673ccc3c346558d6e3fda155c2ab0bf619543b65003886a0fa27ffc28b1e713ff604d808f04fd3fee328871e9ff3176463e4ff78eda17f27f9c25d034207627f0c03f01093f7e2b681f10ee63e7417341a7834e06a42eb4fdd80b609043354fd98332076275cce1305e6020a219c4b7012610ca72fc05d07f6198a263c0af0166332a260c4c1098e373272ece5f1d72130c72e4e5f897e131c72f4fcf82de049a321c5e70c6d0f661ec862c86e710541c04161818e05840258fdb18a603ec3218fa906e607427e6c56f10dd1e063c087609f8f3b842fe44f989c613e27e1c5a51f8319443b44fb39fbe122a7d8c2d90c2d3eae242839e8cbf081c035865f19410e862ac83a09f4f1ca43ad4f9380c6097c0554f8384c6075a7b6c0dd1ea93d4e022802c9e5313b478fc5f70bad3c66289857b0afa0222426c16d01ae0412206c40d10993bfe38c878b0e2e1d042c3855d0b6a18d2142c0b9010909f6142809504f9223e79886d6911b01fc0aa488384b20c4243eced10c6921be27084f490231ca43c547f78c7a18b23f0c0d1024d1e862c38636828721bc3a487e1102219fc02b87f70f4201640a18f1f02fe220a408c7f70f422044447849b1dfd21be02e805b11191fde3fb87e0906b174428647f790fa2044447805900ba3c6441a82f10c7a3c7c4418493094a32c438a87190e1a1e2c437843b1f8a3cb417b87f705ae0cba78fc81108f6223a78cc811111e3c6423d88829e33) (ReplayFast.packedGroup 6 0x35146a1888b0942353c30880f11a7a426419e832881e301440fb8d0108ba33846a7861109a6222c1ff824304fe18b471781931b16131c078427f89420cf20fbc3851a91058669f81459ace064413b800b00aa057c0a28be519d6364c6c883ff070a0cdc6cb816104fe334c0c981f684ff198405180910092006c02b80ad006619b412784311b1e0ecc0368131026a3f3c694416180aa364c0288d0b08ba0ffc05180a10dd20de428b851b0b2e367a0a2cd67032209dc0058055028a2fac6788dc102c218ac87b8e2f0a3a436c6ae416180aa36ac13f8cd5006602b45f5815f09420a0426981610c590a0602a8cd51b562fac26d8dbb0c4e18fc1e18e2f07da4264411823d1b0e09c43dc427f8c2201545f584a1032607dc26d86271c5e43b20fbc4d3050218b20c9d0f70325058605180a101220154024801d08620ecc2bf83d503f636e46bd83fb0492046c103827f1b0d051613b819100160514250862709b60a040b0815f00a207dc68d8cdb015a21b2140c0a301220f8421841f784ee11ec00584a1067a0516005888b04ee06440b0862d09a6060c22e81448307014468783851a2905160c882770016222c6b381610c5a134c0c1863f0c1e0ffc0af846510ea209c2ef85fb0ed2194442b814507d9060e6778cf4828b1764413878f08ca0284048804902fa060c3cd82a321b205147af82811ae607dc69348578bb21e3c00583ff02be09dc232804910ae107c2b885a303060a8a445c4a10146027c028801f00362f5c1d88f5508ba3ed4433433d8c4e0cf426d486d80ae09dc0c8800b08ba11ec1ff8d6708ca01245fb8db517f20e146e784d30c5a159443a82a30f7718047e085a2844f01445eb8d0f070a345468d84d30c22404a0b0c05102c2337468d90e10c22439a0b0c45d014200740b087bb10da33ec66d822721ee36340fd888a90db18943158011003a18440e087d9a1020b7a3ddc011003a08bc0e0416188ba18ac7f4862b19f6358c28a90f70f761f640dd886c81e3027c024801b066e1eec17990e1024e338c6628cdf031600e402b80f102c1359e0c8827700160154029805117be35b46b48d0519ca35ac22e83851ade35d42698611217a18ac87b8e2f032614743dd8d8b1acd42f60298bdf20270cf43164fe98c2243b2717c611003a0b7c399908108f90cf6051809106793076273850c897f1da4300419184ee12fc22481910016014466e845d10ae028c0488431083e33d225fc277089212fa5f8c05102be05a46804869a1d6130e84c83298652307225fc363097e33ec3fe8276832309dc224819089831adc14f44bf84ee112467542778016014c00e84c104ee3fa487a84bf098621a46c48dcb1ae20e146d890e303c23582434c4bf0986128422a8bf1218112fe02a84a100a236ec6de8d111b8212fc22b886917e31354306847910e926de2fe8f47053509de0288d81211a130400584a100aa014487e89b71b1236f468b83ff02d2117471782770c4e136213bcbf30f1e2fc40298d7100a2345c02a8dbd009218b487c860d104e352c43a8277062a0a8c7af4e2f9ba626de00584a121f613044db8d8d1c5e115480949b78942015402889b71b0e344422b9012936f02440518431094243f422a8387136e3614809c4d90c7e42f24dbc4190146028404f801d08be438c1ef823d0f7644043169013136e2f8a880c60d0c7e21d44138ec921ff3f0464750fd8c52136287dc4c10016128402a805119d233c466e845d217a028c048843521f318fc26c50f580aa43d467844c180a213046c0cd0b1b023662261cdd30712373a260c00b09820ca484c44c18942136484684c1218201446a58dcb1a2e130c22e886889834234250805500a235146de84c11a22115c43450f78036004417980eca1e715dc0dd829f21cb412427d4227844e1cca22fc0a30122117a870c01b002203b286dc1e11b0d40563c08c8e9fd301546c98d990712365a6c0c10b1a7d222e6c082070f75116e6e083871b69064e048801121c1032e1938c3c8017002c0c9845b0196222a6c5c0a1003a080c0fd8d8b199a08146674d8b840e08346aa4d73904e09c43dd488b814602840488055003a37446df90bf07120e1c6e68dd71b66438c26c86270c5218fc61e88270862362c1ef8271047a1eea22fc3dd0861116e0c9800b08be13442698d9b1a9a375c5fa80a10c22116c6c58c3d21d6307222dc0511a32056c5fa80a30122006c00880b30ff210c42248db321e60ecc0298d73048601546df80a10092007422d857f07c2371c0fd8cd907f235fc32fc033040e046a22fc00b08be032c6e68385089236ca326d01517c11476050809104fd1466051801f076203f222fc055019636fa22dc0a301220f54218433fa0a63f2219ec4310af615420c9d0e50146027c0c984b71ba10a9e17987c08327436c425888708da21a2005c00b0323015467840cb8146027c25c40c98a12338a005ccf90016212c860847d19ed002e0298ce500a2337467580a3009233840ad810b19ee134467a8cef19f60fcc1c280b50c22002c1b8845b08be03240c880cb00ae0174662865f19e506460298ce501420244127824319da3fa467440cb82b619ac32680ca819333dc675861100a633945e8818b03260324671872f0ec2142427b85fb1115032e07c81d08193064c0c885c08017014c672805119ba)) (q (ReplayFast.packedGroup 6 0x32240d286ce8f031e042fd4c758b0e089a61dc2f915b930ce78985449857161c7af4c29808a0fb25fbc36717e306fc2894bd58eca323a321c5890c852a3637f8eb68fa7002c3e948b58bbe30ba3ccc00b0f31224e64285608d7f129c35f488b8ade2efa444cc1b0c01221e2348c7c90fb15bc2b38a2c80070914001486d8ad241d2370c3390dc121a66ff8df08e8715bc3a14433881210ca366c56f0d9916de2c385b690cf159c77f485181622a32248c43b0921208e2498cb08967176425944cd8926133213bc02f04ed13e62b484f88fbf159c83947d785f63d021e6c05900ba30d478e8c3300b630ac0958c29202230ec2e585c307991f1609680291efe029c1d8816f00191f0604f805517d6028c44584b917e91d360b8833c8e8b05c409447018926126442c43cf80b2016c64443cd8a3615140a14215879e08543a684a10bba159402c805d0ee61c44246887e842b0f3c10a85dd0aca017402b87010e3e1d143a688850c4e10641e684d48e03159410a8c790e0617742b2871e879b11943a682150aca11ec02e805710a2224420f83cd0c021d9438047b981c20a7a3a6c05d00b61d342b0479f8332075a3a6c5650bba327a3a2c703079908562ee856500ba016c10a857b10c2327c2b04215842a17742b28889193e1c8602e805b0ac108562b282150e8a15fc3908860842b159402d80570376085435585dd0c3d1d162b287c50e4331d427187450e421b360dc84f48c5f09a419a43cf8c5e1b343a687d50aca017402b857d0afe1f7c3f387d706b20f3c63a474d8e9a1f5c24a87dc8e9b1d34317478f8b0e168a3a6c57f0d9b09bc3d446678896171c309462f8fce161c31787a90aca017402b805b04261a9439c85608c5f15942be87df0fce31d47bb87510b4916860da857710dd164612b81dc8b1f009c00a81c68a3b06640ed4519990a17ea279c5d30a81131e2d58fc10c01130e2b385710ade2de222fc4a90c5d10be2c4858716ad0f2e2fb84e70a750e0e6e78f151ba50de683685a4867b037c7aa433382e21f82153c0b107ee046a152c4971e950a8e2eb834504ff13bc01642278bbe3322111c52d0705060e0d086cc81af035c34f416982d2224c0dc889e82d306cc0da88b482c3163c0548590827f162431b87870d7a1cac15485bd0a4103c601f8080818715d4279401f89320f2a005c01f0186002c0288d1700930434680401f80a2030c680800b0186014400f8cc7027a01240b080e1014602440aa833d086a345200fc0c300a22f540b0846517ae199c078800b211a060c68a90cf0846184443488871a12007c0b4879f027e18043b185a10dfd007e867805100a6341400f801106d614240f08d0282d3030c028866702c2423468a90cf0c222f5c4348d09084601fc13787c08093058406180f1014602440248355086a060a024c16100a2030c078800b014602840488053009200746828d0102d2343c1118d15085e14741d983d3198e344c01783f921ae33fc3a682490402341a111c0c300a2014c682866701e2002c1f990cf084602d486f8d03006a062c1138d09048609fc66382a3044633fc17981330f3d09fe211800b027a0834153833c844f18ac0288bd7098505860b084d100a2030c5eb866701e2002c6808d1917e2089c41382a50f7209fc66342a587fe014404880110a3a3ae41518d0f07660f5c67f83371a2603140998485073e3e0408f427f80a2030c0b080f10cce134468c8bf107fe3404005802f015a04f413f8d1a85031214689427f80a2014c68280490a3234241218fdb0cb60de40358d0304060a02113c62b08be089a111c1690122014402480110546021467f83db018a344c680833b02b219220b4c0a100a2007402d80571a0e088c66341618186014486780f10306058486f8d0282c30144061866717ae433c30888691a12014c07dc1e11a09030e0b4878f0016030c33380f101c2041c1998161054a028c00f84d11a9a208c22e8d3d10ce353c13f90d71a3e12146a383ab07ae332c26380fa854b18446a741698016041c3c7866719b6002c078886d01860384051809100a634ec6a4845f0a3a14646658d3d098e03ec217836317ed03ee0298d3b0486015c5ed882709a221f40b483ff08ba03ec15082a521aa350266dcd4f020e002a66ac56f0b4533267ae863490db002c083886c8447088c0fd43338666353a662c5050aa121b63c78667198a007c0088bdb1a9e1844664836b0a0a21b2664c4191e4e15446a7486d80a634ec6a7850910da34e40f08d3c998b007c05183b097ef423c0f08d3890db0ca416f48579f4e133a413c4d30c591ee602c805700b6028404f801b003a1ee46648ccf03f60bcc09347b980b20174048801105463ae41eb8d2e8d4732843518fdc8a33146405087b8904714640508d4f0f73184461e90eb06511e3e00581090f1d1e6e39486da8f1f002c3bdc1071a951ba62e385d505a9199e00580e12169147605180910ccd0f561e9843086f30834035433d88461e7a151c09f00360524093428180221dea13bc13d015a01b20fbc5c70899064e28681918ba21142078c00b00aa014468881071a89002e0518091001610d40c8805501e205166c98d91070a365a078c19101e205120b0c0551a8635241c28d44828b01546e08db5070a373a078c2770666002e0c88277001601546b3814502c2) (q (ReplayFast.packedGroup 6 0x15a48fd50c38e123b4421d84a908c618e407790c2a2e30d548b8520d86ba11427e9c5e901f21f5c7e98462a4172f548c15209a3fe3e2a3c0c5df0f0112fe25f84f4a1c31a9c36a4ee18b0e3b82816c5770ad226ea360c6c1084d12fe39a84be9dc315dc2ed86ff0ee643843a887390b4a08148fa4c9b99361802351c18f04821a8a64dcee120590f2664d83c89c3338643a7510f85f6161c887520784de07a2902c56904e60de481652038bd210ec2548fb30c7148062548b5c9c8303e423783711c81405e0329016a3ff045c0a751fd8b0e18d48fdcf8f205947e613690a690af108442b51f784e61692391c5e90b0e1c8c265517b894a45ea8fac4e30abd47ce2c3855ea3e306e48f851478ace451a8f8d08b209240b28f7c1bb218b4314816503fa07e16aa764c2711d9247868f083169b1706146c551ed911e0a6a338c6af0ce147ae27285ef0b0a47a60e78520a3cf10441a783b08e2f1c5c2ae510787320f22882d105220d47962ed90e0a3c709bc2d451138bc6444a8f0c6510db1477e06d8100a3bb09cc4b45149a2923b1a65bc493196e12228edc40f0759476613785a4a3af0d5487651d5880a0eb28e9c26f098d47462c3916aa39f0e4c1aa83e48e231c4424551cd894e351a796c43b09463cb28e5c5871eb947262f38b3aa38f09c42d2497184de09cc4b851c58b0e17ac31a51c38b0e40a637f9028a38345a47e08f4ca37f09940eb51bd89ce14428cec18506354426884919d127d3c7e2738f1e98fb187c35b82990b7231f28ddd1bb0ad615b44c751bb96ea15e44d751b98bd618da1b3c57b003201ec1b39190827f17ac09f51b78b0e12ca8dac2890bca0aa28d9c26d062d400e02f8065011e0274801511389ca161488951b181fe0b2a8d7c421084627c28d6c0e908a146ae27285850abd443688683eca35311d423589f2a34f129c2528a0ea34b11dc2388a10a347176444451a188fa112a8cfc47d08a546762bc8a0aa33712642498a02a33311ac4d1519788e211e459b4f398bba3ce28cac4231d91464e24c849314d1464684783eaa31f02ec21a518d84aa07ea8c5c42109321d9a8c4c3990b6d461e2518cb71d8d461625385e90b0e18d23afc75b094e119c3af51838b0e43728a9c56722a546062a38618a297159c8a5517f8ae6254a8bec5891e453f2e21c85bf1f9545ee2538b029f2f0a242f28f96a2f3171c2218612a2ef429c31b517583660a628b9c40b086945c621c844aa2df1d4c3b285fca2db12a486e516b9f86323a8b4c5890b45459e0e991658a8214f48b1c4151e2545862538469044d457e2548634a2bb17942fe4fcb9f9611428adca7d092a29aa7cbc1ad1f2d45662c3855d0b6a18da8abc1b3211543ae2f290eaa2ab1bfc36a831aa2a715cc4dd515181ce0a7a7a7c4a71e9d453e0dd91458bbe451282dc17f20b545361a183aea29715c42b98994a2931c3438a51478ae615bc4d95145991e3b8c3b185bd21a1450e01d8080a28312642498b6c828305fc0a0513f88d211cc59e5075894a41d289ec49909262da2358c0e702fa1ac289dd13b092a124c5bb513b974e12645b751398bee13bc2eb5137807602e40405135895212945c95133a2662e9c24b8920a267124c24d8918a263281424a8a1aa25317442e39128a25f44bc4598497143544be249849b116144b65b88495174144ae46e849311bd44a60e98544a24f010c1b5512581c24112891d11109f144868908a05093a22ca890c499093622b288fc04500821142327c64f0bf910de21b860090270bec4094fc78ad23f1c83b50d5a1aa17ea785cf0b20ed446635b9118a23b162c2f38634a23712a45c651198b720a6288bc4a70c6944562fa82d70599444e1b8846d0bf61da439f851e99671454287836719654446824829ea21f429c7ae510d80ce085a869d0d31d99442e0dd908b85120a621a7c34f21151306260861ea0e71c7c3a09072a20b15a488251098ada15ac49a5107a20e15dc2ba8994a20f26cc2bc8b78a20b15b42b58990a20710442a2510180161fca87ec03d010543ee824829c8d630bec35850f78176020a87ac405075543ae2ee8c7ca1cf129c82d50e189c615a486fcf0b09e9434e14490d2a10b138c2b49084a1af0f4c202844b087e0ec286ac7630e263b1a867c405086943062f98544a17b3d1c30050ab90221322847c3b1080a0fb2846c17f11c141d62538b8499570d94655505985de1fda809c0d101d93ffe2ec85db145d3fa6239846d172121560058854903f002c40f4fdda1da1452443c5e3110d3f6e0138029040202a41d84e2f814a029c7174fcf82de0c323cdc79b063532de3898cb69913045c6444fcb81c20a6a7d3c63b0c593e067e585fa9ebf1ce43a74f5d8bd60bec31b4f4b81c2045c0a9435186a20ec279ec4e50bc21d7482c4f35834a2b7a78ac5dd1ffd3bfe17c8c8f1e6a2b7a75ccfc91d6f3d1c64741a98a8e42420cdc1a90336143a717c20100560ec228cc5e10a321f7a6ffcd4717ab2f543c34df19e7a18da6c5c729099d1ac635890449a03151c2738d00983b151c60e4d7b9eee35ce3a885a29adf184469f4d678846168a6a3c5e72155349e27186cc9a3f3f342d281e10a41341e2328f449a0317cc29d4cef9e620a7a66dc0f91e6d332e2a18762999312a45c74cb18032071a3a1c1b90e85327e13d823c98f3) (ReplayFast.packedGroup 6 0x110407f4ce79c0612ec67c804f062602b40ac81870d06015c1ff8663047e33b412782530496339467e8ce7034214bc0ec52dd82de3dfa96dc04306d616040158c650465385e18f92ea9c0718fc96d8e17089213640988449008603b40988333026a019c0678cff0262042c7014e17a5b604f409a8e168e8b13643a2844ca5b718fc96e84d925b611249718131027a33ec97987fc8a9b0b6c2a682bd85620af497ac5290bad4bce1b192df1efd4b8e09a813d19bd4b7696d813d026a04c426892dd02620ccc098813525b6134402192e2a5e30dac01480eca5df0c9c97552ed8f8a2f62975c62d07ba303a974c4d925cf102460752e5849e198a971c0ed019e34ce699810b19fd4b862b9856f13054b7e04980a708614b76226874519bd4b6e31f84dd089204f431f84db026a04c466f81711efd4b4e00a92d29c2f42cc7b88e16a5b307ec67352d782ea3e8a96ad29919d1378e02d80591bc54b4e014836a8dc71b8c33048e3923a061447152d18c7613727f1c4e71fc509760d0825d03ad4b3643a81dd01b6029408250a783ba02947d14e578c8609cc8534e4d830a05fc46d4e1b84ca0772701ce031cae04f409a8e1b06663932962c2690b554aee3138c1ca29f15cc8a7506f8b0e35cc878506d85ee1d4483740c3883e0d642d1906d01850cb63d082f706593cf6765844a994f107c8b44ca18d6e1b3a350c4970dfd19b62ec849d15190b862c385df0bb2139464784b317aa45ac95a87630ed205ac139826b04ea3ddc39f8651194e1f7c2af851f0a4245a41fd804f0676073c3368195031a3cf45468483076e0e7a0cac2e1032a1a84650527f89c61cd43a092bb09e942fe2c3927f066209a48b548898bb212744444d7b9af61572799c5eb1e663d0243ac1a303b503160628159023d212e2f1833e8147028c425847c908b17a47998fc481472114051809f096e4b146e84845a59a028c04f84b7108a212c43a4845908a129c85f484ba58a212a967d0a524d94b3623b8844a59711f42264f8b82323e2a964c28b05d14b1e14882a8a58b211400584a710754b0e2c48ea4a583174c2e282d0a57f0a2c2e04fcb8d5e0a2c7e585c0a57b35a428d8d92a57747d40d681eb04694916273805500a64912196c2690659347e270856f0f0a1e1c3c487310e56194468f52b98afa4ade0c88512a56b09bc2b9916a908b002c42252b380fe318a90ec569243947d62b491f4a56318fc26d4bf78afe2fda83bc56920ed30662bd8c18a51715f49454fff8bba3ffa957c4c9102218e2956c5db0dfd4aae13d827901554aa624a871ca0f33d5403a9078a54f0a2c82ac0e720a947b68f6926ca54b159c2b88b80a54708f411d82790401327e2528f4080e701cc64f52a1807e010c0a6529f85f245da8cdc05f00ca0faa898d19b22614a7627483610a19000e0578002a5370be44e85299820e342294bc47108f220fa910c5df24414a561788154a527128426c529182ee0c32947c5f70a814a361d7800ca51713ac0de850e8337066c1004df185f237c4367528983e208428ccd199136142ce69f90b319d500de5f18037179d4a0e14592829d370b7c74d526b836649aa8c3c493230d4a1e1b0843f08a14a169428acb092a2ad2942c49309322aca73ec20515bd399e0f58ade90d321a473e8df5041a399a93dc06524f5250e17d82f912854a0e17c82e8a5032f8c006864d17b9095612a81fca4ff0bdc2594037839600dc1038be090a300cc4284c71804e31c293ec7c102a20554030927301a23dd4021800d24f70d0c0165279875e13a41a18512a4ef33dc3bd8d16a4eb097c100525ba4b62502326c1cb0c9949ce01580271eaa3de4053927187620032937c4510b8e17542208ecb033231361688c4d059948862f49220824b04940a74c8d8bd63232936c2f9063149ae8d9888f0d9d3aa67308ea9062a3a2a92bc5f724b2175a925d24b24ad49a617c8a38a4cf2b642538ac8a4cb15e410b5255a4aa35628cbc477232d498e0d981e2a4c306cc367525f85a2497606d85d6a4b7277c0f88a34a4b30a4c92c523780a6028491b4347807e0d1a92ad2551b05496614a802c83eb09440fa525795420bf452a525583c235a2929c43b095217b2928cecb005a03a4226524f80fe0fa251dc2f91475493617c82e6a4970bec17c8a44a4931af43c340d381a603542eb524785b21852909c5df242549162a385f30a81490e14a82cc9e6b1b3c17c8f34a4830a2c1448a3ea47f39ac64750a984e642a265bc4a5196d48f617c8642a47709cc91cc41f246948de028809f061a0b2a844c0ab00e64222913d22713cd48d62b88ee4a3630b7c8d8523388461084594475584e61d525eacbd521b948c64cc846f12fd319e2c38f228d233b443d043a787d2319c1d38690a36f0bec8db522f88e211e44be522da1ca0a625a3cb31092a2d1a915c4a1202948a62549182a44f12a44f252259a8e28c22b1c1eb0ac5488e21f835d089548862f38b9c8ac70e4c2b1521f937206ec519521d89c6157280bc411202d36b61cc83591b59430e2f490c2a43717dc29e521985f60c5a90bc5871f8618026b9c7311ae548560da92048e231c443b952138bd217ac53d5211a14a18da7d9c5e9095210ec7d98634a41f10ac21480aa910f176444350fb88f2260227cc1bb21f613e2276c49516e909fe276827ea3f7))))) (q (q (q (ReplayFast.packedGroup 6 0x132e0c2879b099521e617c8ef490af126442b486985f221a242ec57b06c6466a42dc87910ba124c42d4879892a126443c476789461d9a38bc3990ad61c5c2444d318bb64212668c57f1de1333e14591ec8963027404c847b096108361fc905e841315f4840420780be018c1068207199a08146684207840e08246ab486980be018c43444f38b9213ca106cccf1aaa08346bb4d2f850608ca696c09d01361652659c57b196534ae0f2829c9997332c6474d258b0e4ad2691c02b00520a5a689c57b0a1906461b18191183133fe2b5849d0dfd33e62b491f099e718743344cf199e22b2c24d88ce99e3125c24988d099cf0fb41f4835507263bda66fd12b0936125c58744eda28213b45d24bf18afa0da45f84cdd89d606f460c4bd18ace3fe2563c2f9242249b254ec49b0dfd294686885bd09ed19562f286552115272651281b5127526b60dc81b3135925462de82988ffb15bc8a247a787be31b23bfc56f0ae22d7a3a2c5691e151c1e0bb84d88df717dc16a42ed851607c417646f5a3f61e82378c1b9247d1a7e2f791e88d172f34931468984d249fa342c0e10d091a1e16682d102e6497c07f46859f92119485e42c183460b02341c0170efd0b0613182c103ad022601d80888cd306e48a2465b89ce195e2bd83630a1915362be850e882f107c2d543d986c6112a1dec1cf258d0e968518d62851b0a3414d43958c4a188c11a928086df012c0278d1085ff18ac0a842818332319213bc5e309463c82130c5e91fa9094e93883430019093e2ef8fc6847f010c225413d8876409a08ec4171f5d031609e80c5023908862bd8514827b04f408e41fb953a0bf452841ef84c208020c3c567030e1d042ae91590b5e195a0c3c7890e3e16b431b4137880e0e0208ecdef02663792062c1371c9103060d981b5145d02368b785aa80d701ac4e481b312a101ae0dc81b51259000631f8313097602b470180010892111c0628f8d216e01ac178862d018207b408e832103e602340f0865d0d12061c0ad8d1b1a0a14142a582b504c600242f9854c823b000422480c500d63e3431f82f109b2137485b840925de0cc2060c63f05e2142c06083310456070a060c50b216e18fc26e83210182142c1ee858081830f74033822125b501ae0008449018a3e3470183130976030410190810afa01ac39e81ec80d702b4018806b0cba1a240c3815702b21f8469940c180021124062863f09ba136470184bb03de3e342048043015a0c4c9778e1701da0ccc01380c11a6605640c386851f0a04748c68d7905ca363a0f7c1f30c7e136425d8043015a0c4c19980ed1a6605640c386850cb602340f741f39a12042c6c441ef98e207b66b0810b1a050626872829c804b00941b5412181a603b2064c19d18c90316000863f089202fe7fa84d8800318fc000810d017e137426c8cfd24ed02fe000810d015a380c0339295005e12ec18981070192015c09084d1178a02fc7b892d71fde009c0c48159030e1a1434586831f0a196c19580c500da01ac1d982030af203340f68d97077236520f6c4950542015c15b82bb03de37146d2839503d907be02b83b91b72368c1f981ed8df607b433191a30f4d07b611f824f03f635920c4cd2d1a5234c402783f3056e0aec6958d2302ba093c56340bf815a019c31f8313097634545eb8d1121660fcc0c4815d02b2343467f831d0642018405f929903da344c1dc82770cc21c1c213800b0b3e2f2468e41ed87b203320c4c02f015a061c342865b00da0ecc1dc80cd1a25048600080ad1c06019c94a84bb0626041c02b863f09b60dec0908d1917ae3444859815f009e0ffc0c386850d063e14331818919fe4b746868253048a347496a840b25dd062668c80c51df20a02090c63f09b60dec2218001015a380c01784bb0626015c77c812102b2061c34286831f0a196c062866900da01ac0f681ef009e198c0c48d95090a366a0f7cdbf090a36e20f6c3951b8e0ffc6dc418984063bec11f81ef031235fc2428d7c831307ec01381a7057e0402090c0ad1ee200040178067252a380c02b8313097634d46968d291a5e057c027833b030e1a1c34286830cb6397c035823f04060484007818903da07ec69241219ee20304071869f1a560bfc45340c98c7e11ec7a284d925ae043468b407188da178c2fd8f4722e9000670180010c7e136c25d807102423372038ccf5178a33c467d83f3009e02b402b83131ee23fbc66f8027002a00a40608159030e1a143418f850cb6198c08e81f300e201ac1d9803101920daa0f9c23f040607bc96c41219c06000431f84dd09760c4c056815b030e1a1432d80ef19f642cc3fe8bd30a0a14241948ce3011a33a2066c40f03e5000603392951c0600040668cf906f623a4678845d19ba3dc466f8ef91c4623aa000c41900ce4a54701863f06aa00047b8874508ca11ec268812119ba33e422e86f1121d04861bd8cf080030dec6788313015a380c25d8cdf02b2061c342865b0dea3e141b782f7000203362688cfd1c4100065e88cf91df20ffc679833b090a0e9408f8121073e000406683bd1fbe01aa1b7ccdf06de33ec67384d11c4333dc70fc10b19b90dbe0278313015a380c25d8cdf02b2061c3428f850d06019c94a805719fa339c77c8e1f1c422414090836f05fe198a711c48519e5388671184851c4133f62688175089a) (ReplayFast.packedGroup 6 0x21f485b89cb0fae27b48ff826904de49a449f81770622025412f9071086147fe0978a350b5228c42f991bd09423c8c20c863b09a2184c2a3887d216e272c2d5874f1da23d04714c2fd13b91f5e3eb82731c521e2285bc5a9146204bc51a85f30c7646f479184d10c26151c43e84191e8a27b413985ab242e1d62791c12f216e28d23f2c2d71e1516a60978a350b52106485b45a9a37a12846a387890ca2179c2c4812f146a18ec79185a90fca09a41398e49023e27b268fc5891a3e351a8fdc2910ce942de23d92d0a14b17a417c8c09214a18e27e1c47b08991f960978a350c7615942b9862d05e624fa388c12f146a46f40ba847b01fe033c06d844c8a7f125c08c8710874f3f0c2fe412f8bb246f42508c8f202a1d8c17b853f13ba0be44f6863f216e047c54682f1237a1f942b285730ae224fc505827900fe0e9c0978150a16f17648fd92110dfd155607091fe8a7f46f42509015245a187464787690ca246f42508bd5202a49fc2d584190b1228c434c85830bf218fc26e90b7141646f40f481e7035a073494c8a2d0aa206d429f893f178a3c742aa50b788ca42da94cc4e7183149fe17b827313da18fc93450b78ae242dc4fe522d93da0be44ee51bda37a18ec51a85df0c7e27b413985fd0eda485e36e8c0913b946f650b922d253228d490b8573127e15944ee92111de227b48de88b6a45b4b1c516922d09b2119494c8a350c021da432885ab0dde49fc4f691d3127e4b64505857f25a94b6623289fd06b20e42963d299146a48b426c8465258e15f493f89ed05de18043b486510b46160c2d5862d24d22f6c5fa815f18a14b5617782690c5a47ec03f86f924d14b1e94c8a35245a136423291d3127d49fe93f929988f6136293fca350bbe17f43b48651245a09cc2d5526984d209bc19882ef127d48b620c84daa43315cc38e521797ea12a451052118aca15cc840893ea3f722dc3e28bd913ba046451051bd82fa17fc0d7926ca24b151c83451118ace485a82dc9e123f626fa70cc5870b122f02290c4e50b1614821bcc26f06f135ce2b785871ae641da6abce190b452ff602d8bfc891b1254246428d9a460d32087c0f9021d05ee14686af0daa05ec4a38d5712d209cc90c4d579aae0a34359873f0e6a05ec4a38933130e349c4c1905b23d6261282dc63d0be6184c22491bc9aaf0a3435987351266355c90881b921e2261a6abc28d0d661cfc0bd8947130a47ac4c3428d926605ec892894682f70a344b4817b1e8a119416b863d245a11ec4be8981094e355c44a8f918936416a6abc97d094e17a491682f1065e0bdc7c8828f892625fa0bdc17b051d0a364998d5705193f36888886e9aaf0c4c13e82731f9a260c0dc8d569f9b151c4c287b59cae0be44ac428f8ae225ec60c92e0851b41a44b4817b0bea24cc13e8273051a260c28785110c4e1124309428d837239c2106d1111f9905ee499817b1306038426f925e82f703840bd85d30b96174478f8985130e16140dbc1611b3d05ee2e985cb09be174449987b505ae25a4139925f13063c7c4c289870b0a159c2d287510ea61d643578f770e561b7414d829f051a1f7c7118f2b21920c5c2dc828f036e05ec125820d0a3d497e0dc91110d990b4624d889481bf0b3c168826301bd4976282854aa49f11ec30d522d8bba24ca908c547130547ee17d8e56a3e30bf44b346e3837247a21adc03306b61b8c03651e98bba1c7c30f87350d6e47a28f6c57703761cc435791e992a213d28f0c6dd24d947267358600a31b0be47e2516f867a05328acc28b24591d9e24984670ecd0e861fe83a0a2830d347894f8f9f1e41da7d5c58723e90fee1fd8faaa257054401d814e841b0174106501983e2388a2afc55f20320b9a87bc03b21ed434601d8082821f039c0878671208942f61a6837e949328ec52450b7883e131a851c5c30b193f560dc8fd5053d168669c8d3d03c234ea1bcc5730b120de42d050859952144282fc4210b4541562b8866c9deb177477a5027893a187a7fac2f3029d3f5682484f69c9f12747274fd1a3c216927c2c029003203b27a9c5710ade2da27a3cb87094e2e8a675cd991a1604246754f218b8e17541674f0b8c7e3bee178832e9def29046de4e5f8afe10c2246c39910ce1232724c11d17f50f2624a856b07320f2409e452b80a614aa712c28920a9388e2b391aa9c4316142d14e178afa144a0cfc19f22ad380e1aa839325650aae17e829101f211c41554def88fa0f6225bc177096d377e05d8080980b01ec1b283ea8cfb15fc92746798ba61714166465d87ea05ac33143b987b645320c6ce25026a377a08fc2f1066100161fa80b10772121408f867d0cf2063432e839f000a01b21ebc3d71c26006487a43a186720e82295c1990a550f5620283d48a7310c42c6843483470974602823a81bf068c0ec40dd81ba037c29b45338a664bd229bc5370a72175a6f2c293225244e26edc1a70401371e29a81d89b8b1e0c7898db9869611426d8c177062104160b9810483eb0ff40fa4da381b249720aec15d048a198a295c3451ea514962958524987715f48764a419b620e146e540c5818a376a4abcc3b164107ee0fd82fb05f229024a1c943128a0bf44ab4a4d949a0bf454c4d7f9fa20c626bec2f905f628fa6bbc2fd255d359606e81269aab0bec9344d35887611823cdc5e92391)) (q (ReplayFast.packedGroup 6 0x2c055402d801600b240fc00b1d9520067bb873a8ff30604864431b84e605f418d47f39d8e25fa3e9c6e10b451f060be80e7213d1ede0d690f08f331ae48fd4781a5be136a3a1c31703d609a483846898afe4162193c32721e117fe2bf807f04751686328856f0d121692193d2110e6d0a0e1778334814702ec21840918ea231f202ad1552271014e0e9921a80a317ec7e08ee6803b02f434e40119b4603fa005c05300a20154865809105060044051800b003a014492287d3108e0c3e0dc81ed83da34e202ac05500220244051800b05ae014441d8f510fe50a0e005805500220b5c84a40918122028e051847b0021007602a80110c7a00720f9c0e1136d006e31f82f10669004642a80110fa60b6c18740118146002c41d85ff0ec61abc23880550f82014c028863f0b420b2c3e9801105e2200493086f103e61eda008c01d0fa6002c02a87c1003600443cc80ed01ce0a7c3a182830366211c193904d0f6d168600582f70f0212a442041f3a09a211a09fc1cf027d0076008801d03e60702141c05319c633940f08ce883e7015417787c100220074716409f8bca0232048c0511b01015604f80910ff2015207dc5a103e6042c07d81ec80ab4264005881f00aa014414182731a1242ec6c34283a19a207a0fbc1f31a790286792847b03ed024605080910506027c40f805104e60b7c6a7927d03e548de2be8ef0a2030bcc11a50b58bc242d24a8c7310d5e254436650b58ace16141d34f9385123e4a73fc2f300fe15fc11e484b85e615f47d3430fa16a038400580511b02119441d884b1001027e91b91010142027c187881f01220a0c17d8e7ea4fb11ec0514e7f84e639fa710c5671c4149a62118421154548b6148828b138d39be73486111cdd41860e682ac832715ec1b1819287830f042d14ee78ae24182388c0d3088e1c424e4cee7243926b64d689c8826b24442548906800704d40015225a34e3b4c50d5217800e49c2908c6ab14610cde1c283369bd3015c02e8de8a3ff2464254890ea3fb046490141878b0e061a8f9c05b00ae01746fc43759d96114219bc33706e93a1e22c84571d0d0dd6027840106e947be61e80a923793926724800ca3c300f40e34efd812e3bf27aecd8d0b3e373a6b2c16f1ac93d3604980a7086913de27081b909ed3b4e2548a1087830f041da855c9cd739ac2fd4ecd9d9a3b4c7ae4c859e9a321471151bd817a10d28aad19708d62d426fbc05b00ae37da5e6cbcd03d144e68cb8b3f08ea2e4a88bc74d06661132207c171081e3d5401483b0a18b17242e9853ca05b40b44da856d177d42f60d686cea16f45042a2505fa1721abc36a902f84e6302276cc3d90ba230623bcc5db0ef11d162ed874485d31b0c38982e90b7e3b627d7c17f01ce3f24338c6711f5311d408a4f938bca26da7a1c8ed092e2d02012c013004906be17c81ae8ebb02cc5fe431989be1d72185c629080e0c2a0d7c319035e323a7a0c567001d3cde01080ec9e47161c2b390209def159c79c46e38ade1b8a08dc1b922b102b6056811a963b039c58e4e299d1e39fc2cf8e929bc70a2c667c1b9142d2c760be8cce815f02bc08d491f830a05f446844cd899a2c740be891e811706b40454ddb826649b26dcc5c90b9e17546ed4daf81b20412230c43b095211826d5c2fd1f8932d617e8f40995b108c20f8b6698fb15cc8e345218bce1482520c5e9222d28d62b391f2946315b4944413d892a04f2039c2f100e5000e0b180028df302f48b940378df200da516c05f205d28a602b8de28a83170c2e581610a82105478e8faf00191e9e05d87a694430bbc9514a178ad24312505c56923f927f62ee8c7c93db17cc61949dd8c4a49f24e5c56d23dd24fe2b991d283eb01340fa477b82121dea472c499195922de14991388fcf0d046dc47e3966a129c5a047679e3a0dec1f4472d8bb21774511471180823d0a0e4c041005a07241b08f3c8e1b00fc1a183db06d50c960b78f92863f0c7c192862c8daf1b5c5208389070e36ba36bcef71b560e2c6dd45ef88f618ec26a45ed8b8a174c2e590bc8b5303ac074827e84c7098c0ee44cd82fe0614472443d883216aa212c42d196904be25392ae801f27f40078a290846277409789ed030a288426691e10e5909861399154825f003c5148a1708d604bc2128a34825f285c510843b025e0b5c13089ca825f285c510800f145204bc83589fd0a8e108c516887d0bb61d9a097ca17001e28a4253812f146205849614261942e03e40078a29094e38a41304425942e178c0078a2908d228842498425141617ec13b876308321c4c76383931e4e1c42212c00f145228842498421001e28a450b846904ee28821dec5892041097e2f783bc83a303e407b418b8c62085a097c00f095d03de17e8291108903ce2b8905e81cb074c0d5400f93fa097c45b812f146a46f425085a9139624fc4f6827302fa0c6c36b86d30d2e3b440f481ad001e159443e8fe32449003e2d489cb127e27b412f8273116e05f418d86d70d2e07a40f3818b0db219443868673237a12843f187e7207e169420d842504a2285c2378113022a03dc07980e518a6003c7d4843d0bda074249fc12f146a1f5e23d8f448b5316a450b4711945a21f495645a98e2204bc51a80f908f63cda12fc12f146a18ec8de84a10b5228c42f98f230832102426886130a8e) (ReplayFast.packedGroup 6 0x11c457344bf897e23245298a430c021db436e902e9193232425f85e50bf61d8435c87630d5e003c17d9098919317942fd87630d5e12fc464897722ae003a464c4bf0bca17ec3b486ef0ec61abc464800f208a422c07081ad257206441aa8aff268e2bc2464c5e50bf61d8c3578b1f001e1fbe0dc908a897f12fc46487ef137a25140d98601146f1da445dc699240d12fe3f784be8fe315fc93f44bf897e23244de88bb01ce415c51b44bf897e1fbe1399110897f232425f8a4f0c021d8476887690ca21d8c35785670fe21fbc4de8c2b0b0e44448c1824502d6168c13a83f50cd60cac18186cf035a4d2225fc9bd09c615a40dc84be9af306b4070819091933b34464493f884624fa464d3450bca17ec3b586530ec21ae43b186af0bf20b74464933301f204440898d0b0266213469448c991520a2446d80f90cea342c42693371a5235e417288c8a133179484c908a92db09bc4b653459d9a4d149a58c2b05fa273a9a5c5e50bf61d843b186af0ed2159c35c86510512455c822908b01c206b40c8934912d225b44b580f9083e0ab40f085aaa69317e416e82f30afa4444134925504ba08d29a3c41f0721131626290c8a68b17e416e85511b394d0e08090b2a68303ac0748ca8a67f064460c80eb01d22174654467da1b233a433e533d8936468a99dc1b9036a24c299cc423131d38863ef83b71c414cde0808fa3004e02941004563835a0d542b1533182fa4cc2999c9e5208e236a092c101024a3e8a47cc56b112d17262e488f8a11b4ccc0be908d16310d2e1a5844aa57f177467f520d8bba4afa230c5e908c1347e2f38d1e84ef11a413b42e18ace0b82420cd13108137a631f84dc80a713bc0294d1389d2344a6d7c0591bd10b0e1618dae985b10fc9064c1782b230b40ad8f71182d4cd63128623248f08f433b823a9f9717747e54e258c76491a6bdc5671af51c5e2f28e2482bb02cc0ae424b892a1c5a061c575018506561258194a0df15bc8374a8b8ade159c54545638bfe158c959533391c2061448d5331830a22ca997c49714054cb62e38ef6a27b006403e8043232144b689e912ca6434c84480532b881610c2994c4470bad4c9e42d91a2a64b0bf48fd432d8b0e1d443c2832d0b494c8e9908917092a2402990c497093a2db298fc09501260c4408f530fa52a034482e530d85fa275288dd2490f41431617e87a09d9b161c76650758c4e18a411a428584520a12747c101102a1104226453f887612a429f4e8da61e127498648358af620d22e4c49311f500262ea85c900124312700d075223500167478e8d1d22392c0028e00a35b09440c7855917f93d1e2e891ad195133267a384a519914c762298fe102a94c6698c849b093a29aa98dc47115814c6645f849911894c5e16d8be492ff25ec24a897ea62b27c424a89f4a627120426d50fd817643f2988c49d092e29a2987c913092a23f2986c49716d14c2e08b930980ce41728e4c5670ae6261a281c5032391344e1af8d12a60f00f40208154a123139c848834122c938b607480eb1c594bfe1b093068b8b18fc77640df8b8a174c2e585d101be033c07f80a502e64bfa624c09518d90c8e12b8c48863b0c74191530789ce0da497a530586c610b28b9cc5f22e54c0e24b849d16d500de01b800ca603276417c89e8a5ff13ac0ec8678a5fb05f447151c98886175a3bbc16f0eed20d61b1883507b139f6300876d0dba1d8c36182f9239239f460450738ad60e6483952fb802a021288dd11b17414be6895808520b944fe89f8b4e806f03f401b52f7847e00b297ac81f1b454bce01d823ca5df17442d4844ca5d708d48f08238847f08fc22652e3880e45027a4c4a91e9147f624b91fc911f1b3c4478c08a5c315c4954528f83a64a3a42bc57110ad495e24d89f6a4a3495c92888ea811b09a404652dd84d24b1a96dcb31093a23ca96ccb4f09322cc296ac58701e523be82388eea58f0bdc95542e985fa327c252811905d21e123f1c7e3094a12a459b52c385e64abe03f8150908b03e4422509b894a426a956c0e71d7146d65548499154542668da81e10c9d22364469098a55718fc08f52a382723ae2944c56f116949fe2c385a0a4fb35545238d5505fa2a420ffc1a703fd402e2ed900aa4f7126c617410f82fe11ac08751f58e5e1ce48fa526f892623aa92cc17d04c1495e24b849d1651494624a88e6a48b22f424d8a5ca437232c24d8aa8a42322f424b8a5aa41f232c24b8aa691db23b424e849b16554556572842115d523b6476849911cd315e04a8c56a27315bc2b38b52a19b15c42b78b2ca19706cc0da89f8a177317419750b78516272a84fc59f1b3d42662268453087e0dac01f8154a12b3d5482e5089965e12545a2508589262ca27afc471164d388e0f885851c463d7c63e50499cde39c213bc49304ed0a3e14789809f8327dc24c89f09937451464d800e8bff0bcc2ff4f3d9ee2053a691cd2322813bde2e885d5216d3b2e19e814e9d8f05bc0a7471185123bda043c0b9010d13de82484f68017002c388437580160dd22d4c00b0b510c9600583248393002c0e44e2d8016421213fc00b04fd368e00592569953002c6544d3d80163cf269cc00b255533a6005927a9967002c9374bc9801649424dbc00b241d21560059258908f002c8444841801632ca151c00b054520ee0058bc88157))) (q (q (ReplayFast.packedGroup 6 0x19861e8871716ea159c9b643d18c021d8c37980870afa12fc17787170d7e4c643308571236618043b486510ec61bcc2fc841d258a0f42330c5f914ba107c33046bf8ae2062c38b86bf113b23b487546bf8bf2021c2be8fdd0c021da43778355268d062e25f808705de1c5c890818b1382271c4df8ecf08e610743b186f30afa17e4330c5710cc2131a0c5c717234a062a330c26907a1062e2f285fd0ed21bbc38b80870afa17e47ee8355031622ac330839083171c5c0c585e50bfa1dac3949121235e05fc267408d811a0f4611e823500ce09741e891d70749062e2f285fd0e2e448404384bf05de28143b186f30afa17e4475933d098e09a411e823500ce09741e883a506aa30ea04fc18b0d65021e38b86bf13fa09a42ec808708e623b404f8a571f3648d204fc47311da392c81c40878e2e10b435f89fd010e09a404f889d129e29ac4628a5d0366107c0348df2913b17942fe87630d5e455c8dd889c813f4d8c47589c7267a027a35fc7170d7e25249b850538bca414c8ab49fd8e2e452c95b894913fa227644e847311da40e44a3489d913a253c4c7849d207127f62fc826f03660b6c73449498c021d8c357894926ea27f48d15375913a253c4c7849d21d54ade2ec9121256e4d8c99e8ee504de24cc239893aa67b107c8d789f693fb4c642f2933c929306cc8ab931913f91afe38b91bb0c3a15c42b98949131625ec2f286bea56f442489091a2a3a7107c8e948eb8ae2281238bc5f905b612fc31f871705de2f9482647178e2e452c47592b68e2f12fc38b82ef0afa420493c85cb001a385c7b58c6d17da1a3411e47178e2e18043b193710d5e468c44d9373a4c2473a9b8c71720ae468a9b7c5670ae22cc42398b74a56f23dc81c92b708da295a95bd03914cd23ae2ec92b711d640e437f878526de296c9148a58a6df107c9b748eb893a1254475536f8bb2161c81052b7a56e40e4531846d26dd4ade24e92b6a6df40e453c536d96ce29ac24f9038a6c7281423989f091ef23dc236925091d723ac2368904a64312f42d15303a6c61bfa028c49d00a24b6c889ce2111e10146028841f0b0e0e3449383711219225e2fd87651ff2494444b93212606444c47b48978bb212749708051122a161448b47178ae215cc49a88970e2e2522725c5710ae6392c4bd536b947649f41b881fa854f094415351b391da468a7b0c4191ec131265108c49040145b657b916d15e946662a78510a2ff159c8bf4f4f88d63d3a87dc5730ae2256a870c90f15920ba453d40c7829e055401e80c6835706ac2eb4d2f80c6017c047809b1a5d06ae0d5881ea1b743ec8cc4d6da1b635b24bcc27312f1084610890e12365083e870820ea3eb47d487853698b22047a142c03d050925e61378978a6a74d4c48c849512054d4e24e849716dd4c6e23b931a900303841ba47df8fbe20048f5533da67a3fe424c8896a1f711dc87d4f8184e63e026bec1551afa053a445c567111543de7f78780a1bf4a443c0830c8cc3108c20f88fa86a343dc26e4081a32200ec6ef808107ca025c1a846478da21dca036c06d0c8e1982867c5b521bd31be20c8c6ea127168c36fc4190dbd35f601f80c6949b35f45264e4b88e6263a6a0cb5916660e645a44d0d9a82042c68641df8152077a524d09319f50c2e185838082cf433c1f540c794920552002c1671c6a392c0638004949302140498f549477292417e8a3b15293b0e7619352a6cf15c42b78b7aa6cb18ec30b5363892e4d8624d8b66a1bf176c86f535f934626c44aa85f1025d391e07c8e46a6bb15445fc535b832e46f27cdcf9b14ad4d665ed935725562f8c2558c50a6af05640ad8bd91ee22f5a974d2e909b9499620484309b9301a49324dbb890a372222dc45b1ba50ffe1ff83f51b754d566e98db50716373a06fc4e701bd4d4e599842116a1424e8498d1a9f37108452e40559f3601529a8c44b10ba207a7cdd1971f3535ae6b683871ad54d3e59d84a916894d363728f830661431e6b890c71ac13da609b934d0d1d3c3e0fc84b71e9a3da421a434d869a3c3c8a0534d8a620d324e4c9c921e14d2e20484d898b302f462c4f5d9eba37629a4cbef17d20e145f54d578b0e355a7cdc47508de2e4a74ec45d1d3912de0548f9a862305dc25b80a906214d160e98686989f12bc64a4883866a0cbc4418259189d35be6a78d6f1a953d1e42e83631e8d23de5ad849711ed0dd61ba8190a6074c0c47f532f8932125424e891086eb21741b1857b250e464401e837519ba020404b80bb07623c9a88ec4e50b16447422a851ea0af415c24e932e91374d1424e849511354d1644b84971319473e8e7849d092a233a8e7cab3092e2332794cab7093a234a36fc7311eee41dc8e7921c893f125c24a88fa873f127c36f839e84ff3ca413f8da2a50715c45364ddba506376c7e45311a62222fc24a88c2a66f020421584dca667231424b8a7ca36f1b3c51e5193a36e4ae28add19322b54ade24a8916a00b018c02f9004a4af06441b18cdd236f06fc1ba456389c63f1c2b190f0a2e3126461750ed8c564ada84cc5f90a9d22262b58888a0af22b424a88b0a05f153c9454ecda4ae22aa529c5871dcd293e8b885c09487159c37f49bd8af643b411048c985fa30aa25fc4bf08f211c44648b3c92ef15a445a48c9897e2324238847914b123268db84bf08f2) (ReplayFast.packedGroup 6 0x15f403981c5230644442c38269046a07ac642934f1dce45b42bc8b60838b17f43b087090ed219443b285d9063a15c40e28c2e84f3014403984bb0262452c2ef85fd0ed21d8439f86511da209e42ef8c2f0bfa1d8438487690ca21cfc3b18f770eca17640e28c750b0e168c1fa839f0572294c9a7439f9c42139428c851f06760b3623f839e838b2d1c1668ee725c20712236c0730bbe17f43b4873f0ca21d84768846d04f3177c23c922f04f210bc63e446d8bf201cc23646f3918a003a35fd34b09b909e613c8ae715e24474577446d8a9e0b7c751405180a21afc2ef846d11ee30ba236c5df0bfa1da432887631eee17642368cff185e294c889446d916a4b6c24e846d12191afe2b8856716c611b459840518bbe225c02880730c021db436e87630d861abc7a0856715fe24046ed83a680a3177c30087631eee1da432886ef0ae2468c24e8051077e47042d18587124d19b67f4913e8af32ae47a48b6a863b2cc4166cb7d16da494c5b1427988da09e215cc9931572282473e8afc84f32c2457a8ca70ae22bd20fec0a91e75066e765845080f317449a0845080e701e42328073232e37a497390f881cb159c8e8407380f203940cd91970afa0bc411a80631c9601cc4c7419b80f2021c2fc919703fa0ae2072c0870bf203942be82ef046a08f447d90ef09ce226c61d4183932a112a072c079245e1bcc2bc866d113901e60c182f100f2021c2fc831d131a15f47ee836906c2066c02f821b01ca009c35f40e5944200b42a680e50a9d066e2be827904760b342a7819a931b17e40c1831d00f20bc47fe898d01723f840428017186526368078ffd20ba3d54013801500521afe23e8bc88a034bec18f431d80f20c742be908124f200341908be4863b0c7403c427b85e24be20c1c079010e060c27386bf04f6385c63682cd8afa0bbc11d806309ce385c2fb8bf106c22154095927901fa0b3218ec63f032e316426d83a3201a12e20c1c0790bf21afc2be82ef04f609e47ee854f18da4a2c100823a80f3021c28084e7131a0bc40c1857d046a08f470b8ff700f20d8409588550bee308434385f7063a4ca437d8f711fe9263e84092ab193e49d422492731fe9060e4c682f10bf2060c4c78fdd0c4e0cd24c7c0870a0226340fe89fd1329060e4c680870a0207f42fc89fd132a3f7431186270306263a619c47d263a03ac69e498f85e217dc2738331055e0c1c15a898e93fb452c993499589ce453494092ff030603920fec2f10bee139c00d903325560abc18382b5039607f4311898f83563c7c19e912a931b021c28084e70d7e15f41778235047a385c44dcc6d06c204ac2fb809718be30ca1d1c63f262507fe315833483fb18fc31692792501039614980e4830717dc0c181fd074607fc0548ef68a0317e444d82f10a0215f411a823d00f2018c72583610afa0bc42a7928b0a1e2f2431f847c8a03226c2fc8087057210b48a585d90c02153c3b186ff10b626342a7816106c211f41bf8ec1070610ba15cc2f10c7e006c81992ab055e0ae415a81cb0a9e143c280898da332174471684508a03188c1b485010355226e2fc889b11f715f417788fb0469226e8a585df112d1afe2ef85fb0ec61abc8a5898d0d7d143e28785cb0c591afe44d8c2f22121afc95390fa931b177c617937320ad253e93c800c91f7153c7ee928b18910c7e9879094859b0c7c19482cc91f306cc91f489d88f211c447446f388f23d7a330c63f05e2220a043c4bf113a17e404388c90cc21bca464c57d262e420244ec0870cc223ec379d15b1d8a468a276c4991dc911de24c88b4874f159c4a7418b931e1264249898c811b42fc00740878bca021c47c84bf05e232a40c583a70afa17f43b186f326de11dc2348473011a2c9a23bc5e50bfa1d847688477156a43145ba44778bfa1da432887650bb230bc97084ed14a62d021d3d14b0bca17642fe87630eca1abc8ab8477131d062e6548087097e0bc447c85e50bf61d8c3b487610de619447688df30afa062c04683a713fa30bc46484ec874f179430e8567132a22745b6418b810e23e46548df30bca0e9c2be84bf05e217e411a812b0315392e70b9341257137ce2f285fb0eca414c2ec914b131e45c44c68493185d02362b88421093202321d3c269074e2ad44648b74874f15c426383a7083e161c5a74ca9810e12fc17885f90c7e0b6c197801b05ee2f9491b8c592456136a4c7c9a52552263a64fd0f924ca37a2510c57d09d632a403c8a2093fb2aec55a85871ace2a8a4cacc2f17a2253e2b88aba9293265497089a891f3179404384bf001e159c47c85fd0ed219444a48a050b0e359c4f849498bca021c25f88f9001e17f43b486510ace4cf43c748fb810e12fc2fc82db1e16006c17b8c5924564ac247cc00f11d7159c178863f217d1a4617b86910ec123166928934913b0bf464f471794ae15ac53146bf91f22282330c56725050f462b385711201062e16d9254810f1c5c0438ec5010e1c5c2ec85e50bfa1d8c0c5936f07a211cc47686fe87a317942fe87630bb24c0c47d418b8e2e15c49979038811b17e40464087810e15f42fc8fdd06aa1c5c30087690dde0f440c58a6b0d7e295a0c5c3d10c021da437780870afa17e47ee83550e2e062c33088c50d7e2272462c8c50ace2cc2462c6010ed21bbc2fc857d1fba0d5435fc4230721)) (q (ReplayFast.packedGroup 6 0x5f448345bb8b762f7247bc63b20c5234e0dc81b5126523361828f72918f35cc7018d7a918b06e48f248ad895e2fd244ec1b9001d226e0dc81b512710b3e6268f631fb20b3c05280fe82cf059c21648979f0a1f9a446c7571e7921f607388a28fe31acc35686311f3a085c98592c88fa7046451147b39f0a30b21a7c34f075d07fe31381fe8f5f0bc4183832e8f472b9c8c28af08f0317442ea86868ecf488c5e4836501d6114a3aecf8f0f411bce20c910c807b00f46ef45199e3a1d9c1f5449fa65e146424f93608ddf161c00746e18e523d3a36fc1d318991a4604e8f128cdb15bc2c390928cc31e1435786c30a0101ee03d8c288c9f161c3d08d570dbe1e12326c6e12439092e7bd832e8337040c2fc84f10496066c2bf86410496040c0cd8c8f0ec61cc485080e10c9a0d5483b800f0372150a326c1030496066c2fc90d921424acc86b8445234119069ae85c48b933c4c34784132561066e2fc819b02060b6c33045bb8c9a2f8a0cdc64f02060bc42fc8c8f0ec61d843988ed10b76172483b835503360b6c80781f88b93003c8f689af12ca26846d589528b77323c3b1864f0bbe038432085c909e2451c081824b05e2161c2dd464f8bf2040c178864f029e3b1c19e92ca8c9f177c32085fb0ec6038434885c88c8317e498d866d21b642dc8d245c9801e47b419f89648b771d8c398907706aa1da43288f77243a168c2d28393083209a42dd83e48af3170c316424b811a06b43fe808d035a15bc2ef824a8aab00ac65845019f92155496440d79fd6035c0a7427b82e21e020e2c27b0a023d520c5d08b001d040e25f8c8f0206071417787690fe2062a081cc8f0ec61abc278800f0af2040c3f78a87151604e624d88b48207003c2bc81c505de062c64787630d5e18fc2b788b5092e2a0c822813902063b6a2bcc8c7001e323c3b184c38d5e1fba0e2c4c309e2451c64787611da21d8c2ef88b5092e07144d484e31f8e0d542bc90c51f9624b22bccc8f0ec61cc4693892e8987323c3b1873109e205a4878800f229e2282256c0b71e0109e6999849b0926230a127c4a71209062e0c5815f035a1ff20c5c56f031627042f2815f035a092e77184e3001d062e2ba815f035a062c24e815f035a15d464787630e6213ec1ac91451155057e0af8005049e09e40468afb140e23f4647824b1e5109e60028278849f057c00284ad1d5612741278c8e895b0234002815f20aa2382127c7611da224244698f491225092e3b1876d0d5e1b0c36e8dda835f12a4125415f82be023400284c3030722d4647876d0dba1d8c36186af0ec2177c0c18497049e06bc6ed8ab28307240445681831199093e4f192ad152506be4e9817d035d057e37785750af217248a79145093a06c48e78641049e1e8c2ef8eff05f206bc48690150966193c0af84ad049a1d72377c57520ae22d2320c35924a117262ba88b48af302342ba86691152127461785e313c9147e226823f25e2112a28cd32f0b9113961b19350893f124c24f44778ae2462a236c567217d0f06179888c873f0c4c97e411b8ade046a097c5e9025d0c76778822d02a23dd40aa418389c6060c7e3424b8876092a0c1c3551f9502360468005191e1d8c398818309860c741e08477073d0f0664787630e621bc46938ad6863b130c64787611da21da432885df063a11dc5bc858723064c84617431d991e1da43288b711766294c5a54183863a323c3b186c30d5e1cc4046818305de00142fc863f098611b41e081b9073e1cc487884fb06b22aba236c63f05de3f240709295029e045c96482f7255608b49ae8ef0878342fc56d431d811a0014261866906390e7e37881b921e22aea18ece8d116909e62ef84c3185d08de63982fe83ab025411b8330811b07540028c8f0ec61da43988f770ca20234007887d20ee43c401c8279140a482c2c384a51ace1f4c90e4279991e1d8c39890771eee138c3b48651040d02360c181d50c7e0bbc2b7808c840f161c1e041d58306001464787690ca2281c0ea8a2525aa003a0eac005140e0bbc31f800f0ad642fa0c5d0cf185d060e0c180050316453c88281d50de2256a0ead14f191e1d8c39886f1037213ec1ac89588317060c0c581c5991e1da434c81b5240d062e49a8c8f0ed21bbc499847906b24d1a0c1c0050316071400285f90aa2060a0e2c18b220a281c4fc847923a5062e4c18991191e1da43288a531365060e0d98d6281371624773408784de085a002c5f9010e01cc028800509ce385c6978bf106c221542fb84e705be2f949a292fe800b0144039827d09ce021c2fc82df000a119494b9197030626542e685d50a26189c04d400580a2021c039914b09ce18043b187650d5e468c0c580050a26188c31381c51a4a176400782791cfa2aec24a8ace838b1d8c35787650bf20b7c2ec894901361754143845101c20a6c0e286f2813717dc2738f1f0d0e11040ea90df1e4243dc07f400580a2021c2fc807305be452c8d1827d132a4534030805f011e026404d809d209e10c4603830d0972001410387af05f21eca0e2c7690ca2294c499418b8bb2468c942913124c2062a028c1c500a201cc2fc8641063a07142fc847d08d90c762be82f30573153c287427995fe4aa458a41c584f201cc2fc80511a5e392c1b48361038a11948178bc8838b177c2fe87611da21da4328805105e6) (q (ReplayFast.packedGroup 6 0xdbc2a88203209a2f6c006840326ae19dc1ce91d507aa30041d98be9179e00cc05645419d4a3a7471e44cfa5d2075421843958a26188c2eb42c78ace15c459842659852369a12dc77b218d07d62538886831f129c8558a4082c70a8407c81630c2236f41bf80290202345a0b1cdc106fe00a40808d1a820b05fc24d84ce8183005c6114019803203040dc8940803303044da400397ca041400c80290056058c0c781610a8212ac0f78fad18be14b45f3800d17c23d5480b8ce917b2096c9a48be318022f3c0018bda831f058c08280190b96170c014802b031e03f434681f4831f058c5ef8bfb04a20134082802b17c609940068bed24ea0ff45f0839517b63e640c785591eb24d5c1018bfc84cb172c2e18019005200ac1c981f59e3a33a47d0854517d20e1c5fc82d317e5058e0828019005200ac09586e51f06075c5f08be318fe2f9c00680a50152099416383931e3a33a47aa83ad17f63e849a48be917b20ecc02784011802058c32f8bce820b1894310802b020a3e0c5f3934d24f904163128621020a12ac7d68c5f17ce003480b927d04b60cc2082cbdf0b96170c014802b17f610bc2a2836d06923e8400680fd24ea3de40828be317c23e540fa483f8bb220fa4bec5f3230123a62b991d8907f187c88c8c2e907b30640d6923e907312a403944f981f24a4c799429d89c606ec2ed829d09f2293c3564813a5d24aaa3cdc5f313811b9e27385470be645943cf80a904ca3c4c680468b885e37621bbd2cf231901ce03989f2860306b4046427584de073c345915684bf0bf412f420585fa157a039c07312fa204c59e407386ee0c040398b3b0b1209d459c820510960f160b08bfa840b0814573837706022cd40398b3b0b122cdc3f184af078a2c9c8c48b3c878b18f4668816119810dde039837716750c064748073167616242ee830112fa252424b8b34860301cc59d820515ce0c0431e8377967e0b8459e430191d201cc59d8589166a0c043e28aa502c23b52180c275167215f41028f1715cd081655280730f3609d459c828b05f236946f88637035a1e143c686c30dba36549268c0911d207ac134820512fa15f4880427584ea2a92039caa513e601cc59c827583720a2c50b8b3c84d715dc8ec4091a3da0242039c0730ace2cf2039c3c50a8e2cfc87f80730b060c041e28547167e27cc75b8c730a5e17dc15084e70a2e20f441c85a50b4609a4139826b04ea3b5c5ea816b07ea19ac629832b0dce0c0c1bb8d6d0d9d204e55285a784de19921e2c4e7078a25f42be928b0a1a0c0441f8bf925fd0f1618089f300e6160c13781b3256a2cfc8928ae7111e2a92180c0730b0620f441c8a59102625f42b9826f13e617740d991570d661ab435b86310ca23b4410b85eb0c6e18d430f85a7060205ac1fa83c5097a02c4780481394b2204c2a38b3f22ba1d8c3578a31035a422c4f94a319026151c6248b3e902715f452c84e700e61534286928b035a27cc32a8b3f0be646fc84842a984e6204a039ca3115ce2cf44f982a904de25f46ed8a5900e633e459c407394b2343459f89f31f2e4a640394d0d8afa139c2f98d010a8e343460e853d0f3e02a43c14ddb95ce159c4f985dd0b0e376c59c91250afa2cfc6478bd50ec61da432885a30dfe2fec25e9081166d376e0dc8d270e6e1adc3678aa4855328c45738b3d0ace27cc154858701ca169459f8751224a1cc46938b3885532cf42b389f30552161c07285a5167e1d442f987311a4e2ce42738fe4855329644f981cd05122cf415482fd15490aa62f5911b055128c659e858704e6159c2d287590dba30245524665836628c433292609b570bec8fc91ca9b4b161c59e497384e625ca6d0c5db0bba27e24b9c26f12e514ae21f85c70ba2151c8b284410baa173430984530c4e14ac7f140cd819a3be426a4d958dba1adc3658dda9afb4a6c4f041bf837e06f40164d2f85b217d416f4d29894e42924aad1f112a9348e17e812e963726b40c288e3a67627ac0d98972823f18f408f439f91c60e7c0bf8b1a9a1b151c2a64d09889a114c2208d7c99ff16a42284ce1a3ce40f21f4c05f00ca0fa2242cd951b3612146944cb18216353a61fd355187e116a234c46921a932a6139888e994f16142d04c9f892a41ca27bc4f7217132166918f12898317742604c7d82ea0042639c52d06e531be0d68c5998320012624d29900092d1e7458e871c661154718477b968e1dec0f08d6d08b234123bdcd5d08b2340a024d27718761dec0244c3b9c3e33825a3cb4708b23422619cd0d1b4d03ee07d90c69343450497189a0869b11041a64c2da3be1132614cda1071236924b6c27312d908461368210984302a480e4c07861200341c98be726d63e8226bcbc7026e135a5b8c25d0b2208ca5a3cd6d1cd92bf62fa93649573225c1bf4a878f063a5a510c41f267101460288a0986c608824fec19100a11e062e387808493013412449d38a922fe24e0c5470c29268620984da8493063c1248bfc849f12941274841a51600b40df8840932b15f40df83691fb913ae2be84eb037a144a4c9c5d117e2207a443c88722c211a42cd843693230d8c725498f88d63e42206c40d026e3d6c1f248f78bea23da4c6c5731281256e1b189bc926b15cc2c4893492a70d5463749498ae624d67fd91d89023129c26488111a8d243627e807891f7) (ReplayFast.packedGroup 6 0xc1e1b88162842320e45a441f183e20842173d0f51df20b96274851285c7488c97b40fd8b0e15fc07e42a7902a477c2284125902a049213bc46b094e1c8a133c65706c6217403c40af83e202bc7ef415d82a244ac05d815c8493178c13b846908320e4c79342478ace161c3dd406385e601fc03185fe84474af46cf421f835a3f8a0cfc5dd033d086e17c85870bd245da06dc75701fe036c227421984fa070c10f821b04de086210dc21b044615bc10f81c304fa0b7c7348273228a24c210fc8e304e6087a121c1b5126d088e4b9821f84fa0b7c2a88e82843709f40e189790032086616f8e68840b159c2b989ae83df1d4447441eb8ada07c4148820482cb18ac31390bb03fd05761f08e5f1c25035607680d50895055e1e1835a82a70f0c360885081fb138c03f8ce70832231a057c5870c3a0b9c2af86cb0b6a02ba05ec26f036a0c9a057c78d0f4102ae30e85872642460a03bc1611d4d018e0a981eb1911013e0d9826d0ea61a5c0f440338be6184a018ced10645001e5fc80ad0766080c003812b006206f410c8509043e49d40f78c63200e0e4c78e8fa1184e2fa49768be3179e2fec2008033207602ba018c007025602b43e283cd0c4a173c2e585c30b9a0ecc2be8203072a0d7c9768bdd17be0134027823d179e03f401883d320223c245f78bfb02ca0a9a027c12b17be013403183b3077201dc1ef821b001a2fb45f78be307e202dc121859f17f6088c41d8beb17ea0cec1fd8165206d001e2e58bf70c4a02b42be800704763c642cc83b901f9001e31285cb0b8602b42be85092336013c003823918c60fb46058f1d080a02f45fd8beb015600749768be104b22f7c2a28be70a360b9462d400782f202b41cb857d009e01dc1018157000e14241f28f1d072605741238c2717c64bb45f08be717de30e47d08bdf05ca0fcc3514247a0562fea0aec39705c5001e28483e51e3a0e5c3e283cd02ba2fec00382470492320c6438c43182e3204630851b016a0cda124cc9117f505e69ab8bda82bb099c80b4157872e300400692ed17c22f8c5ed8bed1f7205640598bfb000e15641fe824917bd013e2be8509233602b43e283cd0766029404980a702ae013c014919124e20ec41cb817718620f947dc8be917c22f8c5ed8bd717ea2fb45fd9217048e0e84059804b080640da027c57d0a12466c0de80ad0c4a080c0df804f072e05e40ae8331060e000a0bcc157014e024c05285cb0b9a30041a9800d17da2f845f18bdb1b8e05dc6188fb9090e02cc5fd84b5235a2f7a0aec509072e029c04980a523361f141e683e507260d240ae84af02f230c49768be117c62f9c5fa8bef17b60c5480441798f8a0e5c257815702f20c2415087c5079a3e849768be117c62fd45eb83ff18720904634415d814a0ecc25d84db02ea4a447d08be317ce0dbc9a48bef17b630e41f9815d0ee9093632e8774809f142431280ad076615f411c8c6307da302c1c98bfb179e3e845f492ed17c2013c2008033049a43a45ed40ad85e64abc85080d10dca39fc056865e8dcb1b9485082f3255e034403081bf06be1a3495946e5a1420bcc95780d1015a41c432fcf651ea9122e2119186815b197c245850921b24acc20281bd206601fc179857d21424abc06881bf06923d547b88f79014a024c0b88fb702ce14e48518f0b0b9e000c5fa80ad05a91a367178f548cbf40cc4c8448ba066344c179884121420344957409f813e2b821eac399030d0bb685080e11f921ab43578f9d0daa1d0c56f420b9f9235e4367409f9466027c591820b04d20bb43678f351e6207ac2458b7f07aa41c432f42ed8416027c59183d505da197e13889b885db082c0d682691cfe0bb2105c09f16460be418b86dd04150bb604f8b2305f20f54179865f05da19de365850085db027c59182f90f1a3864176420b8bba027c59182f9062e223c36a81ad0d5e1b0c7e48adf01c207ac33b861f041626e43468b7f0ad62f02346c5ff07a919de0f581ad07aa19dc2ff921f03222ef233bcb7f092a2eba32fcb7f1e62122e51985dd0ae24aa45d743d5813e2c8c17c8a330f8224a2045c2f900fe022c36a86af0d863f247a592c88117302413492af1cfe045c04542eda44218da169c5eb05fa426a043c57322ae06cc3598631010d0ae6668842c813f027c5dc82d305722b84519828b1e72124c5d7409f94660ae404f8bbd17820696271925e813f0bb45198bc1013e26e42be83d4813f0bb45708fc9034a027a1eac5c502c238645fd42d38ace2f0215cc2ed05e2038451985dd05722ee45d78b9d08d6128c1ea82d3233d0f56249875b0e324822169c47716fe0d8c2b78bbc857303841698baf05da0bc40a78117173a4a5421d84a9091612545bf807f057226e2169c0e105da0bc40a78f71252a18fc5708a3305161c5438d8f310d960a6428081ad05ee0cbc198804922ea06e44dc8bbd045a0b4c28742ed925228cc570828b1782159c17680e71e710bb624b8bae84230be410842b994662f04570828b013e1b147989174813f0a2c0f882ed05ce045c17b92ab05e2053c07081510172019c89582690c7e0ae44dc80850ae60f545de81bb013e0a7a1eac66f15c22f647f382e517c10ae695582f102a218fc114822d0572274c2e2439d8bba1bfa191c5e90b0e457a056c4a1056a0aec31f82f105ae4aac95880bd0646)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2861e480a10a9a295c0798a65000a323c3b186af0ab103ce2b885dd0a8e29840798a5d084212641de40f381e622f42b885dd098e18ec2a38a610bce16241de8949205210644a384a1246e4ac460340f38ae2177424e88b50dfe29943a887850a8e29842c483bd1a8e03cc20c84a10bde29722a6c3c90b3215342a38a610b1216d44a3855f148e355472b45b58bba48444a4455f8c7a156c1e4454d8b3229942a78c8f09ce1d8c3b286af18de1fd42ee829f01c2495c4a39211243102860508a650bbe17f43b186af0a9a00142acc1ad0d9e28e22a6c267117a039c14f81ad0cb60142050c0a10a9a15642af8599117a039c2ad85b5128d156e003855a8b6b177490c81b319dd166605689470b3228e22afca390abe02b44a385998b4e298a2afd24508f620d22acc0a10a9a0b643cd8a610b1201da2a6c5dd0c7a18ec5238a5d030a432436a84e90dfe099c92244e98ace298a050c5dd14ae15c4050863d0c76291c52e818509320982050ca570ae2028445e80e7093a3ce41458a388143295c27489470366153405084c7892a296a050c4c701c202822a6c57114ba12648208a3889d32fe491b44c78bba0a7c35b87170c3d0f261e48a5f098e2bb45a184e90a9a12bc3eb8b5489d313a45aa854d8bbe17f43b08ed100e648a45a944e98792297c2638aed1b421f5c16b8f45169611942528477192a2cb434481c31306432c73b43c9879213a228dd1fb00e513a6274851b0d5a3b448e28b528a3723bc4fc44e9898e2bb44fc82f115560bf43308cb4898f2aac5a984ad80e6086e139821a880334a403943ff82d60fd412284ac879320e45a142e184c634ec6b8810d021633947f58d048187003c0f584c705de159c1708a2509c6161c06187350e8219442d090770afe081c50240c38b0e0b8451284e30792030c50243c983d60b8451285db0ace03f4897871e85c30f2426382e1224a28ac20081ea85c307ac2be83c9098e289c2c282e114560b5c0b08c9920b10f261e48a2b138e161c821809a8793131c31e81eb07fe28942be82ef07922814003862c8793286c4fb841f073213a41aa83c889d307ac1ff8a250afa271c60e87df144d0f2650d8a111da60f221ffc9c7142217c41ff856703d615fc04d82fd0c9d04f6433813c898f003c2c3856713d2131c9808fd0898f09cc4f444b5994e1c7a243c5f30a8e424428841eb896a11a4515848713d21bbc49d800f013602f45129125138e48b40f582fd0b5e02ba25ac6ef1276003c513809b203207be7bb81ee890f24ec0078487144e388c04d4487801e24ec3779215144a11a45158547062609f4137865b140a10b44fb841f1d1111a60078d251275101617e80ae88033d0464787630bb2100445986a11435100664787690ca202b4502800f14a627da170ca2705c2003a1ffca050b0e0ffa1dacd3120420ed480543ff89c6030e06189f687f717742b9875a871f292415b8da88667308460741a9979a1b3a0c4c26f03662f348ba41638ade06e40c4409b87da058c56c809b035a001423e8ed881370e3c0b18ad9066606a456a85e10bf61d8c35783fb07da02b455a816315b22aa419981a915aa17842fd87690ca2026a1fdc9d922a223421c7c16315b20ccc0d48ad512c209bc2f085fb06231da434c81e88353058c56c83330c021d8c35789d902c62b6419986010ec61a9c0b18ad907da139c62c81ad0bb2203c3b281a9053e03845658cf125c2486455a925712c106a63b2816315b20fb42738c59035a0ccc56585d925c22ad42bd8363015a258413785730de6131a0b1c1a915322aa41f68acb062227645548ac115aa058c1b882d71b262f1c2548d9a8623139c2a38657156a10b420f8dce835306a4189833307da0c441c7840107f50e3e51f831307da0c4456a81cf04e62aa455a841f0ae216ac3a9869703cd06a61398aa906660fb42fa83ff1582100455a841f0ae216ac3a986970dda079c1c781cd06da0dc40d48ad488032aa4560827307da15ec1b18c1d15aa0dc420084039b0618446c64401862647bc13e8c2121b20e0448f8d4487ff0fb419983fb07fb151c6e943fb95522b04139831315aa0dc46c48c21070236f2199c33315510fb656989d903722b2c1f6872f1da22b5c1918ac087db43c456b43d3837209cc0f489510d290cce2378ac0831b0d642ba81b921ca1fba0b1cad5147e2b040c6837108de058a188ca3f1532139c2a38ad7239636ac3c289610d5e0ccc2a6418d86220632199c1ad211627620c6cac1147e03e41e992d71c6a0fec52683fd11a2039c715832f03f20fb41778333226e06321fec3d3147e2b0407c92d71c6a293477d83fb8c7a29321e9cac1147e03e41e986290c7a2a6452686b11c6a049446843d3958228fc07c83d30c2e171c1fd881508990fee71c846f15510f4e5608a3f01f211941e988d1208e039c088c6b50ca604421e9cac1159612a47488e3b149a0bc40924311947e2b0407c877106220f4c71d43ed947e2b0407c8e1525ae38741e9c4a915950f0e2c4916a87732cc4551897b0b4e27c21d0cac901f229121cbc587031d0e5635786d521910dbe8a48f2c86bf0bc4684435b902218748be435384e621e21a4c99307b100ce2a3803286773b9420c92d0866f010406a40238046004c7fb81c0859f171c2ea8441059d0c9e1598100862b2e6c5c3839916c1) (ReplayFast.packedGroup 6 0x11d43038a73039e3394966804880d3005c4078f4500d2270c0e782e101124c346764089901e01cc7a280171386073c1708163102a3e141bf8089126e09bc0f386930da247ac00740899f0a18f47a282ef01123e3434491270a96116a044d04d066e1532034c01702c63d1403488c1039e0a2469581ad037206cc48480cd113101a67a280690112231c4a5408982c63d1453c80d5053e1acc39a90f114ea0cdc04440d582c63d140d681b914ea033676c8089819a0822034cf45101e005c0e78289208e0b8469586b30d5a06cc34c86b903ce09a431e833105de097c4ae401780e628540b1890b1e8a133c0738017089a33dc8ef8c3a802f28540b18f4514ee2d840c68b95051218f47c28017008603b403482ef209a0c541d78bec80d32d8450a890b0112267c63881b300d2333200bc871142a03542258017132605c2267c1631e8a29dc0398a151216411c359873501ce2ae4267881301aa116c02086e49027285448580e706aa0d8c5ca873d037243cc5ee8689133d133e50a845317a60d541b18689172a425c4cf41e58b0e2e6a0b1c1e50c7a3d1403981630c2617cc50a8a77099e0a240b8c189133d058e0398f4502c605c4409857f0af6070c44b84751ac21e2c1218a128f1706e43c54897818629cc5c88cf91719204e31e82f11dde1fdc5f984af17ea0f6422592251c020d5423a856f0372456404d4171901e0bc431e8f450d7e05c47d3800326b20c8493841719bd218f435f90f905e205760ae81710971058e31e8f4502c643e46f486bf25d210c408f80951b61058e0f288130a8e10b403982f11e8a049444b80c3171a2d741ac841f1b963454084816314e5225e23a84231b95204e216807316c22e3c20f88d083cb145c03981e5099e204c2a544cf85e218f47a286130b8633441c1842d0d7e133a1c1c3831eb64d52409c1e50c7a15f44598eec83cb145c178863d1e8a204c2e385cd23be184c2a5866f03ca3e9c97488bf0a0e03ea0f2c8130b9a0bc431e85170b8e184c2a5866f00e63d1444b842d03ca266c51088d083cb06cc47181cf03ca455a471c5dd14ce29cc13784992471204e2268f45101e225c28b80e1118e252c14481cf05c234ac0dc899d07b218f440980731316107c4cd842d11a311d46e548c7836622ee14f88bb0d6522fe1319368846f08f411b823291670bc47a28bf3024a2a3a44bcf4513864c3409f48879b660e2c6e6487987ba10b22abc557265521467ab86ff20d921066b58d70907736dc1c38dc283bf0dfc1c0802b03bd067e2b9819e82c70a240b148398d1210b2407c7ef1b011fd61378dc88fdf3d1474747df912e3c4a3e0c2011eca08ca3ddcd2f1e491e2e0d9899c8b37159c45a447188f211c403944ab8cd2003a219cfc9013502063d98080884b09bc8ee43d1839e29aa174ca5d14d610b420f8a5d14e611bc6e5420b8d9e026a0c0c4a70302082c2358476841705fc25d820b03020ecc21984211895082e0c083b3084212ec253842483030ba40c081f51116082c3c29185177e0f445d842e98302126c25385e905d2159c2c3918520521e142ed85dd0e263e2c50e42e98302126c25384ab0ade2ea408c8f8b05d2480c7d9871315160be42cd8725163e341c26444ab894e003c2ee898e87a3176c29f420b83ea126c38987791f162eaa0c0c1810936129c105842308ce0e5c26487250d5e04c400788011f9109de070865e84170f4417c82fd03ea129c2f4820b0f0a18d48c28af114c62d64892842e84170604357820b093605fc13b800e87a31e2c7e24181895606041e844ab893612ac4f886e3079112ae24d84a70846119c26487250ef23ebc503449f88461d7a1e8c4ab093604c41e88ae50846119c1cb8afe87a3127c89283d0895707d424d8b8102fe09da0fac49b03e9127e24f84ab165e47343c5c6e10f1512ae24f849b08460d6c233839716f9127e47f835b11cd0f4625384bb095e127c3dd88bf05fa32d43c283d112021bfc2c38cbf0956328a3ddc7bb0976127c08c82e91f66161c53647bb894e12ec24f8a69156632d43c58729165248cc23384c886b7119c1ad479fa1e2003a3bdc587176d08be117814b22850cde1b18375066e3b623bac4e10fde06e4825477181aa114a3adc57f20b2172c5fc8bdd0a9615543a1875b001a49c478e80a908221e7c860475b895612dc7b389ec8e870b5c5f24723898e3f8a38bc5dd1dea410430f8269035a1b2c733823483e315b40f8448789ce121a38aced9000903ce2b38c8f0bbe161c07288b50ed249ec2598bd5048a127432880f30b451bce13980e48ddb0bf48dc46e78e6206e452846e59db2152a1a8c0431f0a03b489384fd01a5033623d863b0b9a112c7e180cd06a200da360c57f0cd915de2bb91e88d63151c792435b884617a4253835a8d47427436745bf8a3a2dc2193c4950b7d036606c832689df13bc947465f90ba495a0b7c16f1ed90cb62b3832c863b0bcc18e42078ace081a327c03b266d17862e6932c8b7f15ac88345b58ae632922ccc5671aad15a627591928283039c24d81408ac716fc7e9455f830a0dda2acc1251c691536001928c8a87039c7a785430e4913b62b48562898f151c3738f590afa4a72003c621000d06060c0837687ff108427643c385e21fda126cc8f0ed219442c484b31bfe0f0c8b4927b07fd03ce05b83f50499)) (q (ReplayFast.packedGroup 6 0x80c2348c8f0ec23b443b48651001e02ac770401380263cda174c62f07fd0b8621980c2852f2ac45998b4911ea2d6408c848c846f0d048934225a16235220f3c7d313bd076e7f6823c836b0a7c7a0417b9a7207fa0abd11f038d054e14c80c2823f00b481280ec8213030c998817f115104166e98cb11a3503ae44592a5015a454a058cf9f066901ae43e8940804b06648f04017837241ba001c63d021202c47a2801705e204940828003004a01ac25781ed0372079a035c4af085a030c91291a9235e3aea012c0b102120094225845301d60bc48128d3d1e8a18f445f86f70b9a3bb408f821d044a08dc19840258212055c001863d00660094977880f02a6181c0588f45002e0bc4092810500d63bb4257817a80d74b4c34182970c4607b499483c100d5055e0a981091e8a005c17881250c7a3d6c12f925d1dd901ae03589ad08d63d420a9c003020a18f430985f3027710b412d40b182120bc431e80b10276112c28585090af2184a09dc0b1021218f42e385cd0c26141c77640b18c7a070c2aa813b089617341188003075e04142168153095e055c78983ef0162221c6e841578dae02c462283f107f23aba0a9c003020a10b40848f45002e0bc409287e308de336c6e5842305d102c60848db319b2373409880b102a6055c19c8e5c82771554001804506d504260da80030212011409d8509150104ee0da81090c7a184c8bc85c3089a030439e87330a164162084c63d0cce06d40848017101e3d1430381db09fe04ec40a900102f6034a09dcf450276113a0edc1b50e7a114a0dac1b508a6042400b8f45102a076c7c281b5020a000c31e81ed0372079c1bf842d02c21b5c3f1842f1c8e02820f3c0331c020f242378dd083b7041400b8f45018648942358e4501f222940bf8e60836b3d140f38f450006203c0da83210a9a076c0828f85224e0ca4282887904b705841c1868a83b73d1431e880f000606d419085f30c263a3c2a6825a836b203c0848003002e1fbc0da817b03b6181c12dc3510091076e31e8f450c2645e42f981db018211320dac7ef01f505764d6817f02d1042625781058c7a136431e84dd0d7e000c240843081ab11bc67b40038006042406a863d1db23d1400b829d020a07b40358cdb219624ca084c017020a030c235815d02120cda0aec10501863d140ae92d70006041400b8f45036a24bc0e8892c836b000c0e18017020a3d140f6806b036a03e407b89da82bb005c08280c308d648946e84003802e041400180c308d61a2491284af1979000e2bf82ef002e18f47a28fa7053a000a082c0170c7a3d14082829d02ba1a24001c25f02f6000c5e1415d820a18f435f81050c7a1364187810505c2057406a8f450c7a005c14e831508a6030425c80a5201e075c12d4315802e3d1431e880f020a0a7412f815d01aa0f74194825b097202940eb80c100910c3e082863d09b90b86082863d09ba057408284290fbd0576082815d244617220aec63d1e8a005c082829d21f237a417886bf04be05742e2429da5ae136206ac0170c7a3d140e18c71006615ec080840d04be171406a425f97e62f5c22c8bea81ab40047a280d4848709742c8823482f72fd45f9845717ad0416082825f018205ec27280411db105ee082825f002e3d1440a873d1f1a1a240f681b300d6336c0bd41cb812a3fc209dd1df0091041631e82f1020a1134229815507c63bba082cf45002e0bc4092863d020a03840e585f1051204ec23783c901f211ac5eb8b4f0d120a740e1817a8277072c7a2863d002e0bc409281050276336c0e183c911a635820e5c63d05e2041400b8f45039604ec0e1806b1ac1072e237846b14b9058e2ee847682772fcc76d411f8396095408f410985e218f45f9866e820b19bc2e683d8811311d42118104802f04ec1708243002e18f42f986130a8e3d1404481c3037235846718c2d0212340a044c13b05c206e400b863d0be6184c2a3875b1e8a058c09d82e100e60c3c2718cf90112497a187ca79031a2d8a170c2430276005c31e85f30c26151c0b18f45121229d4073904705121acc0c48703133a18f42f986130a8e01cc5e98b970d122d7c229841f170a0d5419342438276005c31e85f30c26151c0b18f451f0a090c89382e1121229d41448189133a1a245c292ed02322b0a170cf45002e18f42f986130a8e04ec0b1873d102a0c3a121c163002e18f42f986130a8e1cf47c280730486058c00b863d0be6184c7a2813b0bba151c3c581b905de242453a8b85208e125c22586b70b9a414430f42439ac2356c1c3838b1aba1a3c6af413b802e18f42f9861300e6151c0b18f451426097c40a8f850e7a04ec170824303d90b86507844b0b9a003c3448a01075e36b209dc163002e18f42f986130a8e097c39e8f85142615bc03988af06aa010c89380ed01a20b8423a80c302761a2450792ed0232275209dc8af0486193c6668d2102763c32170cbf31ac21a24121425f9e8a079e616804882e306e47e6410d809a4b92066c2fd027d01a6283854a802f005c0b18f4500d202240e780e11e8a03340ed802701ab040402440cd9ae2043469d40899386039c460406980e6005c0b1880f1e8a01a40448f8506fe03040ed80cd039e2304539847502fe352a066c0c100e621046ba8d7117be181c871847506a2354c0618ed91f11022667b8bd319f6) (ReplayFast.packedGroup 6 0x8e2fc807505e602b42738c59037a092464787630d5e06b436785f70ed219441d380231326043406381bd13262f8c5f28bf90a1215a48d082df255605e40e08fb918a1043627385f725fe100c2eb40c7991e1da432885f904d20a142d583a302920b7c6108f651ede09ec34e92432361008e40288090046107c9624075818e21741248c8f0ec61abc2738c59035a17e406383631eb231c42018367005a1ee40e983630af617dc7ac919100ea139c32b84510b9a33847938f692252102c21a85c50219031e2fc80c7062609cc207c27d05be360a063cc8f0ec61abc12484e718b206b436790fb0eca103c3dc8c71018d103e2ec82f115264aa454b44038baa0a1c833845087f3473c41f4249801e092464787611da20fe48c143ff8c7e11b2124c249191e1d847688471001e18fc1238f61230509260618249235e4694647876b0e52489489884c88493139c62c85f7049202b432f800701a64002124d1a50186323c3b185d9049215cc37f8493127e27d2124c937049224e21fcd22707c71bcc00743cf895225b2086d02306c60dd416f83671965007e00f810c849b007c12640f3803e03ca1e6c01f0cb90eb600f86488757007c33143a9803e19aa1d1d26901350e6e2b785db24b1094e2e58253220600321c8c365103d0e0e0fe800c86df15c42ee849908424082121c51d04850d3e2be8007129d0ca6337854a864f06cc3fa43259b7a18446e043179db610b2185c3910dce1baa175d08b236d0a5e2fe87630d5e0a7c40085fd0ec61abc36788cf159e4afc559427b812a025c423422f84de09cc4b7421597420ffc5b4421188063622107c423030a467481f86db0c3a362a100c00506ce3d1c62c4153818649040a941c18402436431f84db246e476c724800d1eea160c1908feb0381080631f844909b907067ca864482df161c49541498c7e41740a1c27b063d050603f929482570384031410b9aa2042c68e40a384220a5a01bc0c100823e1416f81c10412001c1d7803721fa0e8c868405d88ba01ca02dc4d30af610ac5f28827045e15ec1b191910f6648dc7ac40598ada46aa02bcf71025608046dc80271ef20b5200fc01f00ae17f42ef801e80af015c02c8057001d01663b186c3079e205a02bc01f00ba016c4498c8e803f028c3a586cb003e016402d8057105e0bac406405780ae028c3a4871902821ce402c805d092e123c2d885670ee5028e02e805b014615840a0c05900ba21fc248887281471c6c365801f00b2016c390830a80af015c02e805b0f4a0ca402b801f00b2016c3c882eb0f29015e02b881b00ae08540a04057803e028c0a4814300b2016c02b82eb05f21b0c36a831724da09b40c287c280af050c04d87ad00ae016c3e4818504da06cc1078c0c8293050c3d887ff00b2016c1c187cc828705bc0a181491b5e015c02e805b1bf20c9c70387fb06490c9e02e814900ae050c1938e11095e0eb2193c14300ae01740a48daf0eee381c0b78f711bc212bc706832708ba38241a7805700ba016c1cd8df8869f015c02e852d1c1d05be0a18149095e015c02e80a91b5e3dc46f08e0d1f9e381c0b78415075638220b7c05d00ae0f320a4c34f0152029c208830d029205ba1a7c4af02860dbc0b78a2900ae016c3bb8df5075241c47b2834e8753016c02b8a291ee237746fd83a91bee0eae22e8326869f3d5401480d121420eaa0b7c1431452015c02d8bff07c63df4184816f20e217d41a743e380ae050c02d8dfd095e37ec3198df486df40447178caf02930dbc257814300b2015c0a48dea879b38441d6c6331c190c9e41482f91015050e02c805d00b60eb403f832702850eb641988850ac21d2c36582eb01350c9e02c805d00ae016c47286fd1f3a0c9c185c81705d620da0a1c05900ba016c41288610ac21d2c36582eb100d028e31d8143061633441d6847b01450eb631d830b19a20f341d691f2879b0f3402e805719ad0f36179836f02a10eb68ed91d50bdd0c2e02e805700b60f341858bff06de300a185c3cd24e601fc18592750402003405483ac86170f347b8805d00b6305463b8747081e31ea0a1c63b00ba015c02d8143079a3efc5ff8c771802103c26d4143803e050a051c63b25a21afc05141499bce18cc6f6414380b2015c02d81430f9a1ea43e485b50d4a3e74175414388f6050c0a48fa70aca0f8c3ff830b0d561d6431d827107e310f426e430b80ae016c2da414382920f8c0a1880b08de200a0a4c05900ba1ef43d683cf0d921c6424887be828718ec1f187ff028617cc019861304e609f40e181b31cdd050e401880b00b2015c0a1830b06e2382c0a48e5087c7016402d8383836631e200fc01f07060f0623d800286df3f6c34642158d8e1d0402d805d0ac222420a0c3cf0fd1007e1e0801f1102016402e8823094a224402e8866803f007c1f18493042a017402c882300b21c6c34086cb02820f3c405805d06de1fb431e879107df1d0c77643e38006119402e87db09161f5200fc7dd0c7a016402d8843101a0f3c63c86c50d8e1b240d68f310e061d0433f8fc9028203843ce801f032221fc756887a803f017402b88590e02107400f821506aa38fc77643c190ee21ac02c805d0186026c1e786c90e3212421c1c05d00b61fa4448881b079e0ca678286c6864f017402b805b11ca389c2b0431589e217e410c430fa29e))) (q (q (ReplayFast.packedGroup 6 0x18ac3138623209a005c050831b0d5e455c4ac431b81e60f242bd862b0c4e188c82685870072000c2b2875111d2168c4bd842108f62602079c587002e159407989bf0372349c83789c90e6a1cc43a888e9128e15fc52b83b710bd03ce05b85870afe234c87887310ea223a467c8932816f00e467c89f1016e138c2c380031af611ec99e40b793e20e644fa401781e602dc2be8da1079218ac01c857f05ae189c2b2824d002e2cc41748b4e802f00e40018465002e378c02680c3072e01ca00bc9d10746005a126c3c1007103ce05b857d079200e42bf800308f64b648da8de31f8102de01c906905ae18ac3138565016e1e6c2bd8505085e05841dc8c971d2a03cc4a488510bce2612079c3c707760efc7028e9f07ae3a8205bc03905ae18ac31383c911a601cc19782f70c4e15942f486f5001e261c8f6826f0ea21e142d586391f8a106425084db169d028e01c847b11d901368d780c28073028c2ec8039151a028c22d8039251212042cd83c9058e01d4647876d0dba2bc4056831b11e500e6051861d009a0f2464787630e6203cc3cf800f20ee00e464787630e621d8476887690ca23ddc05b807281e7028c0268cf3079102de83b85870f1e0c8c326404d809a028c22d8469191e1d8c35780b7000a06b491f82990b7a03cc31f82f108da2aba079cc8f0ed219443b18f770c3a2abc2c3878f0de615741db8ae4816f0134051845b08d213c405181f304ce0fe4050404d8146116c23484f10c3a177c026884f11e612741268b5703e611da026cc8f0ed219443b18f7708d213c430e84bb01ca161c2598bd5048a1e3c1fa80b7009a1e5c1e68705084e38840f9847711e1013664787690e7e13c4079804d0a4207cc424847780460282234c7d1001e11a407988aa88d3003c47584691266003c25f89e104e242d401189fa88d302b498a445b88b60f2423b848b08d23b340568fc088d3116c1e4848b08ee028c23480ad000a01cc23881ad0bc639ac8da446988b60f2423b848b11da2174234448b88b60f2423b80a3191e1d8c3b286af0916123447682d106ea03840d9829e891b18742ec848f10ba0d8c24680791826306485e809a891f001485e91b4891b21741b18079183206b43678aa6891711dc061849313e911de0518477090317648e48a8c88ef116c1e480a30bb2166c4298c8f0ec61bfc163846999ba264c6f7445b8146323c3b1877908b6028c64787690ca21d8c23b857f0cda11a223bcc8f0ec23b443b48651061e261c055898088d333cc007445b8146323c3b184f10bb2433437f92d90146323c3b1873120ee0d542718fc10ec201cc2f18fcb23690b46168898088af0be428040a380e6028c5798ab104362d62219c54f04cd061e2b8902681472ac4051898908ae27fa051cab116b227fc219845b16a2061c03a80a288b72d640c388f5093627fc2ee8a430f0a461403941879562061c5a889ff08b62d6421980ad1666161c1b7445b9312115e2d38b58830f27fc5588b590b4e2624219807516922ccc6a08149087a125417b8186887b01d431f923725560a141a744338516333c1e4443185e6022a1d6c5730ace25921d3cf410d9e0e9a059c0b3075902062bd929918b227f41b180808857415c869931088533e14943441185e241e47974403935a082a1fcc0230a9d0ea67a090d322fd09b616c879a849f11249a14135849e04d2105c20b018504be233812e814302844df410d84da2e54201810d013e00140d68a15191e0ea43b1410d87f22c2450a840316c204340d680730ae209cc20b875107531abc1d441e58f76493a086c40316c207941368b950afa0fe4584887100e610a41b484110856242c086860d1de2107c139834f17c631045f7410d85e615f4086928b0a1e183c5e4442b88062d8424e807307f22c2450a85dd247510a61368b9500e60fe45848a150bba100c5b081e510e2392c485849d247510461fc8b09142a079420882f312162c74562441183ca09b45ca857d07f210447f9864a882301cc1fc840316c24954199841f1b2d100e50a83f916122b141368b9503ca02b458e890a84db0fe458483d3142907964cf8a15036615cc1fc8b0904da07a434d875903ca16921fcca151736100c214841107f223145ca43f9971e2e6c1fc863d0ab62e1c8c48b6088232e6c2088a150bba41944cf442987820fe2201c3f90006100c2498b86882328541458ac487f328541fc8b950372027c1fc8b95191e1d8c398841087f3027c50a83f9133e10a45c78b8700ea00140d68b610ae2125441f442988522e5404f842b0bbe323c3b4865110e210c45b0836319ba02b44c9890b0896126c2328bd1173510c696a8b9a8857267c1fc8a148853027c50a8c8f0ec61cc40dc8411a1e22e6a201c47b171d0146028890d18b107ce14485e50caa06b400281f303210fe664787630d5e06cc1d4c6cf1589081e7e384e3040d0d9e306860f1ba50b963088dd484f702dc1fa83a88493151c2f98e24838315cc0d9904082f30bdc280410d86c20b92063cfad002101d60038208804709242738c8f0ec61abc62c81ad004601d414f80e106ea323c3b186af035a1b3c87d83f880eb092464787630d5e139c62c81ad0d9e008c03a885d103220243c98471111101d62738c59037a008c0d68249191e1d8c3578993021a001c64787630d5e1b3c8e783a7107d) (ReplayFast.packedGroup 6 0x2d3a03bc03900ee005c04587230791022e01c808b014206e4278863d002e01cc05b8eed0fc622b205bc0b714ba054c1f686ad05fa1e6205bc0b7117a28e43518f4e816f043c07c80f71195028606189bf00e607444e8408b81162bac05080b70792236424d8073094e176c52385eb0ade40a42c38af0816f005c01c872300ed02860458aeb00ee00e400b89e1019a0f247f18547016e099c0d68ae509320282066c08b13c217745238aeb15222ba42b782d2816f15cc2b88969015a2b92051c1b90791022e05180390116030c1448077002e01cc06686af016e422c10f83c8819b0bec35d8674816f028c04584c30185022e051808b00ee0bec01c8017215209cc7eb910f0daa1b643578651016e0f247f181ad031502de3bc84bd0b55028e52e818514ba01cc1bb8a38811713a403b91390072005c7f181ad0ace0aa4007407780ba2d34530807303a22ab202ec0170116017403b82ef014603cc05b8077019a00e205bc0a30b1601dc01c80030a2e04fc05b816108f6073209fc0a300ee0174177808b002e03ce09f83c8816f022c02e85e700ee028c17780390c7a13c4521873b065a47ac05b40a380ee022c00785dd01460b1c59883bd084209345a740a38072028c1e48077019b017431e855a8147022c371800e80ef01dc07980a311e62bc40f88aae8147159c07985dd0116290c3a8873b0a2e10bc29085a50eaa0784050d041152101de050851700ba179c045803902c210bc03b82d701e6033428b842f00ba022c2ee87550dc6028c16340cd814200e428b808b00ba179c0b0842f00ee0b5c00b82f317f63e9c57880cd039d01de01c801705e62fec7d38c9700ee152c05682c7085a3a843aa91550c7a21420e7caf115d22bac8c48ae4839b10b42ee804d197504fe2b385db0969033602e80ad01fa0f22050c05d05e6145c00b8243019a073c05081cd027e0bec57840a1811602820e7c0cd20b507362c581cf0116145c0b0856723d631ac32340cd802e145c02e82f3048600e431e81cd019a26fa0e6c08b039a028653188c50141073601c80170c7a145c02e82f3048603360e78bdf1dd902de16b80a080bb017405b82710626022c28b8161085e252413e8c8a816f1ed402e40918b12471a02ec05d016e24cc01c800308f6030c03985890122473205bc05d007218f4001808b002e11ec03980b70792070c0dc8577130203342a18894819b2f7477640b78072000c039847b08ca022c28b80b713024734408878508321084389897b1e4e0e4c3f940b78bba10bc4a4405d93c201744b4408b819a022c05b8017007224cc4df81cd0e8641620e6c08b01e727846be8e56819b03344e8808b8116033405b89590116483c150861d002e00e43ba813f07920bdc93e80ad0a9a4162051c0ad0791022e05b85170072022c4ac8947039a25a4001863d01e6028c13582d081e7005c01c80f30785073605b808b0f6903ce2c485170072189483e828f03c61f944b4408b8b12145c00b808b01e60bcc1e2862c81e703cc9088517039909ae23d833720fd073601c925108f641fc66e885d069103ce7a1849b24dd022e01c863b0c7a022c66f920f1e8607c4937408b807218f4314808b007218f431d8629236a078c575849915c9022e05683c901fa2bc40458aae816f02dc02ec05d01e6162401c837911d209bc0d980a10ea21d4c3a786af0d2e3b44930829924c6190c5488287039a0bdc88a40f3816e162402788e8816f162402e85e7007226fc4e8808713c201cc04891cd0fae030a048c7890ca223a2043c271253d01762f381cf0b1223a43a9874f0d7a1cac768869f0a46351c2de805d0559005e043801713c22744256800e810f021c1e4801701222bc431586270c4641344b484250cca2a42048c62b0c46021c1e4857b0c4e4134048897f0c5600e43118087079209c404880f3093215ec313904d002e06cc13e80b708f60794019850702c210bc73940f38c56189c3118087079241342bd83b8812318ac31180870792005c313904d0af617742b2842506a603cc04883b881e718ac3138623209a2562048c5dd0aca18ac38f863103660c9c10b84c100ce03840aa88ca810f021c00b809112d22bc44e5828b152102460438091130e161c07941f1a47a36543c641e385f2198491e4091812206ec138888f0b0e2aba079c8d3240902de4c092d915d607c48da40878afe02dc0798086835f138c1da40f3816e15fc00b85650372349c39887510b0e41bc8fb9154816f005c05b8af120be2aba05bc0b70542080c66785b90b0e06e48fa920514161bd40b58194816f15fc00b80b714ae2cc4572828923960bec07987850f1a1abc36e8d7e816f00e423d80b681e7472c9248c8c816f02dc2c384e300e606bc52d82890c4e01cc00b927d09f102de01c80170c4e298c578828905f601cc23d84f8802f00e4001847b002e15f41e480b70afe003c043d2d90dc5005e05b801701e6021c1e48a63130e09d4144915716ae1ab435c803900e6131c07c85f120c2121a043c0f3016e005c01c856503720c6c531898723da442c1378379010e1a543a886b316ae019c0f1826b0b561cd40e6858308321b3427d84df06aa430478e83e6863713c42c040f3801e02de2c380f3002e0c6c05e8de3126626fc2bf80b6863703cc00b80a10dda0bf43c386bd0a3503ce4e880f30792)) (q (ReplayFast.packedGroup 6 0x194424c842125aa40d42388436811701cc02e82f1011618fc2368ba881172b3450e8073011623e44d3408b80e601746478eb9247e1d8c07081ad0d86018c8968f53073901ce0458b6f00e62eac0058359083e35cc5d8407381162dbc2b88ad100e601740458b6f176202dc89d8b8b001617a410d841f0b322c5c17b843d029102de5688bb114461cb4039857d00ba0bcc0458b6f0ee61c748208f9d1e6206b41a98b170b0e0dbc5d3908102f20d3a045cad100ba022c5d580ad13562ec42d38a22811701740458ad11356288c14589cb1761022e07e8bb08103107c005407788f60d8c1ec8ed908a6110406081c880bb002c05b8081011601745d5807701ce06945d8405d80ee020402e80b7162e05f404580e701aa06b41ca829e81ab020405b80770116039c4ad935316de15c478a8ad0816f11e42ef80770116039c02e8c8f067e1dac329811502fa2a5a045c081144611e403b805d13ce05f42ef805d1f02279a03bc08b010224642ef84790bf61d8c4588077004603dc489408b8102017448a8ab9120a0dc42a78e9a80ef22c40458076810302dc06a891502220204482810f88de135c1b883251d2d035602e80b711ba044408780810c7600cc1e98912816f044c05b80d4822711bc06a810f163a2afa06ac05d01aa044c09fc46f1605044e060805d10620204088810f03ca3664697811308961dc40208d61037206cc588899312dd044e5f980c100ba0d4487183631ac206e458840d5821e039c088805d01aa2c0a088c47b0101043e507846f00ba279c45880b782fa35ba050c7150d0a0642040c0810142017454b88dd03022c0a050c081014222c405b89d68143020405088cf0abe2412079c475041d02860508567163a2b3a050c5dd153a1b543fc40818186017404d8b0f163a2442038c77914862ea202ec0f300ba0204079805d00e2028464787630d5e043c4d392611599043e079805d00e2028444d87fc820726a48a78ba881e7003c03880a100ba349449c405d81e601c40508c8f0eca1cb402e8075020622c47278a02820701c405080f300ea057c0d685df052d017602e80710142287456692ad1225017607980710142323c3b486510ec61cc43bc805d0afe19b4840800f122e2b3c3e292a317b103ce07980710142323c3b186af0eca1cb406189111c9e2d9c17080e10cbe2e8407bc1b912a1020603880a10bbe0a5c0d6808102bd03ce03880a1191e1d8c39680f3153a07d42b38b8881e701c40508c8f0ec23b444829185122d01c61e08071095e0b5c07981351b3503ce038800b01e617741e080e701ee026c170828b0d6e06240c389a516ce1d0c34440f781ce02260bf80890e4e19cc7d440f3878222c44eb80c3016f060450740a181422b4403982ef1232288c39680e71f921acc35b818716de15fc03a8bab24fe2ec2050cba715a224640c08b8a80e726ac5118ad10b4e2ec2038c07100e602845d58a85144633e45d840a180e601c45118a85051202840c489aa814301cc03880a116de15c49a9872d0e3e19445d880a394a6002a050c27700e601c403a9133150a288c3888bb080e3028c03880770bbe02dc42e865f06c601d466e899301c2112c2328ff90ace02847c98a82816f057c0d68c2f0ae2280c32a8a68814701c403b80a320ae07cc98840a38cbe01d4070912f1f2609e2050c8b1018607d4507407180e2002a045c1f3118501c604589c5129a29c451e828b00e1022e03b81f3141e0aac4eb4077820629fc50e891301ce3e4a039c00308f601cc0058a0f14e22e0c482904702fe039c3384073800611940398077116227140bf8f4f01f21c9c339811280ef01cc03b80e71186074446740778006119403b88c301f204448224077821e3d3c39286af1f9228f2039c00308ca030c4888a7d01ce411c07c811080bb057c3db932280730e2c00540178b0e2b8a005c03900160f0402e8a91002e01cc01c800b0c7611ec01980a304e60f242b7807680bb005c02e8073014632a202ec017007217cc0058f25002e01cc01c85470792378c578401780ba2bbc039805d002e022c55682f90142261417982ed016e0b1c38b40b780ba2ab4176908881430be4935807281170174478808b092e2d12045c039001611ec039805d0bba09cc07b833a80ef25443a883f080e701cc01c805d13f617cc005863b08f6000c7d8407380e600e4005863b08f61f5c4f0827309b2128485289d08017022c005807713c201cc0c2837713a101de03b800b0116005c01c863d13a201cc0c083ef1155002e03b805d007202dc0058aef05ae02846648c4e814301740058039016e2bbc556828b00e618f404580171dda23c4073829b0dc21ad2005c077007202843a1800a81430284005c0b70116002c1e480a312a21e143d140a1811600e405b800b0792005c31e8eed0dc6126c90d8de311e5002e01c80770bea005c8928fe30a8e139c60e8821008a196c94e8855085a45545f78da30016028205bc0f300ba02dc55640f78ace2d5a079c08b0bba00e407985470cb609cc07b919d0daa1bfc24c908481ef00e42a3865b058d03ce051808b079203362b7827312a21b8c36a8751098a16aa051c017007206b47f180a2816f022c1398400811700e4061805d169a005c04583c9183a3f8c1b181ad165615c45a084952082026a050c5030a55022e061809b1bc6) (q (ReplayFast.packedGroup 6 0x13540198b1316062f1c08140cd81aa01c401780cd1626018c31d802b1496002c581813702070a7472040d588f6018a066c06300e202fc0158248817f02fc20c806300e200bc0158a4b0016107c2118af7161e11ec2f79223152e0c245e182fd04c902fe038802f162202fc1aa8071005e35cc58a40bf805600bc0388a4b160603e415382d91a1501c602e82f1005602fc09280710766002c25780d5138a030c50791a701f2107406640d5805602fc038800b01aa29f4081818d1741040e05f8b83005629f407c828900ba0bc4031812500e20ecc31e800b085a107c60f904d0312269206ac0710016107424c80d5020601c4031800b083a126409782f70bba0ecc31e802b00ba153477685650ebd040e02e8063017e01c41d9863d05e200ac5388b85085a067c5f7904d13310356038800b083a018c001846506b20c2a066c42d1c8502fe1e0806280e3018c001847b00e102460a2800a80e301c4031805d005602fc00180910d122f943088bf8812300ac066889b01aa0bac2ed8090819b03345d040918122271206ac02b0d661ab439a8ed121e22a0c5679035196903360158acd14fe07445c240bf8c7a000c17880ad04ce18444414071805629a45598b6703a22d6a015c00b00c6017403882f10c7a41a416b87af0e86033428b80bf0cde03542168eed246e1414283814506fe0e0401580a9032e076492a40d585e218f4337801b063e212c08140cd80ba018c038874320d20b5c31e87af05e202fc337854716d6287c2b885dd05d22e8c00d87e5063e212c46640bf80ba018c038874305ae18f43d782f1065e0cd413480bf0d12104462e40bf80e2018c05f8a1d0bba0b5c47b80d4817f017403180710e860b5c31e82f1017e0cbc18e8334817f070c44d80bf00e2018c16b805d0c7a1ebc066801b063e040e05c81c4819b018c03882d7001610b46568e74817f226c031807105ae315402e863d0f5e0bc420881650fed01c6005802f019a2c3c23a80bf00e200bc0058b1300c62c0c1b881030c220c941b98137070230847ae41039b7a03ce1bf8f5b06950336017800b00e22c4c031847b021e2c0a05fc02f00c602fc47b8b0e817f00bc25d917b095e366a045c00b06b62c0a038c02f00c601c4588800b0a8e17d432d8f25085a32b46e74071805e002c0318071161e18ec23d813f005e279c0dc800b09e201746b08bf30386334458a8af7083e41ba038c00b0ade00bc2118b0322f617a46338b14805f018c01780bf143a022c061863b0016283c2378071138a03e423d8e8f006638e41838a1e811700bc03889c50976022a038c00b005e033403880c2819b00bc07980bf143a018c2fa80cd0d62287a066c56704e616142d287590dba00bc06640f3805e003a05fc02f04e615bc05f91f70eb21b74066cc0913ad02fe01786ee812324e400789d705221012045c2fb005e283c912884508d6158a039c0f704e641ea036c1b90199013e23a800a805f0f4c189802f009e01b4117827d00c611ec9188d8880db018c036804f0c76017442585cd08f63f0c2258033017e0df40b0825f17f6161c5c4406d970a2ea410d8acc809f00bc027806d00160174056807316ce15c41798273082e1d4435786c308ae026a039c00b00e309cc079406d80162694189822f01e5013e5d0804f00da159c5d4406d8bba1dcc7688ba9230a2e12027cba10c3a2e145d48587230a002c3c486511acd00be017806d001601cc02782f71d9201c432d8cac809f01cc1388203062609f40278e8480e7018c2a3800b00e2013e17c809b009e4652038c57304e23b247e88423206100be03184bb00da002c03885470ae609c42ee805d026206cc0f486950d361a643ac86d9082e0244795802f175901c6031831303c901b61388203062609f4005820300c62e1423781c303664122031c08b00e6017464787690d3201b403180ad000a06b40388b15016f09cc0f440718ace01b4031807300ba02b400281ad011612fc64787611da21da432887630d5e0a842ef80e523061e843c780710d9e02dc122816b105a0c0c195827a80e301cc04583e313cd018e045807300c62c443798ba880c701cc2ef8063191e1da432887631eee01c408182071405040e031800e80e301cc2ef806300da323c3b18f770e620174276800e80c701cc64787630bb201c4039861d00c619a45d44063811601cc03186f3152d018e03985df0116017403682f3191e1da432887631eee1b0c35786cf1f92115c0d680e116222c54031820715ed01b604582190222040a017c6af0d4e085c521829f005e01b2081c073191e1d8c35781030d9e2b3c072808b045d0446039811100b9040e039808b13ce003c49c827101c903567a98214816f09cc0398c8f00ba02b400281ad0621022e039808b00ba035405b8c8f0ec61cc487880fd060102de05b800e81ab323c3b1873109e2226c87881030f3d02de3788ace8117022c06a807300ba02dc91f8111835a080205bc00f0b0e01cc64787690ca202dc474893881ab022c05b8073159e34944af40b780e601740568005035a035491f80b681ab01cc64787611da21da432885df00ba003c50192d501ca1e8496e80c2816f01cc02e80b705e218fc2368ace816f01cc64787690ca2017405680b716ce2db42b392330f1d02de0398c8f0ed2194405b80a3174902de0398c8f0ed2) (ReplayFast.packedGroup 6 0x57c8c1410f811a043c03a8005035a02dc64787630d5e0e9c098800f264620fa098c10f05de0ffa087c08d01cb04c425f40b7811a043c072800b003602dc00281ad191e1da432886f314a6278c91f8a92816f00140d6800f247e2a7c64787690d3202da072c10f011a00140d68c8f0ec23b443b486510bbe002c0a0816b0de603943d08a5325ba25aa0b5c08d000a06b4007923f12c9050651b8c8e821f043c04640ab9142003c93088d481473094228408d811a028c05581411246349444f4141815602340a0893d1a4a003a0a0c5df191e1d8c3578471011a039c953829f0366258a055c08d0156028c4918c8f0eca17e42ec81410aa2393c5bc857f26ba1f646ce4141811a248c5d9808d03ea2e5a055c0a30282002c64787690ca202342fc86f314a602ac47e88e126ba1632055c5670155057e7b0878e8283323c3b08ed1014602340a08567230a04e44844141814602342b3891b0157323c3b185d90d4200aa051c0ab014602340a0800f02be2b6a0a0c0ab014605e464787611da202342fc816b02be050404d416b991e1d84768808d0bf2030c0a0d1850281057e64787630d861abc91f8103060102ae0518179191e1d8476887690ca21d8c357914702be100c055816a82f3323c3b186af05e2006c31f815f08da05ae046800f24c226ca0afc08d15b634944b140a38bf20864051808d001e1bcc4f540a38146323c3b186c30d5e040c0af40a38146323c3b686dd04e630240af40a3991e1da4328808d163e028c57d415f811a2b6c3798a9a828717e44ad815e815702ac45a41318bf2008c2a782df1b39043e02685f9021d028636781ad01420012046c131191e1d8c398808d0372003c08e9076826302342ba8471193502360988c8f0ec61cc40b5808d035a43c40c641318ade05ac0c1856f02d6323c0c888b509761d8c7bb873102860bcc098847102f241dc2c3824718ea48741fa8339059906463b08ed10ec63ddc0b584710322161c63a921d12ee11fc015419183222bfa0caccff0bad06465b18b75231a2aea0c6cabb0de2003a0bccc8f0ec61b0c3578abb001e115c57f416b82d606e43fe816b991e1d8c00781430ed219443604143862a066c64787611da21d8c7bb82a1062617640a1817909c6177c2c3920b1f561e8490e816b032a1704241802a82f315bc25541498b9a1e020a1c143191e1d8c8f686ee8287323c3b08ed10ed2194486e84a119aa106418a92b1061d04761ac800a81bf110c6d182da80c730640c883d90c22037a02bc10717ad006e00d8209015a052421e8bdb26ae015c1148be326b23144182806281af000c058c61117c9015e00d82090b9615f428980ad0c7e052421e82f10af22f9419080d726b208d47c6830500ae11240a74063823a3edc958401b87820bc4031801b0c7e0b6c0a180b126ba08c42a883a48287018c11686408037006c5f2822d2101018e17880630c7e050c0a8415382a605e45178add124a039c7e48f311116177438e818b892e00aa0bcc17916410626774901f205105e60c5817903122b74517828b176a063414d86ad1da22e648c28bbe82f306245da8b7b09322e642358178831b01fc17980e102a906260c4818b936a28bc5df85a715b906265df8fff00c62dec015845f173105fe2ee877282f32dec2108bbf072e2e620a9c31312ae054c18989571fad054e5df86d31da21e842f48b9880f7076c11e807b0b1e19f20a0c567173217642388587048e089c30084bd183504fe233842309260e5a097c1b91ac504ae20a8c84822b1b5c0054113868a449a088c01306a226dc26e405180a22c1c4f28a951bc62c2a028c11115ea27942ee8b0b00a2002c20f8113160a18ec23d8033021a327c015411389323c8a088c0511616161c2bd8363183a0584206800b00a237646cf883b05c9043e011843280a3014458641038d9e3f240d6812a80a301440878b0680a312fc64787630d5e2794081882b004601440d686cf1529043e2fc8b0b161a323c3b1873121e206e44f2410391b627940738eb9152903e615884f281ab070c13e81ed03ee26b458d896d092611ac87340cd80e20b52045ca1901ce243a038c75701fe1104228405d880e1f7a026c08b009a01c402e914b035a11c42ef842b1ff101762fc82db17ca12fc045804d00e201740058995037a23242168d9d0a12153c0a280cd01aa175423e844e81ab14c41a68f10819b06f400986a913263c42045c04d00e201742fc84bf06ea0cdc060873300ea11f2042c519080e463a026c05d0bf212fc02688c908e20b6c23e8d98809b022c8a5800b097e021400784790c021da432891110f1e30ac13492c7009902160458071097e06b42fc8ccb01c20d7c23e82f1260e18fc94a8085050a4c7a045c05d0af601c40d685f9001612fc04593170b89022e42e836300f202b404581eb107a026a045c08b08e6468c05fc4930055022e1d48473040901c602e80052532426450440638c7e0bbc2bf814119a201fc961913d24e6071c923405d8bf215442fc82db1b3900be2fa8614805701c4017802b162603340458b0e8057002c0178071019a2c3c23a8063017e0ff405f80630a8e002c038802f019a2c3c211802b1496017458180f904ce10b406a86290c1e049471b40d580e202fc031802b04d90336031847b019a018c31d802f00e202fc0158a4b0016))))) (q (q (q (ReplayFast.packedGroup 6 0x401083c1011607bc0e080e7034900fe19a862d017208b40b2402185e2053c7b890b2800318fc00084db01c20f040f982db0042015c221837b149215442a7803f0a12324c28285f705ce315c7db8545056a0ac40068f1e80af18fc26d83c101c211442e6802b00ae017c94a82f11dda0f840a792df0679017e254808a80af34640838d4c804318fc00084db01c20f0416d80d91ee23e9415f82bb005600842e681e708a100860708f71005618fc26d83c103e6119401080710126029c29c900f2556001c045806b218615cc0bf81ae804300ac2218ef90bae00fc00fcdd71b7634da000c63f01c20f040f98313097613440008fef1ee23e9496b8175004e008401482bf057601c45e1805700be007c6e0405f8aa2153c05792fe803f0aec0708dcf1a6e0e3c6ba80b507e604cc0ac801f0ef9015e5ed8c7d1a9e00fe27e8550800318fc07081f309a2000422885c70b9a17544d08225007e350c0c68d44807f041c687818d1a2100060708bc50c7e07cc26882251492000401f805717b500fe1e0863f198a3bb2000c3c101c2292431f81f3011602040008bdb1a8a02f404f85510886139c649836903e2037a000c3c101c2022c524863f03e6041c0008d1117ae331c05e805f007e027c10984e701bd084e1e0855081bf4a1c06f41f389ba136467e804883df0f0400781eb811a00aa0f4c15d211a042489184cc83cf3be47da41e3800a06e403a8018831f11ac0c7410b821637520e2c493092a06d20d7c0750337028402cc6ef00b1002e1c6800a831b0e14005418b8836002a0bec3890015054e1ab800a827f108c005413d870e002a087c46f001502f61b8800a815f170c12940098b9e002203ac6ef015e01d4002800f1ffe3d0405e81af038102f637780af00ea00140078f411ffe1c7c2bf8d3107261d1479189530b4102be003800b001e01d4002810f01fa0702046c399095204f2044c599001d01d60c68075038200ac09f80c30016107c04481c10afa006c840808d0f8a003c0f38153186e30d421490f4811301d40e0849503220be41ea800e80eb1bbc0448075032202b404681d10bd205f4563818c811302b404680c30cbe002c0708088810f02b40024059844e003c02c800f031a021c0c8818b001e063405e800504de089c10f819b03c616f405782f7038a001c046877303ce32720e2c63f05e24aac8078255063e02e45f0866f0389078e0f78a34833706342d785b3146a406c3a5811703ce1aac04693090425062e007818d017a00141378227043e07ac01584930b6e46241c981c125323c9c0d6935b22e6322c76f4087810e0be42d685b9015d05be21081c0828b11f43b34059813e07bc02c413f801e002c09f81d0821f107c1ac80679ae6003a003c007042d016e08e811a800f003c0c5810f000e00146f1808c800f001c02d403786c615ec01b851480b707cc1b189bd0a9e00de0c980371b39001e02d85f7253210a4033929909ce217400381bf01a6197a033c1ad0056125c033822f033617a413781e90d263b440b7863480b70dd41b192990cb6002c0f9833705b61aa4222805b17ca3c440a241318262003c0028de303c5060e22490b2830306740ab413585160a2409a4153873200aa0a1c75f0015040e35786c30205003e015800f030212a40c18273214a050a002c00502a5005e002801684870014870408b800a022a11ac00524cd01ae002806a82df00140b741e7800a079a118c005074108be00291fe845300144aa409f800a027a00cc0050031089e002925a843f00144c64217800a4d4a10ac0051d85083e0029366841700149af4209800a40b2103c00512f108160028e188403001492541f5800a44d20f9c005226507c6002886483c700143f541e1800a29ea0edc005159107660028b9283a3001450c41cf800a2a820e6c00514dd072600289968383001450641bd800a2d920ddc005160106d60028b768353001443141a5800a240a0cfc0051241066e00288a2832300144f7418d800a277a0c3c0051399060e0028b24830300145cf4179800a29520b5c0051361057e0028a88828700145714141800a2af209cc00512cd04d60028a448263001440e410f800a235a075c005134502860028940811b001445c4067800a243a007c00515c6003c2ee802b00ce0284495808d1776039429f8b9e81cb001405f80751115023600280a11256023457140a1800a003c2ee800b0056019c00d80eb1776124c05040bf800a4a92050c49f173d02360c08b9e80cf001400789bb00ce054c0dd8ae304de06a2033c00522a60234571800f051626ec03382f7036609bc3f8917480cf00140509153011a0bc4571800f051626ec9558269201e06cc8ba86b30c62085c0339086816f105c00540a18142001405f8bba8143001400789bb03822b8a046c00512562b8c007828b0bba039c14d86b7030e2e041ba836301821ccc4de404d84de09cc4ba402384e62512002c08d009a008c015808d000a08040d680a10bf210cc64787630d5e082c3b285d9074e304a002c0b7191e1d8c35780a1011a050c0d6820b0272001440081b4816f323c3b08ed1014204d46ff9183124d001600281ad074d02ae61f800a81430234072863f021e323c3b186af011a02ac45a83ad01423d02055c0b7021e00ac30e8c8f0ec23b443b486510ec61abc2ec86a10156) (ReplayFast.packedGroup 6 0x1202ac057003600640d78001020610c435d8051264a02f40bc8055013d016602d81ba80af076c02c8057017a027a02cc01b0002006417982010612000416e82310ab1015e0d780050372015c0a0805580b2006c00c807f0afe0bcc92381c70aaa015460240598bee0004013829305be1b7a02bc0050aea06bc8f48047892a00aa01fc5e9006a18e201bd0a5006b12a401540318f0a1e3435786c30dba1b3c7e48adf259249b40d8803501c609040ac80b28037006400380570009006610c8001805600fc023800100ea006c07285dd001e001c2f484a92385000600c803f008e028400081391f921ab4018800e803300dc02c800f0336017c0d692990031017e01f804700020a7c01886ac80b3017c02c814080bf0234023c04701d601640ed404783a200fc000801b01ca001c78a81da807f00fc015805f00d607440ec81e10486177424982d3008e15cc2b7808701d501ae02f802b03ea00fc909807d0bba01ac062815f05fa32d48fe8785033e1b0c0bf8fbb0dfe045c96181c4818b11ac249813f072e003a03ec0c3030e053c23584931aed01ae01f805f005607d4035815f02d632d43c286af22ad01ae09a85dd087607d4909846b092601ac0b8800e80d708a40b7820a80bf00ac04d81db027e124c00b818e808f085402380ef0ae206f40e6846b1a45015e371807480ab15fc1b2807d211d00fe02a803f0afa066c2bd800f00be036402b84210bba3c8a02fc0d90932015e061809b0b4e05aa01fc03f000a078c837800e807f001401f80e7001e378c062403f80aa188c01b8057116e053c01f81310289015e01581f5095e015c2bf85510032070c73c4057805607d421c8fff0aca071406f8eeb001d015602b8215085a11f402a8dca80af015c1b181ef06c611f402a811500563d3462381f51ba1015e2a8847d00aa374a01fc00700ad00de01f80d300be027c2a7803700d5035e05e8d3481a700fc2a780d302c2081473d80d70bda3d6c28840d7813e153c75a80bd03a206cc07540d3813e153c7ac837f1b8202f40e88f5906fe00fc2a7803701a600040d688bb013e03ac0e48589017a020475a85571d61034e04f854f085a085465c8eb1017a03ac0de81d9093224d201bc267106a00dc23e40578dc6001201fc03f013e015c03a809f000a138436681e31a3e1cdc650823480af001427080190412015c27a872f0e6e3b4435b86cf046a351a062c09b0842050205dc707017102de17c861f0d6e19da02cc00f0b4e0162047c273016d011e2b881b480430f0401080d7000610b4344935b0c2217cc2a381c303f2011c221811124a9011e00186110782008406b842d0d124d6c31e81ff066a0bc402380bb07d6025c3d983b0808f3d340388167228642ca010c0030c2218f40108449008e0bc40aa404780060084224808f0a8e184402382ef01e2070c0c18f71018a05a46ac4047800600842218449011e151c06b86110c7a17cc19787f70222059476d92d3008e31341274047858642ca010c08f01ae000c308863d0be602442938f1d02660bbc1978047088a034c0108f1102a23e146b28bc301fd05461778f7902a1011e2f980d7000618f4308808f0122149c09982ef008e05560108154808f18f400186110be6035c04780910a6a149c09982ef050611443ef87f70042175404e822b043a011c0d541338122059477681330fbe029c0bdc011216504ce0488f1d1f0a2f0c09980ff890a00aa047c54701ae000c308863d011e024c04b80ff0892024478e87df05e23bb40bd802107ce1602088c2c10a6503fe0018611022203fc0148183012e000c30883c11ee23bf40d3c02b0762121207fc111012603fc0c14111812e371404840d781ae2f942e686110896044478e83830f0504463088bf30b9617cc5f5817d17de3be40068f871f721512067c5470be61a240ce8f110bae14cc26f8157034e184422680cf05b20b5407d80e10c220bcc31483550a8e17cc7b28259187a04440e081091faa42320e0cd6f1a9205f46a241a78be618a430b8449038242ca0cec35d06ca1a242bf85f30c5a4014306860b041a11340ce802d019e36020cec027034e067415185ff1e0d08362bf862d0c161834344857f200a0e4422384410baa17cc36f810119d507c6975819920e907be78e808507c9070631485f30c2e11ec31281c10ba2477c0a48443002214d40c48f4d1b2d07062a3862503de055c0e041ef804e22dc08041c18c5217cc30b82f305de11ec2a381c11a7e04240dc8d588383423469f41a587be1372042c085085906266c8818d1b2505fe2b3800e82e315b40c4416f827e05aa0a7c13f018504ce068812c820f364c0be8d9681fb1eac3e788690f9502be1ae82e310aa0a8c0e992810b763c7405740ef8ae20502073c16f0185037e0e0814103c6410206cc1c90382169c0a0408d811a003a05cc4d90d7e12e2045c0fd001d01ae1028161085a085428b854f1d79017e2a7803f0afa08140b08cc3210100fe01f854900be163410281611985017e04f80050002017c0dc820c80bf001404f805786f2028201fc005041e00fc04f800102e201d201fc09f0b120004002809f041e006443787310ea2083405091e301020702010cbe5007d000602b83c101c20004010808b021e001c2f481af17ca42cc2c680ef00d600ac1fd843b00be1c3c231405781c2)) (q (ReplayFast.packedGroup 6 0xc51d40ef80061332075c0032119039e00181fa81cb000c4a140e38006048a06fcf25000103660018e4c81a745e400040cba1820002062cc1d000102fe83f80008177000c79f40b38c360002058cf030001028e00182f48143184c000409f8c1a0002049c63b0001023e3028000811b180c000408b8bea0002044c5f30001021e0018af88107000c57d407d80060c3203ac003061101ae0018b1880d3000c4f540678a8e0002032c00304f90186308800080bf1864000405b8c2e000202bc60b0001014630780008093000c16c40478006014201fc00108ca35ba01ec00300020b6469780c108920d8c1a892ff03ca04ea013c47b00010086968800080130bfc1f0842c8007000401e80030042184430482d7001200fc0808fa3004e029405381d70f0642b201fc0010012000c01f8020807b0004001802105ae00f4177863d0c2200245fc8edb209a4b4c0808046807b00f480780010006008401e8611014a012405385971eb9012600083c11e9900fe3088046807b000401082d70006002430884491f462922010c001007a0bbc0048be50fee008492e8d9c80430004010906a807b0004001800908862f946ce86050042152c27e836106d2175c01e885500c2019401584b1090900f6000800900063674010854b0a1218145f2844310ea4954000800300122f946ce86050042152c27e8449201e05ea004c001005600fc01080030c2200241e084af007a024478e838106fe029c0148127090900f60008003007e18440248021007a015c167845080af0004001803f0c222f941e08049004218f402d403d8002000c01f861117ca015c0108049078218f401e805b8a9610b4876866e80af00041e08838807b000401f8021000601a43088009078200f49ad81f91ed6059a024c001000600fc01080091f0a0dfc30883c10c7a0244024854b085a156c9ad8f0e80930004001803f0c2200840048f8506fe02440008003088a00fc0108009078218f42a5842d00c6156c02d403f8002000c01f86091b3900fe00083c1001241a401f82ef009210b402b86570442064c2e8805b8082028a02bcd4f038605746b1404980b601640538f1d082600ac7bf801e807f00041e0906917f218f401f8049096e0cc418b935a80930004004803f014e41a4153804908a21f8402c8f1d0826015600f802a8093000400183c10012029c0158445025212bc00f8f1d00ae089201fc00120d2016c000906900020f0431e8435237a0752004c00100060f0401f804920d201543048009014e3d3402dcbf9190a01666e780579b6a06346e040098002000c02a8049007e119402b8db50012373c0c6832480130004819800300aa18240249069007e3c745fc812b051a32145e1837f015200ac00f8009067a065202bc04917f2000431e8eed078210b417883e11822417202ac001009241a4178863d0496000401f804900aa41ac05383810121015600080490c7a0bc483483c11e9a092a024c00105e2000c1e0863d0c2200845f28049065210b2024c00100060bc431e861117ca008401f809107020cd40cb92370a9500fe00082f1000600fc3fb80b100020bc401f8bf90fed00fe0008003007e41a41788125008f1124524403f8002008492e403b800217cc2a3879b21224aea018ce5b1cca1154731401984fa39c41e78e788017000400380030b8e17342e8802b088210fc0058bf1132606fc66e84eb088e012400880931eca05cc04182330032068401f400b8002110401585d10b9a171c0038003006200ec8ef8f711fde00440528093014e3d347b28173022a111c0058c6d072216546f2400b8002000c8578019021e002c04d80c311be417c48d403f821e431a01dc4410092111c076803b022a10b486b8c62806317442e685c7000e152c12d8f4d0022041200cc001095e000c0288017009e129475440178136030c58e8906801f246c27b891c8017128c6e84007800211ec1e0863b000e4b4426c84a1222e002c01580b9017602940ba800f08a61dc422580e10182010401d84390b8e264c63186170726032c119901103da30cc0fb810b002e006445482f9114d006624b84890e361a0400c801b823234cc152401993b60e6c4e740178bba005c24b859d1dd1005e13981b911c1003e000863b08f6002c007844703e5003e00083631f8603040ab80011f86030423d83c125a218ec05c87a7014a1f02005c00108f60012003c0010c7611ec003844b1dba0012003c00108f6001c19b8004800f000423d863b000e17347e1851f018206946329334800f000431d847b1db60016000863b25a24b7c05c4001801601d42ee8001000a003c00b80ad0cbe001c0708a430ace161c78a87510b4a09cc0e740178002005c028800f03d606ea00bc0170032006c02381bc8037086c0074019801e076c0f58140802f02fc00580750bba1bfc3a880190282005c04085a28033002c05f80750bba1bfc3c2875105f200fc04781bc80170004103840e800b006400d8055000a01d401881db0282043c08e8081001603dc375403180ea006c02b800505f201640de81a90bd200dc02d815301120be40c5859f006218da02dc00500ae0be43ae800e80b3001408e808100cd015e0008191003606ec002811d039e15d402b401b80360064045800480af078c8ac405580aa015c00081af000a016402b81af20be) (ReplayFast.packedGroup 6 0x23400e404580c2007201dc2b7003900e6028801c805f12a4031402797e62fbc01c8be8804b012400e4023803a04540308058803b008c091801d00462f9401d808b004e00942e88011014e3d34037402780960096013802500462f940458d3f01d604240dc81811ab1009e026803a803b009401d8d9d00ce0074859873d1ab200fc07581b902110096012802317ca00ec022805700be3d34013805b0a5200bc314888c80bf008c045805f014e05b40ba802b00de19e42a28f1d090901be00e802317ca022c16291411b3a0244221853280bf2f94013805b0a52367202dc02301160042013c0230116009a02bc03b004a008c79082cb003a42cc2248d9d00462f94045801d00ae019c29a80c9012200fc6ac842d19a20542022c023004a022c022867905962f940634045807614bc6ce40278cf20042012c0451b3a00ec00e8025009614d42218090804b00ec012802301162f94088813b00ce02ec2288783004e3dc409c92c10195009601d801d0892024429a8025009705240114025803a019c22480910a4e14d40118be501160324164802524a901160e58f4d00f9010602380d911f500ee042803b008204fc6cb8be5026e10b47a681cb0b264c140388c470a8201140258589029d012e42e8023011601e499f80ad1fb23d64167868719562152022ce551cb21174715404182c201146cf4037806e026a01dc10d0b1206da014c2f90135009e6cb8189029a00ac38684848047008c08080291f46029c96b884d034d008e01d804d00be00ec0138023004b0194179820317ca365c00e80411b3a42cc6858d3f0892012c0ad80b50122364429a852d1ad2367c1fb8251075619640378bcb19a5008e02f8d97004a008c013805b00ea021c6c1407585e615fc03f807a80bf0094011803b0112009c21681171e9a2f94026805b1cfe4b0c19e818080b7070c4d68d58809b019c6ce4023804a008c139813f1b2e045c6c14023804e0094026813f1b2e045c216804117ca360c668826f0045013607a80468083016c00e403b804a01342168d97007635a413185911c360102026c02717ca00740268cd100b7015c6ce404d80ea007423280651b1e039413781408083365c09f80f71c5100ee040813f07a22dca013c03b003a009408c8027012a025c0ee83812166112402d8091022e49546ce804109fe023c090402780760094859801d1f0a1124013837f012200fc21a840b016100ee012804d007642cc39e805b0252495202dc01d1f0a112439e8f130122045c92a404d804a42cc013c01d018211240eb809501521f7c21a8090804b009c00ec01d004a4b5c6c0401d803a019402f805b1b0602cc05e804c8167007409a405b803a016c032805f026e02cc09a8e808167016c02f8137006a3a6202dc01d027a022402d806502a501162c4877a804b040c01280448163088c0a7401d80be02cc0988d970162152c049805b0b8e00741ec8132803b017c0988d97026e03ec059854b0a12007492a40b3816602c202fc08900b6024c0aa80258252045c6cb8113023e1e0c071401d803a017c12e80ff01ce022408e805b004a41d2073c05f04c6077c70d90a71b2636640788d8f0b12039a078ce9301e238f202fc01d00be03fe09281291459017e0818044803b055c045810300b6017c6cc86270c5203fc0ac8ff30a6a01140928129003a041a0acc0ff047608e4092812904ae007433d810682af09742df8089023a016c3138629034607c207dc0fb1b310556044805b02a7024c02240f188b203c2043c08104e6021a022c045016302c409ec1311b2d02c66cc8137085a03ec1b180858a963672022c08900b6189c05880450a5a02146cb909f1b050116044805b0c52189c058811d17ca366407d804501c6365c7a68c47085a0f7c11e8d931b36360c22a8134808b1554022836b02a6070a089c113150e047a098c11f02263d6c6c9411f9b3200e46c8411382fa366207dcd93027a3642067cd85019e0502071c17d1b25036e002842c819f04f46c340639b9a36fc0be8dd08087365c67a815d0262055405080430092018c06d844717de149415982bd02b2317c07180fa8087365c67a8bef00c60124098815502ba028406d8447057a22dc02180330226488c06785270f06027497a40cf82ba365c67a8bef0262018c024802102aa00cc06d81132446111c45b804306aa02846a480cb0ba6047c0768001019d047e07485a9023e18ac1f44113822608dc2e982b10195036e6cb81310142045429a852d0896178405480a70092036c03e86e881fb0ac429b406382ba055c67a8d97026200840aa815d01422fbc2a580a1088e056402480430a0a13f403183610c5a175c09082f3050e2154157806510b61f1c79c80fc82bb365c0308dce8043009c01041598a1203220abc0f3022905566cb809f1b9d000e00189708033000c00c40cf800607a2000c0cf0001054e0ce800081fb000c07e406380c60002011c00300450136001804c805f00bc000415180062c6a03bc0770001035600180d4829f000c1cf414586ce00020a0c211000104ee00181fc8273000c3bb4135800625b2019c0330001042600181088267000c1994131800634ba095c00312e504a60018c20824b000c7b2412391ee000208ec97d000104660018c06822f000c8f7410395fa000207fc003200903de0018a4c81e3))) (q (q (ReplayFast.packedGroup 5 0x53c05e8eb28047015c78f80eb199e03ba00ec465087617a4045836d0f063d6c00e8461082a14f418c870a803f0d5402084af003201140178ab90066046c0754015804a022c6eb80450ee200bc2258ab90fbe00542ea8535014e04ec841400d897600b42328045005612bc00684a51cca04fc24984bb0082042421d85dd031e050c65b855301dd0036016804509760034011803f003e475413392c30069007e77c8037003e114201bc03f008a006421f90f5006e3bcc01a4023801a00b425d804500463dc4524801f81d2007a011c01909760034015802d095e3ed400482f30c560114011814d068e00fc22885d10a1a00d60e181511ac5008e00c84bb001a00ac01684af1f6a0024224814b00450026004862c804712ec00682ff07d610b200fcf4d1ea9003601684bb005612bc0228035001a0384224804300aa10847de83e700b2375a006c023006a009401684bb005612bc02287e706fe3c4c053813b001a007c018cf711eaa037414a86fa804700b40228023089200d425d802b006212bc00f4035805a011478e8023089200c401a4037808a099c1d74035868611240a683db075d00c67b88a48805b013c01584bb095e12946e8402981a2051c0964019804a0064023804b012600e408280510076013c0148da8803300dc01a804b007220d40498031089600ac0168d4f095e070c0a88018806300dc04980350c4e400c01c9223009620d4310804906ca111c42a8181006209fc068805b095e014c015405b8c42012c3c1853702520e92029c04b007200bc77c801e806301240258039006a20d43108037088e0604313862901263d6c12d81171e9a0f7c6238d63006208f40a84037812600d431390030072488c025802b08a6113425783910ba2110401b825b1e9a3be41ef916f024e007a01bc04b0092459a00cc04b003100b604980350c4e400c01c9223009620d431480490ba2110422380ab03de459429d84ef022a0a0437c92f3005900d604984af006e00d4087804b00723afa01bc047006e15bc2ed809300a6030c500849906a62752029c047006e15bc029809300b63e245ae80730dc60edc1df886d1721016e023806d006f014c0498037008e2d7c5098b8d0efe12642ee818504c1014e310804b0126189c01c929d085a014c8b1825b09de045469692fe806f043c049803700d601a404184a702c500de04980370186281c13984a70932132a01bc09300b609cc01b405b8bba06142af8857156d014e310804b0126189c01c929d085a096c02983cb018a1a4497f4059894a480200ec0fd003900f601e801c80af03e400e4051828a0072026c38f0039012e04f801c8093) (ReplayFast.packedGroup 4 0xe0018025011600542e685d525c611040228019001612bc20484b91fde001404c80a5024a001c05180770c5a070c1ee8fb7019e04ac0f6810b0b0e2272005c003004a022c00a85cd0baa4b8c022801909b210b4008857f2006002a008c015008a006426c8f4d0ba200942e6808b0022003406185dd085a000c01580a30c5a19bc2b280d48007009404580150b9a175497185d1008a00ac00680190042136400e81171e9a10b425480111de6000c5a34021888200642578409097205dc7f7800501321ba43b381d303323b6405f401f808a005400c801f0e9a0cf426c8f4c803f011400c844b089a08fc0148fbd01a2404c4ee8f550c5a0f7496f4015802a00aa00ec00d0136007c0614015801a008400e80150952005e00b8046802b008400e8015095e353200ec021095e003401280c30136022c00f84a9003a375c022844b022a009c2ea80f3228214d4053813b019900760108025001a026c061801f095212bc045801d008a00bc5fa80f30a4e1e0c1a08535013a029c09d803100221ba49508da2803f177402382f924d6266c17682f316ba2e4424a856b016d0076012800d0042026c04580190142112400e84a9008e0be4026401d895e375a00ac025001a030c2ee809b051612bc0458019008212a400a8bf5003e0284069801d0046)) (q (ReplayFast.packedGroup 3 0x54070844505c21ab43848003001a0094045800101be038417086ad0e1200640508465005600541b6805d08c20072001cd4f17f2006404580a108ca037c15c8041004612a42f480d7029d00060158025002a00340458045003e000c225844d047e0d54070800b00123e1400980c11e3603b40028855000e079c04d80c305c200f41a886b5000219fc00d800e8013006417992c325be02e462381e70011002e0228003089600542268ef9003e009400c8065068e1dbc940800b01d20bfc032804501b60114225876f047e022c00c83d9017e02bc04c80b92005002e045835101460f743164005895e102425c8099000d) (q (ReplayFast.packedGroup 2 0x1ab404580df0186026c0158017087617a490684df000a195c21640078116037c170840301c2064c21640058116037c06181c3135a0024729400380560094045800101be00540018005000d002609780ea800f12bc6a780410952375a002d0a10859000e00680250116000406f809b01860a2c00c80a10056) (ReplayFast.packedGroup 1 0x5004a003400a80010006022c01580df095e00742548007038626b473c400784ce10b2002c025001a00540008003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30144 : (runProg 6 (evenMask 217) (s30144,get4 s30144 0) p30144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h90 h93 h100 h106 h107 h109 h110 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30144 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4374 u93 93) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5364 u90 90) u107 107),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z6060,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6992 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z294,(R Z4643 u109 109),Z294,Z294⟩,⟨(R Z1232 u120 120),(R Z5483 u109 109),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2304,Z6504,Z2304,Z2304⟩,⟨Z3458,(R Z7690 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5008 u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u63 Z1571 63),Z5606,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2592,(R (R (R Z6749 u4 4) u68 68) u80 80),Z2592,Z2592⟩,Z3674⟩,⟨⟨Z774,(R Z5251 u100 100),Z774,Z774⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5748 u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R (R Z6827 u4 4) u52 52) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4424 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1109,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1109,Z1109⟩,⟨(R u56 Z2044 56),Z6224,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3195 126),(R Z7161 u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4933 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R Z5519 u93 93),Z1341,Z1341⟩,⟨Z2401,Z6588,Z2401,Z2401⟩,⟨Z3522,(R Z7762 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z623,Z5040,Z623,Z623⟩,⟨Z1637,Z5641,Z1637,Z1637⟩,⟨(R Z2635 u52 52),(R (R Z6765 u4 4) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3756⟩,⟨⟨(R u65 Z849 65),(R (R Z5281 u107 107) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z5817 u109 109),Z1894,Z1894⟩,⟨(R u56 Z2894 56),(R (R Z6849 u4 4) u68 68),(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4482 u100 100) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z5426 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6304 u80 80),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7274,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z387,(R Z4957 u107 107),Z387,Z387⟩,⟨Z1378,(R (R Z5552 u93 93) u107 107),Z1378,Z1378⟩,⟨Z2461,Z6708,Z2461,Z2461⟩,⟨Z3589,(R Z7851 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R Z675 u30 30),(R Z5206 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1689 65),(R (R Z5680 u100 100) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,(R (R (R Z6784 u4 4) u68 68) u80 80),Z2663,Z2663⟩,Z3801⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5316 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1936,(R Z5864 u117 117),Z1936,Z1936⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R (R Z6867 u4 4) u52 52) u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4226⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4539 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5449 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,Z6408,Z2210,Z2210⟩,⟨Z3380,(R Z7483 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z440,Z4985,Z440,Z440⟩,⟨Z1458,(R Z5579 u93 93),Z1458,Z1458⟩,⟨(R u57 Z2509 57),(R (R (R Z6733 u4 4) u68 68) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3635⟩,⟨⟨(R u7 Z716 7),(R Z5228 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1746 106),(R Z5720 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2743 u61 61),(R (R Z6802 u4 4) u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3858⟩,⟨⟨(R u20 Z971 20),(R (R Z5340 u90 90) u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1966,(R (R Z5984 u4 4) u68 68),Z1966,Z1966⟩,⟨(R u57 Z3020 57),Z6911,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4380 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,(R Z5368 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2012 71),(R Z6132 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3107,Z7016,Z3107,Z3107⟩⟩,⟨⟨Z298,(R Z4679 u117 117),Z298,Z298⟩,⟨(R u57 Z1239 57),Z5492,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2316 u61 61),Z6524,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3472,(R Z7725 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z550 12),(R Z5023 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5620 u107 107),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2602,(R (R Z6753 u4 4) u68 68),Z2602,Z2602⟩,Z3716⟩,⟨⟨Z811,(R Z5256 u100 100),Z811,Z811⟩,⟨Z1823,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1823,Z1823⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z6835 u4 4) u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4435 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z5399 u90 90) u117 117),Z1114,Z1114⟩,⟨Z2058,Z6244,Z2058,Z2058⟩,⟨(R u126 Z3203 126),Z7185,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4939 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),(R (R Z5525 u93 93) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 Z2413 63),Z6632,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3531,Z7791,Z3531,Z3531⟩⟩,⟨⟨(R Z647 u109 109),Z5049,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1650,(R (R Z5655 u100 100) u109 109),Z1650,Z1650⟩,⟨Z2643,(R (R (R Z6769 u4 4) u28 28) u68 68),Z2643,Z2643⟩,Z3762⟩,⟨⟨(R u65 Z856 65),(R (R Z5288 u109 109) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u109 109),(R (R Z5824 u109 109) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R (R Z6854 u4 4) u52 52) u68 68),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4493 u100 100),Z88,Z88⟩,⟨(R u7 Z1141 7),(R Z5434 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u106 Z2177 106),(R Z6328 u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3324,(R (R Z7297 u28 28) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z401 1),(R Z4966 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1386,(R (R Z5557 u93 93) u107 107),Z1386,Z1386⟩,⟨(R Z2475 u64 64),(R (R Z6715 u4 4) u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3595⟩,⟨⟨Z686,Z5211,Z686,Z686⟩,⟨(R u65 Z1698 65),(R (R Z5685 u100 100) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R (R Z6788 u4 4) u68 68) u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3808⟩,⟨⟨(R Z915 u90 90),(R Z5321 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1945,Z5906,Z1945,Z1945⟩,⟨(R u121 Z2957 121),(R (R (R Z6872 u4 4) u52 52) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨⟨Z267,(R Z4594 u107 107),Z267,Z267⟩,⟨Z1182,(R Z5456 u109 109),Z1182,Z1182⟩,⟨Z2248,Z6432,Z2248,Z2248⟩,⟨Z3386,(R Z7512 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4993 u100 100) u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5590 u100 100) u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R (R Z6737 u4 4) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩,⟨⟨(R u7 Z723 7),(R Z5235 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 Z1758 106),(R Z5726 u109 109),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 Z2777 62),(R (R (R Z6808 u4 4) u28 28) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3862⟩,⟨⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R Z5345 u90 90),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨(R Z1974 u110 110),(R (R Z6000 u4 4) u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6926,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4403 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1098 u30 30),(R (R Z5383 u90 90) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2019 71),Z6180,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3117,Z7026,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z319 71),(R Z4715 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R (R Z5509 u93 93) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2321 u61 61),(R Z6548 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3505,(R Z7738 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),(R Z5029 u109 109),(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5626 u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2610 u122 122),(R (R Z6757 u4 4) u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3733⟩,⟨⟨(R u1 Z825 1),Z5262,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1844 u4 4) u52 52),(R (R Z5798 u107 107) u117 117),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z6840 u4 4) u28 28) u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4440 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1121,(R (R Z5408 u90 90) u117 117),Z1121,Z1121⟩,⟨(R (R Z2079 u100 100) u120 120),Z6260,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u63 Z3230 63),Z7241,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4944 u90 90) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1369,(R (R Z5530 u93 93) u100 100),Z1369,Z1369⟩,⟨(R (R Z2449 u107 107) u109 109),Z6664,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3566,(R Z7825 u52 52),Z3566,Z3566⟩⟩,⟨⟨Z652,(R Z5195 u90 90),Z652,Z652⟩,⟨(R Z1656 u80 80),(R (R Z5659 u100 100) u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2647,(R (R Z6774 u4 4) u68 68),Z2647,Z2647⟩,Z3776⟩,⟨⟨Z873,Z5296,Z873,Z873⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5833 u109 109) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2936 57),(R (R Z6859 u4 4) u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4203⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4499 u100 100) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),Z5438,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6356,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3335,Z7379,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z418 65),(R Z4972 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R (R Z5564 u93 93) u109 109),Z1391,Z1391⟩,⟨Z2485,(R (R Z6720 u4 4) u68 68),Z2485,Z2485⟩,Z3613⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5216,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u65 Z1704 65),(R Z5691 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z6792 u4 4) u68 68) u80 80),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3827⟩,⟨⟨Z943,(R (R (R Z5328 u90 90) u93 93) u100 100),Z943,Z943⟩,⟨Z1950,(R (R Z5957 u4 4) u68 68),Z1950,Z1950⟩,⟨(R u121 Z2961 121),(R (R Z6878 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4265 u90 90) u100 100)⟩⟩,⟨⟨⟨Z271,(R Z4604 u107 107),Z271,Z271⟩,⟨(R u56 Z1197 56),(R (R Z5473 u107 107) u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u12 Z2252 12),(R Z6456 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3433,(R Z7520 u52 52),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z496 12),(R Z4997 u100 100),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u126 Z1542 126),(R (R Z5594 u100 100) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,(R (R Z6741 u4 4) u68 68),Z2560,Z2560⟩,Z3658⟩,⟨⟨(R u71 Z746 71),Z5240,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,Z5732,Z1773,Z1773⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6814 u4 4) u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3868⟩,⟨⟨Z1032,(R (R Z5352 u90 90) u100 100),Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R (R Z6013 u4 4) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),Z6950,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4408 u93 93) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,(R (R Z5388 u90 90) u107 107),Z1103,Z1103⟩,⟨Z2030,(R Z6196 u28 28),Z2030,Z2030⟩,⟨(R Z3121 u122 122),(R (R Z7072 u28 28) u80 80),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4928 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5514 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),(R Z6568 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3512,(R Z7751 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z609,(R Z5034 u109 109),Z609,Z609⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5632,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2629,(R (R Z6761 u4 4) u68 68),Z2629,Z2629⟩,Z3739⟩,⟨⟨(R u65 Z840 65),(R (R Z5277 u107 107) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R Z5805 u107 107),Z1879,Z1879⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z6844 u4 4) u28 28) u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4477 u100 100) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1126,(R (R Z5419 u93 93) u100 100),Z1126,Z1126⟩,⟨Z2083,Z6284,Z2083,Z2083⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7253 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4950 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1374,(R Z5537 u93 93),Z1374,Z1374⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6681 u52 52),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3572,Z7837,Z3572,Z3572⟩⟩,⟨⟨Z659,(R (R Z5200 u90 90) u109 109),Z659,Z659⟩,⟨(R u1 Z1666 1),(R (R Z5674 u100 100) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,(R (R (R Z6779 u4 4) u68 68) u80 80),Z2659,Z2659⟩,Z3784⟩,⟨⟨(R u20 Z879 20),Z5305,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1928,Z5845,Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R (R Z6863 u4 4) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4210⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4523 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5445 u100 100) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,Z6384,Z2198,Z2198⟩,⟨Z3372,(R (R Z7450 u28 28) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),(R Z4979 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5570 u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2503 u80 80) u110 110),(R (R Z6728 u4 4) u68 68),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3617⟩,⟨⟨(R u7 Z707 7),(R (R Z5223 u93 93) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,(R (R Z5703 u100 100) u117 117),Z1724,Z1724⟩,⟨Z2735,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2735,Z2735⟩,Z3832⟩,⟨⟨(R Z966 u84 84),(R (R Z5333 u90 90) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1956,(R (R Z5968 u4 4) u68 68),Z1956,Z1956⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z6883 u4 4) u52 52) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨Z290,(R Z4624 u109 109),Z290,Z290⟩,⟨Z1210,(R (R Z5477 u107 107) u117 117),Z1210,Z1210⟩,⟨(R u12 Z2262 12),Z6476,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3446,(R Z7564 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z503 12),(R Z5004 u109 109),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u63 Z1557 63),Z5601,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2585,(R (R Z6745 u4 4) u68 68),Z2585,Z2585⟩,Z3666⟩,⟨⟨(R Z754 u80 80),Z5245,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1791,(R Z5739 u117 117),Z1791,Z1791⟩,⟨(R u62 Z2792 62),(R (R (R Z6819 u4 4) u28 28) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3876⟩,⟨⟨Z1049,(R (R Z5357 u90 90) u100 100),Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R (R (R Z6024 u4 4) u52 52) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z6976,Z3071,Z3071⟩,(R Z4353 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4375 u93 93) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R (R Z5365 u90 90) u109 109),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6080,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3104,(R Z6997 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z295,Z4655,Z295,Z295⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5484 u109 109) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2306,Z6508,Z2306,Z2306⟩,⟨Z3469,(R (R Z7695 u28 28) u52 52),Z3469,Z3469⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5010,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1574,(R (R Z5617 u107 107) u109 109),Z1574,Z1574⟩,⟨Z2596,(R (R Z6750 u4 4) u68 68),Z2596,Z2596⟩,Z3675⟩,⟨⟨(R u12 Z775 12),(R Z5252 u100 100),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1817 u107 107),(R (R Z5789 u107 107) u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2825,(R (R (R Z6829 u4 4) u28 28) u68 68),Z2825,Z2825⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4426,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1110,(R (R Z5395 u90 90) u109 109),Z1110,Z1110⟩,⟨(R u56 Z2047 56),Z6232,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3197 126),(R Z7170 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4935,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1355,(R (R Z5521 u93 93) u100 100),Z1355,Z1355⟩,⟨Z2402,Z6589,Z2402,Z2402⟩,⟨Z3524,(R (R Z7764 u28 28) u52 52),Z3524,Z3524⟩⟩,⟨⟨Z625,(R Z5043 u117 117),Z625,Z625⟩,⟨Z1639,Z5645,Z1639,Z1639⟩,⟨(R Z2638 u52 52),(R (R Z6766 u4 4) u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3758⟩,⟨⟨(R u65 Z851 65),(R Z5283 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,(R Z5818 u109 109),Z1895,Z1895⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z6850 u4 4) u68 68),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,(R Z4105 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4483 u100 100) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u106 Z2164 106),(R Z6308 u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3319,Z7284,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z389 1),(R Z4958 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,(R (R Z5553 u93 93) u107 107),Z1379,Z1379⟩,⟨Z2463,(R Z6712 u52 52),Z2463,Z2463⟩,Z3591⟩,⟨⟨(R Z676 u30 30),(R Z5208 u93 93),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1692 65),(R (R Z5681 u100 100) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2664,(R (R (R Z6785 u4 4) u68 68) u80 80),Z2664,Z2664⟩,Z3803⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5318 u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1937,(R (R Z5874 u4 4) u68 68),Z1937,Z1937⟩,⟨(R u121 Z2954 121),(R (R Z6868 u4 4) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4227⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4545,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5450 u100 100) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,Z6416,Z2212,Z2212⟩,⟨Z3382,(R (R Z7484 u52 52) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z443 12),Z4986,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1459,(R (R Z5582 u93 93) u117 117),Z1459,Z1459⟩,⟨(R u57 Z2512 57),(R (R Z6734 u4 4) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3641⟩,⟨⟨(R u7 Z719 7),(R Z5229 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 Z1755 106),(R (R Z5721 u107 107) u117 117),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2744 u61 61),(R (R (R Z6804 u4 4) u52 52) u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3859⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5341 u90 90),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1969,(R (R Z5988 u4 4) u68 68),Z1969,Z1969⟩,⟨(R u57 Z3021 57),Z6920,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4297 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4387 u93 93) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1083,(R (R Z5369 u90 90) u117 117),Z1083,Z1083⟩,⟨(R u71 Z2013 71),Z6136,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3114,Z7018,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z308 7),Z4686,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1242 57),(R Z5495 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2318 u61 61),Z6529,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3473,Z7727,Z3473,Z3473⟩⟩,⟨⟨(R u12 Z553 12),(R Z5024 u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5621 u107 107) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2605,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2605,Z2605⟩,Z3718⟩,⟨⟨(R u1 Z814 1),(R Z5259 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,(R (R Z5794 u107 107) u109 109),Z1829,Z1829⟩,⟨(R u63 Z2836 63),(R (R Z6836 u4 4) u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4436 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1115,(R Z5401 u90 90),Z1115,Z1115⟩,⟨Z2071,Z6248,Z2071,Z2071⟩,⟨(R u126 Z3208 126),(R (R Z7192 u28 28) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4940 u90 90) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),(R (R Z5526 u93 93) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 Z2417 63),Z6636,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3534,Z7818,Z3534,Z3534⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5052 u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1653 u80 80),(R Z5656 u100 100),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2644,(R (R Z6770 u4 4) u68 68),Z2644,Z2644⟩,Z3763⟩,⟨⟨Z859,(R Z5290 u109 109),Z859,Z859⟩,⟨(R Z1920 u117 117),(R Z5826 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R Z6856 u4 4) u68 68),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4494 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5435 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6329 u80 80),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3325,(R Z7353 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4967 u93 93) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1388,(R (R Z5559 u93 93) u109 109),Z1388,Z1388⟩,⟨(R Z2477 u64 64),(R (R (R Z6716 u4 4) u68 68) u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3596⟩,⟨⟨Z695,(R Z5213 u107 107),Z695,Z695⟩,⟨(R u65 Z1700 65),(R Z5687 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z6789 u4 4) u68 68) u80 80),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3809⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5323 u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1946,Z5910,Z1946,Z1946⟩,⟨(R u121 Z2958 121),(R (R Z6874 u4 4) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨Z268,(R Z4595 u107 107),Z268,Z268⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5457,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u12 Z2249 12),Z6445,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3388,Z7513,Z3388,Z3388⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4994 u100 100) u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5591 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3653⟩,⟨⟨(R u7 Z725 7),Z5236,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1761 u100 100),(R Z5727 u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u62 Z2780 62),(R (R Z6810 u4 4) u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3863⟩,⟨⟨Z1023,(R Z5346 u90 90),Z1023,Z1023⟩,⟨(R Z1975 u110 110),(R (R Z6004 u4 4) u68 68),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6929,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4405 u93 93) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1100 u30 30),(R (R Z5384 u90 90) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2021 71),Z6184,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3118 u122 122),Z7031,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4921 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R Z5510 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2351 62),(R Z6552 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3508,(R Z7740 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R (R u12 (R Z571 u4 4) 12) u28 28),(R Z5030 u109 109),(R (R u12 (R Z571 u4 4) 12) u28 28),(R (R u12 (R Z571 u4 4) 12) u28 28)⟩,⟨Z1606,(R Z5627 u109 109),Z1606,Z1606⟩,⟨(R Z2611 u122 122),(R (R Z6758 u4 4) u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3735⟩,⟨⟨(R u1 Z827 1),Z5263,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,(R Z5800 u107 107),Z1871,Z1871⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R (R Z6841 u4 4) u28 28) u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4443,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1123,(R Z5410 u90 90),Z1123,Z1123⟩,⟨(R Z2080 u120 120),Z6268,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 Z3231 63),Z7245,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4945 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1370,(R (R Z5534 u93 93) u109 109),Z1370,Z1370⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6672,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3568,(R Z7830 u52 52),Z3568,Z3568⟩⟩,⟨⟨Z653,(R (R Z5196 u90 90) u100 100),Z653,Z653⟩,⟨(R Z1657 u80 80),(R Z5661 u100 100),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2648,(R (R Z6775 u4 4) u68 68),Z2648,Z2648⟩,Z3778⟩,⟨⟨(R u20 Z875 20),(R Z5299 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1924,(R Z5839 u117 117),Z1924,Z1924⟩,⟨(R u57 Z2937 57),(R (R Z6860 u4 4) u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z4204⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4500 u100 100) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5439 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6360,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3337,(R (R Z7409 u52 52) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),(R Z4973 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R Z5566 u93 93),Z1392,Z1392⟩,⟨Z2497,(R (R (R Z6721 u4 4) u28 28) u68 68),Z2497,Z2497⟩,Z3614⟩,⟨⟨(R Z703 u110 110),(R Z5218 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1706,(R (R Z5694 u100 100) u117 117),Z1706,Z1706⟩,⟨Z2722,(R (R Z6793 u4 4) u68 68),Z2722,Z2722⟩,Z3828⟩,⟨⟨Z958,(R (R Z5329 u90 90) u93 93),Z958,Z958⟩,⟨Z1951,(R (R Z5960 u4 4) u68 68),Z1951,Z1951⟩,⟨(R u121 Z2962 121),(R (R (R Z6879 u4 4) u52 52) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨Z287,(R (R Z4607 u107 107) u117 117),Z287,Z287⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5474 u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2259,Z6460,Z2259,Z2259⟩,⟨Z3434,Z7521,Z3434,Z3434⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4998 u100 100) u117 117),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u126 Z1546 126),(R Z5596 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2581 u52 52),(R (R Z6742 u4 4) u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3661⟩,⟨⟨(R u71 Z748 71),Z5241,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1779,Z5733,Z1779,Z1779⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6815 u4 4) u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3873⟩,⟨⟨Z1044,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R (R Z6016 u4 4) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),Z6954,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4415 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,(R (R Z5390 u90 90) u109 109),Z1105,Z1105⟩,⟨(R u56 Z2036 56),Z6200,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z3123 u122 122),(R Z7133 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4929 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5515 u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2364 62),Z6576,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3515,(R (R Z7752 u28 28) u52 52),Z3515,Z3515⟩⟩,⟨⟨Z615,Z5036,Z615,Z615⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5633,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R (R (R Z6762 u4 4) u52 52) u68 68),Z2632,Z2632⟩,Z3741⟩,⟨⟨(R u65 Z843 65),(R Z5278 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,(R (R Z5807 u107 107) u117 117),Z1885,Z1885⟩,⟨(R u56 Z2881 56),(R (R (R Z6845 u4 4) u28 28) u68 68),(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4478 u100 100) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,(R (R Z5422 u93 93) u107 107),Z1127,Z1127⟩,⟨(R u57 Z2095 57),Z6292,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3302 126),(R Z7254 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4953,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1375,(R (R Z5538 u93 93) u117 117),Z1375,Z1375⟩,⟨Z2454,Z6685,Z2454,Z2454⟩,⟨Z3574,Z7843,Z3574,Z3574⟩⟩,⟨⟨Z661,(R Z5201 u90 90),Z661,Z661⟩,⟨(R u1 Z1672 1),(R (R Z5675 u100 100) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2660,(R (R (R Z6780 u4 4) u68 68) u80 80),Z2660,Z2660⟩,Z3786⟩,⟨⟨Z882,(R Z5308 u117 117),Z882,Z882⟩,⟨Z1929,(R Z5848 u117 117),Z1929,Z1929⟩,⟨(R u57 Z2945 57),(R (R Z6864 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4524 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5446 u100 100) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2204,Z6392,Z2204,Z2204⟩,⟨Z3373,(R (R Z7472 u52 52) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),(R Z4982 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5573 u93 93) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R (R Z6729 u4 4) u52 52) u68 68),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3618⟩,⟨⟨(R u7 Z710 7),(R Z5224 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1734 u42 42),(R (R Z5717 u107 107) u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2738,(R (R Z6798 u4 4) u68 68),Z2738,Z2738⟩,Z3833⟩,⟨⟨(R Z967 u84 84),(R (R Z5334 u90 90) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,(R (R (R Z5972 u4 4) u68 68) u80 80),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨Z291,(R Z4627 u109 109),Z291,Z291⟩,⟨Z1222,(R Z5479 u107 107),Z1222,Z1222⟩,⟨(R u106 Z2280 106),Z6484,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3447,(R Z7566 u52 52),Z3447,Z3447⟩⟩,⟨⟨Z519,Z5005,Z519,Z519⟩,⟨(R u63 Z1560 63),Z5602,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2586 u52 52),(R (R (R Z6746 u4 4) u52 52) u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3670⟩,⟨⟨(R u12 Z764 12),(R Z5247 u100 100),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5741,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 Z2815 126),(R (R Z6822 u4 4) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3877⟩,⟨⟨(R Z1072 u117 117),(R (R Z5358 u90 90) u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R (R Z6028 u4 4) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6979,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4354 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4376 u93 93) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R Z5366 u90 90),Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z6108,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3105,(R Z7000 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z296,(R Z4659 u117 117),Z296,Z296⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5486 u109 109),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2310,Z6512,Z2310,Z2310⟩,⟨Z3470,(R Z7703 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5021 u107 107) u109 109),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1584,(R Z5618 u107 107),Z1584,Z1584⟩,⟨Z2598,(R (R Z6751 u4 4) u68 68),Z2598,Z2598⟩,Z3689⟩,⟨⟨(R u12 Z777 12),(R Z5253 u100 100),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1819,(R (R Z5790 u107 107) u109 109),Z1819,Z1819⟩,⟨(R u56 Z2826 56),(R (R Z6831 u4 4) u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4427,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1112,(R Z5397 u90 90),Z1112,Z1112⟩,⟨(R u56 Z2049 56),(R Z6236 u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3199 126),(R Z7178 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4937 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1358,Z1358⟩,⟨(R u63 Z2404 63),Z6592,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3527,(R Z7767 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z626,Z5045,Z626,Z626⟩,⟨Z1641,(R Z5648 u117 117),Z1641,Z1641⟩,⟨Z2640,(R (R Z6767 u4 4) u68 68),Z2640,Z2640⟩,Z3759⟩,⟨⟨(R u65 Z853 65),(R Z5285 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R (R Z5819 u109 109) u117 117),Z1897,Z1897⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z6851 u4 4) u68 68),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4486 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R Z5429 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 Z2166 106),(R (R Z6312 u28 28) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3320,Z7287,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z392 1),Z4959,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1381,(R (R Z5554 u93 93) u107 107),Z1381,Z1381⟩,⟨Z2469,(R (R Z6713 u4 4) u68 68),Z2469,Z2469⟩,Z3593⟩,⟨⟨Z683,Z5209,Z683,Z683⟩,⟨(R u65 Z1694 65),(R (R Z5682 u100 100) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R (R (R Z6786 u4 4) u68 68) u80 80),Z2665,Z2665⟩,Z3805⟩,⟨⟨(R Z913 u84 84),(R (R Z5319 u90 90) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1939,Z5878,Z1939,Z1939⟩,⟨(R u121 Z2955 121),(R (R Z6869 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4548,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5452 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,Z6424,Z2242,Z2242⟩,⟨Z3384,(R (R Z7486 u52 52) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z451 12),(R Z4987 u117 117),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨Z1461,(R Z5587 u100 100),Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R (R Z6735 u4 4) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩,⟨⟨(R u7 Z720 7),(R (R Z5231 u93 93) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u106 Z1756 106),(R Z5723 u107 107),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2772,(R (R Z6806 u4 4) u68 68),Z2772,Z2772⟩,Z3860⟩,⟨⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R Z5343 u90 90) u107 107),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,⟨(R Z1971 u110 110),(R (R (R Z5992 u4 4) u28 28) u68 68),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3022 57),(R Z6922 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4298 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4391 u93 93) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,(R Z5371 u90 90),Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z6172,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3115,Z7024,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z317 7),(R Z4695 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1244 57),(R Z5499 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2319 u61 61),Z6532,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3500,(R Z7735 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5025 u107 107) u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5623 u107 107),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2607 u122 122),(R (R Z6755 u4 4) u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3719⟩,⟨⟨(R u1 Z817 1),(R Z5260 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1839 u52 52),(R Z5796 u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u63 Z2839 63),(R (R (R Z6837 u4 4) u52 52) u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4437 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1118,(R (R Z5404 u90 90) u117 117),Z1118,Z1118⟩,⟨(R (R Z2077 u100 100) u120 120),Z6252,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7213 u52 52),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4941 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1365 u28 28),(R (R Z5527 u93 93) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2418 63),Z6652,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3563,Z7820,Z3563,Z3563⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5193 u90 90),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1654,(R Z5657 u100 100),Z1654,Z1654⟩,⟨Z2645,(R (R Z6772 u4 4) u68 68),Z2645,Z2645⟩,Z3764⟩,⟨⟨Z864,Z5292,Z864,Z864⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5828 u109 109) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2933 57),(R (R Z6857 u4 4) u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4495 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z5436,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6340 u80 80),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3326,(R Z7358 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z404 1),(R Z4968 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1389,(R (R Z5560 u93 93) u109 109),Z1389,Z1389⟩,⟨(R Z2478 u64 64),(R (R Z6717 u4 4) u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3610⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5214 u109 109),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1701 65),(R Z5688 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2716 u84 84) u100 100),(R (R (R Z6790 u4 4) u68 68) u80 80),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3823⟩,⟨⟨Z917,(R Z5325 u90 90),Z917,Z917⟩,⟨Z1948,Z5918,Z1948,Z1948⟩,⟨(R u121 Z2959 121),(R (R Z6875 u4 4) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨Z269,(R Z4598 u107 107),Z269,Z269⟩,⟨(R u20 Z1193 20),(R Z5460 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2250,Z6448,Z2250,Z2250⟩,⟨Z3390,Z7515,Z3390,Z3390⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4995 u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5592 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R (R Z6739 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3654⟩,⟨⟨(R u71 Z742 71),(R Z5238 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R (R Z5728 u109 109) u117 117),Z1765,Z1765⟩,⟨(R u62 Z2781 62),(R (R Z6811 u4 4) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3864⟩,⟨⟨Z1024,(R (R Z5348 u90 90) u117 117),Z1024,Z1024⟩,⟨(R Z1976 u110 110),(R (R Z6008 u4 4) u68 68),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3032 57),Z6931,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4315 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4406 u93 93) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1101 u30 30),(R (R Z5385 u90 90) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2022 71),Z6188,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3119 u122 122),(R Z7043 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4925 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R (R Z5512 u93 93) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2356 62),(R Z6560 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3509,(R Z7747 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),(R Z5031 u109 109),(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,⟨Z1614,(R (R Z5628 u109 109) u117 117),Z1614,Z1614⟩,⟨(R Z2612 u122 122),(R (R Z6759 u4 4) u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3737⟩,⟨⟨(R u1 Z828 1),(R Z5264 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1873,(R Z5802 u107 107),Z1873,Z1873⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z6842 u4 4) u28 28) u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4451,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1124,(R (R Z5413 u90 90) u117 117),Z1124,Z1124⟩,⟨(R (R Z2081 u100 100) u120 120),Z6272,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7248 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4946 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,(R Z5535 u93 93),Z1372,Z1372⟩,⟨(R (R Z2451 u109 109) u127 127),Z6677,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3569,(R Z7832 u52 52),Z3569,Z3569⟩⟩,⟨⟨Z654,(R Z5197 u90 90),Z654,Z654⟩,⟨(R Z1658 u80 80),(R (R (R Z5672 u100 100) u107 107) u109 109),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2649,(R (R Z6776 u4 4) u68 68),Z2649,Z2649⟩,Z3780⟩,⟨⟨(R u20 Z877 20),Z5301,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1925,Z5841,Z1925,Z1925⟩,⟨(R u57 Z2939 57),(R (R (R Z6861 u4 4) u52 52) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4205 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4506 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),Z5441,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,(R Z6364 u28 28),Z2194,Z2194⟩,⟨Z3339,(R (R Z7446 u28 28) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4975 u93 93) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R Z5567 u93 93),Z1393,Z1393⟩,⟨(R Z2501 u110 110),(R (R Z6724 u4 4) u68 68),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3615⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z5220,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1712,(R Z5696 u100 100),Z1712,Z1712⟩,⟨Z2729,(R (R Z6794 u4 4) u68 68),Z2729,Z2729⟩,Z3829⟩,⟨⟨Z961,(R (R (R Z5331 u90 90) u93 93) u107 107),Z961,Z961⟩,⟨Z1953,(R (R Z5961 u4 4) u68 68),Z1953,Z1953⟩,⟨(R u121 Z2963 121),(R (R Z6880 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4267 u90 90) u100 100)⟩⟩,⟨⟨⟨Z288,(R Z4614 u107 107),Z288,Z288⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5475 u107 107),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u12 Z2260 12),Z6468,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3437,(R Z7526 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z499 12),(R Z5000 u100 100),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5599 u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2582 u52 52),(R (R Z6743 u4 4) u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3663⟩,⟨⟨(R u71 Z749 71),Z5242,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R Z5734 u117 117),Z1788,Z1788⟩,⟨(R u62 Z2789 62),(R (R (R Z6816 u4 4) u52 52) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3874⟩,⟨⟨Z1046,(R (R (R Z5355 u90 90) u100 100) u109 109),Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R (R Z6020 u4 4) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),Z6973,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4324 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4416 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1106,(R (R Z5391 u90 90) u109 109),Z1106,Z1106⟩,⟨Z2041,Z6212,Z2041,Z2041⟩,⟨(R u62 Z3191 62),(R Z7134 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4930,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1312 u28 28),(R Z5516 u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2368 62),Z6580,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3519,(R Z7753 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z620,Z5037,Z620,Z620⟩,⟨Z1633,(R Z5634 u117 117),Z1633,Z1633⟩,⟨Z2633,(R (R Z6763 u4 4) u68 68),Z2633,Z2633⟩,Z3742⟩,⟨⟨(R u65 Z845 65),(R Z5279 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,(R Z5809 u107 107),Z1888,Z1888⟩,⟨(R u56 Z2882 56),(R (R (R (R Z6846 u4 4) u28 28) u52 52) u68 68),(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4479 u100 100) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,(R (R Z5423 u93 93) u109 109),Z1128,Z1128⟩,⟨(R u57 Z2097 57),(R Z6296 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3303 126),(R Z7256 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4954 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1376,(R Z5540 u93 93),Z1376,Z1376⟩,⟨Z2456,Z6692,Z2456,Z2456⟩,⟨Z3575,(R Z7848 u52 52),Z3575,Z3575⟩⟩,⟨⟨Z663,(R Z5202 u90 90),Z663,Z663⟩,⟨(R u1 Z1674 1),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2661,(R (R (R Z6782 u4 4) u68 68) u80 80),Z2661,Z2661⟩,Z3787⟩,⟨⟨Z897,(R Z5314 u90 90),Z897,Z897⟩,⟨Z1933,Z5855,Z1933,Z1933⟩,⟨(R u57 Z2946 57),(R (R Z6865 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4528,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5447 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,Z6400,Z2207,Z2207⟩,⟨Z3376,(R Z7475 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z430 65),(R Z4983 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5575 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2506 u80 80) u110 110),(R (R Z6731 u4 4) u68 68),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3619⟩,⟨⟨(R u7 Z713 7),(R (R Z5226 u93 93) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u106 Z1743 106),(R Z5718 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2740 u61 61),(R (R Z6799 u4 4) u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3835⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1962,(R (R Z5976 u4 4) u68 68),Z1962,Z1962⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6905,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4283 u90 90) u109 109)⟩⟩,⟨⟨⟨Z292,(R Z4631 u109 109),Z292,Z292⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5481 u109 109),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6492,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3449,Z7634,Z3449,Z3449⟩⟩,⟨⟨(R Z540 u76 76),Z5006,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u63 Z1566 63),Z5603,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2589,(R (R Z6747 u4 4) u68 68),Z2589,Z2589⟩,Z3671⟩,⟨⟨(R u12 Z770 12),(R (R Z5249 u100 100) u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1814 u100 100),(R Z5743 u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2816 126),(R (R Z6823 u4 4) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3878⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5359 u90 90) u100 100) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),Z6048,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6981,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4355 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4379 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1079,(R Z5367 u90 90),Z1079,Z1079⟩,⟨(R u71 Z2010 71),Z6124,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3106,Z7003,Z3106,Z3106⟩⟩,⟨⟨Z297,Z4666,Z297,Z297⟩,⟨Z1235,(R Z5490 u117 117),Z1235,Z1235⟩,⟨Z2313,Z6516,Z2313,Z2313⟩,⟨Z3471,Z7715,Z3471,Z3471⟩⟩,⟨⟨(R u12 Z547 12),(R Z5022 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1585,(R Z5619 u107 107),Z1585,Z1585⟩,⟨Z2599,(R (R Z6752 u4 4) u68 68),Z2599,Z2599⟩,Z3696⟩,⟨⟨Z782,(R (R Z5254 u100 100) u117 117),Z782,Z782⟩,⟨Z1820,(R (R Z5791 u107 107) u109 109),Z1820,Z1820⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z6832 u4 4) u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4434 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,(R Z5398 u90 90),Z1113,Z1113⟩,⟨Z2052,Z6240,Z2052,Z2052⟩,⟨(R u126 Z3201 126),Z7179,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4938 u90 90) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1361,(R (R (R Z5524 u93 93) u100 100) u109 109),Z1361,Z1361⟩,⟨(R u63 Z2407 63),Z6600,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3528,(R (R Z7768 u28 28) u52 52),Z3528,Z3528⟩⟩,⟨⟨(R Z646 u93 93),(R Z5047 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1643,(R (R Z5654 u100 100) u107 107),Z1643,Z1643⟩,⟨Z2642,(R (R Z6768 u4 4) u68 68),Z2642,Z2642⟩,Z3760⟩,⟨⟨(R u65 Z854 65),(R Z5286 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,(R Z5821 u109 109),Z1898,Z1898⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R Z6852 u4 4) u68 68),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z4113⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4490 u100 100),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u7 Z1139 7),(R Z5431 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 Z2171 106),(R Z6316 u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3321,Z7291,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),(R Z4962 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1384,Z1384⟩,⟨Z2472,(R (R Z6714 u4 4) u68 68),Z2472,Z2472⟩,Z3594⟩,⟨⟨Z684,(R Z5210 u100 100),Z684,Z684⟩,⟨(R u65 Z1695 65),(R (R (R Z5683 u100 100) u109 109) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2694,(R (R (R Z6787 u4 4) u68 68) u80 80),Z2694,Z2694⟩,Z3806⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5320 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1942,Z5898,Z1942,Z1942⟩,⟨(R u121 Z2956 121),(R (R Z6871 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z4590 u107 107) u109 109),Z247,Z247⟩,⟨(R u71 Z1175 71),(R Z5455 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2247,Z6428,Z2247,Z2247⟩,⟨Z3385,Z7503,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z452 12),(R Z4991 u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5589 u100 100) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R (R Z6736 u4 4) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3645⟩,⟨⟨(R u7 Z722 7),(R Z5233 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R Z5725 u109 109),Z1757,Z1757⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z6807 u4 4) u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3861⟩,⟨⟨(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R Z5344 u90 90) u109 109),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52)⟩,⟨(R Z1972 u110 110),(R (R Z5996 u4 4) u68 68),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6923,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4396 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1097 u30 30),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2018 71),(R Z6176 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3116,(R Z7025 u52 52),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z318 71),Z4703,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1245 57),(R Z5504 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2320 u61 61),(R Z6536 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3501,(R Z7736 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5027 u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1604 u127 127),(R Z5625 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2608 u122 122),(R (R Z6756 u4 4) u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3722⟩,⟨⟨(R u1 Z823 1),Z5261,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z5797 u107 107),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z6839 u4 4) u28 28) u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4439 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1119,(R Z5406 u90 90),Z1119,Z1119⟩,⟨(R Z2078 u100 100),(R Z6256 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u63 Z3229 63),(R Z7225 u52 52),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4943 u90 90) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1368,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1368,Z1368⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6656,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3564,Z7824,Z3564,Z3564⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5194 u90 90) u93 93),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1655 u80 80),(R Z5658 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2646,(R (R Z6773 u4 4) u68 68),Z2646,Z2646⟩,Z3775⟩,⟨⟨(R u20 Z866 20),(R Z5294 u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5830 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2935 57),(R (R Z6858 u4 4) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4497 u100 100) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z5437,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6348 u80 80),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3333,Z7367,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4971 u93 93) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1390,Z1390⟩,⟨(R Z2480 u64 64),(R (R Z6719 u4 4) u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3611⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5215,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z5689 u100 100) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R (R Z6791 u4 4) u52 52) u68 68) u80 80),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3826⟩,⟨⟨(R u20 Z926 20),(R (R Z5327 u90 90) u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1949,(R (R Z5956 u4 4) u68 68),Z1949,Z1949⟩,⟨(R u121 Z2960 121),(R (R (R Z6876 u4 4) u52 52) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4264 u90 90)⟩⟩,⟨⟨⟨Z270,(R Z4603 u107 107),Z270,Z270⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5462,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u12 Z2251 12),Z6452,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3425,Z7518,Z3425,Z3425⟩⟩,⟨⟨Z493,(R Z4996 u100 100),Z493,Z493⟩,⟨(R u126 Z1541 126),(R Z5593 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),(R (R Z6740 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3656⟩,⟨⟨(R u71 Z745 71),(R Z5239 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1770,(R Z5730 u109 109),Z1770,Z1770⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z6813 u4 4) u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3866⟩,⟨⟨Z1025,(R Z5350 u90 90),Z1025,Z1025⟩,⟨Z1977,(R (R Z6012 u4 4) u68 68),Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R (R Z6936 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4407 u93 93) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2023 71),Z6192,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3120 u122 122),(R Z7058 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z4926,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5513 u93 93) u109 109),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2358 62),(R Z6565 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3510,(R Z7750 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z599,(R (R Z5032 u109 109) u117 117),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5630 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R (R Z6760 u4 4) u68 68),Z2613,Z2613⟩,Z3738⟩,⟨⟨(R u1 Z830 1),Z5266,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1876,(R (R Z5803 u107 107) u117 117),Z1876,Z1876⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R (R Z6843 u4 4) u28 28) u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4073 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4455 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1125,(R Z5418 u93 93),Z1125,Z1125⟩,⟨(R (R Z2082 u100 100) u120 120),Z6276,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7252 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4948 u90 90) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,(R Z5536 u93 93),Z1373,Z1373⟩,⟨(R (R Z2452 u107 107) u127 127),Z6680,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3570,Z7834,Z3570,Z3570⟩⟩,⟨⟨Z657,(R (R Z5199 u90 90) u107 107),Z657,Z657⟩,⟨(R u1 Z1663 1),(R (R Z5673 u100 100) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2655,(R (R (R Z6777 u4 4) u52 52) u68 68),Z2655,Z2655⟩,Z3783⟩,⟨⟨(R u20 Z878 20),(R Z5303 u117 117),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1926,(R Z5843 u117 117),Z1926,Z1926⟩,⟨(R u57 Z2940 57),(R (R Z6862 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4518 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5443 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,Z6380,Z2196,Z2196⟩,⟨Z3341,(R (R Z7449 u28 28) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z424 65),(R Z4977 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,(R (R Z5568 u93 93) u117 117),Z1427,Z1427⟩,⟨(R (R Z2502 u80 80) u110 110),(R (R Z6725 u4 4) u68 68),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3616⟩,⟨⟨Z705,(R Z5222 u93 93),Z705,Z705⟩,⟨Z1715,(R (R Z5698 u100 100) u117 117),Z1715,Z1715⟩,⟨Z2731,(R (R Z6795 u4 4) u68 68),Z2731,Z2731⟩,Z3830⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5332 u90 90) u93 93) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1954,(R (R Z5964 u4 4) u68 68),Z1954,Z1954⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R (R Z6881 u4 4) u52 52) u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨Z289,(R Z4623 u109 109),Z289,Z289⟩,⟨(R u56 Z1202 56),(R Z5476 u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u12 Z2261 12),Z6472,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3443,(R Z7528 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z500 12),(R Z5003 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1553,(R Z5600 u109 109),Z1553,Z1553⟩,⟨(R Z2584 u52 52),(R (R Z6744 u4 4) u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3665⟩,⟨⟨(R u71 Z751 71),(R Z5243 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,Z5736,Z1790,Z1790⟩,⟨(R u62 Z2790 62),(R (R Z6818 u4 4) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3875⟩,⟨⟨Z1047,(R (R Z5356 u90 90) u100 100),Z1047,Z1047⟩,⟨(R u7 Z1987 7),(R (R (R Z6021 u4 4) u52 52) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3059 121),Z6975,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4422 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,(R (R Z5392 u90 90) u109 109),Z1108,Z1108⟩,⟨(R u56 Z2042 56),Z6216,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7143 u52 52),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4931,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5517 u93 93) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2370 u42 42),Z6584,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3521,(R Z7758 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z621,(R Z5038 u117 117),Z621,Z621⟩,⟨Z1634,(R Z5639 u117 117),Z1634,Z1634⟩,⟨(R Z2634 u52 52),(R (R (R Z6764 u4 4) u68 68) u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3749⟩,⟨⟨(R u65 Z847 65),(R Z5280 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R (R Z5812 u107 107) u117 117),Z1893,Z1893⟩,⟨(R u56 Z2888 56),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4480 u100 100) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z5424 u93 93),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6300 u80 80),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3306 126),Z7262,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z4955,(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1377,(R (R (R Z5551 u93 93) u107 107) u109 109),Z1377,Z1377⟩,⟨Z2459,Z6705,Z2459,Z2459⟩,⟨Z3579,(R Z7849 u52 52),Z3579,Z3579⟩⟩,⟨⟨Z665,(R (R Z5204 u90 90) u117 117),Z665,Z665⟩,⟨(R u1 Z1675 1),(R (R Z5678 u100 100) u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2662,(R (R (R (R Z6783 u4 4) u28 28) u68 68) u80 80),Z2662,Z2662⟩,Z3789⟩,⟨⟨Z909,(R (R Z5315 u90 90) u100 100),Z909,Z909⟩,⟨Z1935,(R Z5858 u117 117),Z1935,Z1935⟩,⟨(R u57 Z2947 57),(R (R Z6866 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4223 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4535,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5448 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2209,Z6404,Z2209,Z2209⟩,⟨Z3378,(R Z7476 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z431 65),Z4984,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5577 u93 93) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2507,(R (R Z6732 u4 4) u68 68),Z2507,Z2507⟩,Z3620⟩,⟨⟨(R u7 Z714 7),(R (R Z5227 u93 93) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,(R Z5719 u107 107),Z1744,Z1744⟩,⟨(R Z2741 u61 61),(R (R Z6801 u4 4) u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3854⟩,⟨⟨Z969,(R (R Z5338 u90 90) u93 93),Z969,Z969⟩,⟨Z1963,(R (R Z5980 u4 4) u68 68),Z1963,Z1963⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6907 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨Z293,(R (R Z4635 u109 109) u117 117),Z293,Z293⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5482 u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2297,Z6500,Z2297,Z2297⟩,⟨Z3456,(R Z7688 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5007,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u63 Z1568 63),(R Z5604 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2590,(R (R Z6748 u4 4) u68 68),Z2590,Z2590⟩,Z3672⟩,⟨⟨(R u12 Z771 12),(R (R Z5250 u100 100) u109 109),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5745,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 Z2818 126),(R (R Z6826 u4 4) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3879⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5361 u90 90) u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),Z6056,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6983,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4371 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30144 ok30144)
