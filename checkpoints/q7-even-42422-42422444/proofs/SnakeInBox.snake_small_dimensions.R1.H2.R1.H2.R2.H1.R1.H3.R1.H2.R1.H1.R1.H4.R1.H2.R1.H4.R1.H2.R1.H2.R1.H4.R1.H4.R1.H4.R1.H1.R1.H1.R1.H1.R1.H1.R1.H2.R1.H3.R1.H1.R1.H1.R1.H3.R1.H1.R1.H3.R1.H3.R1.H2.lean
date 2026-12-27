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
private def s22184 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 123158187999296) (lf 286739) (lf 286739)) (node (lf 4362477613) (lf 6125057704176870785044) (lf 4362477613) (lf 4362477613)) (lf 7181492323) (lf 3457383)) (node (node (lf 1695879) (lf 1130493675819008012) (lf 1695879) (lf 1695879)) (node (lf 105565935485086) (lf 1071984265669754916) (lf 105565935485086) (lf 105565935485086)) (lf 15906676941) (lf 105557411708939)) (node (node (lf 103364630364308) (lf 138003608223776) (lf 103364630364308) (lf 103364630364308)) (lf 927853687049044106) (lf 136904835801273) (lf 1008892084880883740)) (node (node (lf 401447) (lf 1130534361642156102) (lf 401447) (lf 401447)) (lf 14161584277) (lf 3457325) (lf 15301640244))) (node (node (node (lf 1335443) (lf 737366) (lf 1335443) (lf 1335443)) (node (lf 1387172460461703204) (lf 6493992586751244533782) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 130307766132901) (lf 3252619)) (node (node (lf 14161191059) (lf 138001058529300) (lf 14161191059) (lf 14161191059)) (node (lf 1153027620231151800) (lf 972881985465417790) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040706222) (lf 12886040640)) (node (node (lf 14966579355) (lf 1130507971215212582) (lf 14966579355) (lf 14966579355)) (lf 114912724082885) (lf 7986733119) (lf 819749693805723692)) (node (node (lf 26941055131685) (lf 666609712812425228) (lf 26941055131685) (lf 26941055131685)) (lf 16644833497) (lf 3522875) (lf 100062672142390))) (node (node (node (lf 352267) (lf 136354743648356) (lf 352267) (lf 352267)) (node (lf 9076653869361651925158) (lf 8781650060673777647638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 135805726957799) (lf 3539325)) (node (node (lf 86871553228934) (lf 1130512368188047382) (lf 86871553228934) (lf 86871553228934)) (node (lf 14161633475) (lf 1071984269159415896) (lf 14161633475) (lf 14161633475)) (lf 13651122103079349665842) (lf 1138794)) (node (node (lf 11476967587) (lf 138004279935018) (lf 11476967587) (lf 11476967587)) (lf 7449747535) (lf 3449251) (lf 112161729380396)) (node (node (lf 130303739076749) (lf 6272568601973985820684) (lf 130303739076749) (lf 130303739076749)) (lf 6510321693) (lf 3227975) (lf 100062672404534))) (node (node (node (lf 7526974222789667537028) (lf 1117018059967332442) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1414162721943142426) (lf 972888576092618784) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 59930564976683) (lf 94567328596012)) (node (node (lf 50031738724379) (lf 1130517866014703642) (lf 50031738724379) (lf 50031738724379)) (lf 12027736550504854511682) (lf 8121147479) (lf 94568469331996)) (node (node (lf 125355869642914) (lf 130854232694894) (lf 125355869642914) (lf 125355869642914)) (lf 16040845519) (lf 3408153) (lf 12214255668)) (node (node (lf 7449468967) (lf 7453277316283856453644) (lf 7449468967) (lf 7449468967)) (lf 53332689952801) (lf 3539291) (lf 112156226453562)))) (node (node (node (node (lf 1106053) (lf 136352327729216) (lf 1106053) (lf 1106053)) (node (lf 864788446912544912) (lf 8191246162823429537812) (lf 864788446912544912) (lf 864788446912544912)) (lf 15504007363) (lf 3457387)) (node (node (lf 7600842271574581133446) (lf 1130507969470382092) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35738356162593) (lf 1044931881713664038) (lf 35738356162593) (lf 35738356162593)) (lf 1957999) (lf 112155286781963)) (node (node (lf 1302559) (lf 1130496975964553252) (lf 1302559) (lf 1302559)) (lf 1679437) (lf 1153058409375531192) (lf 8265006121918684200988)) (node (node (lf 58827831877675) (lf 1130534361910591562) (lf 58827831877675) (lf 58827831877675)) (lf 118761350267028) (lf 3424565) (lf 112156226453556))) (node (node (node (lf 10000375941) (lf 868438) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 6494001593950499291158) (lf 1499191) (lf 1499191)) (lf 1062977070778040484) (lf 3449251)) (node (node (lf 12013756563) (lf 1130517865612050452) (lf 12013756563) (lf 12013756563)) (node (lf 4765294659) (lf 999913478834339920) (lf 4765294659) (lf 4765294659)) (lf 7449747505) (lf 1008911876090232843)) (node (node (lf 999903581552459926) (lf 1130525563401519142) (lf 999903581552459926) (lf 999903581552459926)) (lf 114912724033677) (lf 210014640521278) (lf 94563771777068)) (node (node (lf 11068262641749675245580) (lf 6493920523659648335884) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 52232909905995) (lf 3350935) (lf 12214517814))) (node (node (node (lf 1400971) (lf 1008918473831350348) (lf 1400971) (lf 1400971)) (node (lf 9076653868811560468630) (lf 792723697592205344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 128108608413863) (lf 3441023)) (node (node (lf 2214780949) (lf 1130525562327777302) (lf 2214780949) (lf 2214780949)) (lf 1459221259950268482) (lf 2056419) (lf 112157300195339)) (node (node (lf 12013887651) (lf 1130512369932877872) (lf 12013887651) (lf 12013887651)) (lf 6375989319) (lf 3195149) (lf 125355869110316)) (node (node (lf 8707709976289488486540) (lf 7010456379322219577356) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 53332690034775) (lf 3244363) (lf 12885426234))) (node (node (node (lf 647215) (lf 137998105485324) (lf 647215) (lf 647215)) (node (lf 1564735) (lf 828753601907441700) (lf 1564735) (lf 1564735)) (lf 13355938164705535475754) (lf 94563771711499)) (node (node (lf 85232590831888008332066826) (lf 1130534358689366042) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1035941177349128326) (lf 974903) (lf 774704904928591900)) (node (node (lf 125355869642884) (lf 1130517868430622782) (lf 125355869642884) (lf 125355869642884)) (lf 1513262256791076940) (lf 3178785) (lf 475188)) (node (node (lf 12819243183) (lf 7453340366678639755276) (lf 12819243183) (lf 12819243183)) (lf 12986944728738600517664) (lf 3408225) (lf 6040502330)))) (node (node (node (node (lf 1597573) (lf 1026926275271098432) (lf 1597573) (lf 1597573)) (node (lf 105564995944592) (lf 738672804677025814) (lf 105564995944592) (lf 105564995944592)) (lf 13134604257418382426148) (lf 3375473)) (node (node (lf 1204243) (lf 1130525561656688652) (lf 1204243) (lf 1204243)) (node (lf 106115691421881) (lf 1071984265803972646) (lf 106115691421881) (lf 106115691421881)) (lf 909391) (lf 6040272907)) (node (node (lf 2080595991) (lf 1130512369127571492) (lf 2080595991) (lf 2080595991)) (lf 44535388921869) (lf 2056429) (lf 123155772080156)) (node (node (lf 90068884478223274941366282) (lf 1071971068376105040) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 48934106488855) (lf 3359031) (lf 123151745466420))) (node (node (node (lf 13221666949) (lf 15435874394) (lf 13221666949) (lf 13221666949)) (node (lf 11437512780695877238806) (lf 6494019608349008805910) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1892455) (lf 3187075)) (node (node (lf 10537312403) (lf 137998775877654) (lf 10537312403) (lf 10537312403)) (node (lf 6644392003) (lf 1071975470918910040) (lf 6644392003) (lf 6644392003)) (lf 202317387923504) (lf 704523)) (node (node (lf 6510092321) (lf 1130500274902138922) (lf 6510092321) (lf 6510092321)) (lf 936861435992506508) (lf 141303889002688) (lf 100067101294636)) (node (node (lf 97318390292645) (lf 7305577262904345001996) (lf 97318390292645) (lf 97318390292645)) (lf 12765570287955625000986) (lf 3473729) (lf 126456051843126))) (node (node (node (lf 1206988891270258698) (lf 7114276950) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 136352328261814) (lf 972868784883023904) (lf 136352328261814) (lf 136352328261814)) (lf 9076870068535266394310) (lf 1105931)) (node (node (lf 729111) (lf 1130493676758532122) (lf 729111) (lf 729111)) (lf 125907840311429) (lf 1859763) (lf 123151745499147)) (node (node (lf 3557072931) (lf 138004279984176) (lf 3557072931) (lf 3557072931)) (lf 14027448519) (lf 3162383) (lf 918828888023990316)) (node (node (lf 3288719403) (lf 7453223273088327909388) (lf 3288719403) (lf 3288719403)) (lf 15034212558) (lf 3391821) (lf 13690830906))) (node (node (node (lf 1302673) (lf 138001460928574) (lf 1302673) (lf 1302673)) (node (lf 4228341815) (lf 828755800930730020) (lf 4228341815) (lf 4228341815)) (lf 7315742821) (lf 105557411659787)) (node (node (lf 86871888846986) (lf 138000520839200) (lf 86871888846986) (lf 86871888846986)) (lf 58829979623499) (lf 16712130743) (lf 85767947190300)) (node (node (lf 127005875298467) (lf 138004280098878) (lf 127005875298467) (lf 127005875298467)) (lf 1008921229322190992) (lf 3424553) (lf 12885426228)) (node (node (lf 16040452267) (lf 8781559983183671934988) (lf 16040452267) (lf 16040452267)) (lf 1153045214564909264) (lf 3375461) (lf 126450683035706)))) (node (node (node (node (lf 1597575) (lf 125358016593996) (lf 1597575) (lf 1597575)) (node (lf 3959873587) (lf 972859988789952534) (lf 3959873587) (lf 3959873587)) (lf 128108474425509) (lf 3482023)) (node (node (lf 5570256915) (lf 137998641659924) (lf 5570256915) (lf 5570256915)) (node (lf 141300197744817) (lf 8191291214212866113584) (lf 141300197744817) (lf 141300197744817)) (lf 7449960495) (lf 7114014731)) (node (node (lf 6375596055) (lf 1130534359360454692) (lf 6375596055) (lf 6375596055)) (lf 51132727140365) (lf 1941693) (lf 136349911810076)) (node (node (lf 95669055742090) (lf 1130534363252768862) (lf 95669055742090) (lf 95669055742090)) (lf 6510288983) (lf 3391803) (lf 7114276916))) (node (node (node (lf 1630343) (lf 126458870415456) (lf 1630343) (lf 1630343)) (node (lf 135802505339063) (lf 8191210135125922136086) (lf 135802505339063) (lf 135802505339063)) (lf 13208400242012121219110) (lf 3416479)) (node (node (lf 3691241495) (lf 1130500273559961622) (lf 3691241495) (lf 3691241495)) (node (lf 15235326147) (lf 8191291226307494019142) (lf 15235326147) (lf 15235326147)) (lf 974899) (lf 15033491552)) (node (node (lf 2886000675) (lf 1130512369530224682) (lf 2886000675) (lf 2886000675)) (lf 1695823) (lf 3227907) (lf 11543199788)) (node (node (lf 130303739125901) (lf 8191020978444014092300) (lf 130303739125901) (lf 130303739125901)) (lf 6510321755) (lf 3227973) (lf 8265060179407863906358))) (node (node (node (lf 95118293049477) (lf 136347495776342) (lf 95118293049477) (lf 95118293049477)) (node (lf 32439015923739) (lf 104465953177632) (lf 32439015923739) (lf 32439015923739)) (lf 136904835916005) (lf 85771235835932)) (node (node (lf 1261056276323024916) (lf 138001058578458) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 56630687883331) (lf 958565) (lf 136347495645195)) (node (node (lf 55528894341157) (lf 138001998348358) (lf 55528894341157) (lf 55528894341157)) (lf 14966972619) (lf 3293455) (lf 1035922479141044268)) (node (node (lf 3154468903) (lf 7305676342096147333132) (lf 3154468903) (lf 3154468903)) (lf 14966964382) (lf 3359067) (lf 15301640250))) (node (node (node (lf 1433739) (lf 138004682154094) (lf 1433739) (lf 1433739)) (node (lf 106115691372703) (lf 1044931881579446308) (lf 106115691372703) (lf 106115691372703)) (lf 893005) (lf 136347495333899)) (node (node (lf 18143888236557) (lf 138002265882656) (lf 18143888236557) (lf 18143888236557)) (lf 99740291179273090748661770) (lf 206716307161204) (lf 7527091322972686172188)) (node (node (lf 1035927981061849222) (lf 1130514570432561222) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6107619411) (lf 3260715) (lf 13690830900)) (node (node (lf 1450033) (lf 8191029990041315360788) (lf 1450033) (lf 1450033)) (lf 140752589619408) (lf 3539301) (lf 126450951569466))))) (node (node (node (node (node (lf 548883) (lf 125357211287616) (lf 548883) (lf 548883)) (node (lf 532529) (lf 6493992585651732906004) (lf 532529) (lf 532529)) (lf 15504023779) (lf 3359083)) (node (node (lf 1433759) (lf 1130494775330652172) (lf 1433759) (lf 1433759)) (node (lf 864796144030826654) (lf 828759099599880230) (lf 864796144030826654) (lf 864796144030826654)) (lf 15906676909) (lf 1105978)) (node (node (lf 103364630364300) (lf 16846225440) (lf 103364630364300) (lf 103364630364300)) (lf 113263389532298) (lf 1153058410315186392) (lf 85769020981276)) (node (node (lf 401445) (lf 1130517869235929162) (lf 401445) (lf 401445)) (lf 14564237461) (lf 3522861) (lf 15435874356))) (node (node (node (lf 1597587) (lf 15033172054) (lf 1597587) (lf 1597587)) (node (lf 1387172460461703188) (lf 828752501456273430) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 128108474179749) (lf 3375481)) (node (node (lf 10403111059) (lf 1130507970007253012) (lf 10403111059) (lf 10403111059)) (node (lf 1153027620231151792) (lf 999903583229689918) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 131407076245678) (lf 918839882200645643)) (node (node (lf 12819095703) (lf 1130512369261789222) (lf 12819095703) (lf 12819095703)) (lf 114912724082829) (lf 7449862207) (lf 94561892728876)) (node (node (lf 26941055131661) (lf 6051198665889813790732) (lf 26941055131661) (lf 26941055131661)) (lf 52233044189259) (lf 3244351) (lf 105565330604086))) (node (node (node (lf 614411) (lf 15435907174) (lf 614411) (lf 614411)) (node (lf 9076653869361651925142) (lf 855785094605422618) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 131407277777095) (lf 3359103)) (node (node (lf 100065692762246) (lf 1130514567211335702) (lf 100065692762246) (lf 100065692762246)) (lf 15235375299) (lf 2056439) (lf 16644104312)) (node (node (lf 12013838499) (lf 1130534359763107882) (lf 12013838499) (lf 12013838499)) (lf 5302214727) (lf 3482023) (lf 11543429164)) (node (node (lf 6936768500368374268044) (lf 6493929530858903093260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6241755165) (lf 3342663) (lf 1008906379203444790))) (node (node (node (lf 7527046280383705464964) (lf 126450951569498) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953559213) (lf 999910174259494944) (lf 12953559213) (lf 12953559213)) (lf 61030076604459) (lf 864785690750451723)) (node (node (lf 50031738740763) (lf 1130522264061280282) (lf 50031738740763) (lf 50031738740763)) (lf 113263053914246) (lf 8121147447) (lf 7527046286976412385308)) (node (node (lf 1026915284114751620) (lf 138004682702958) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8781650092566125297862) (lf 3195163) (lf 1026920777309929524)) (node (node (lf 7449600047) (lf 8191147079233580695564) (lf 7449600047) (lf 7449600047)) (lf 53332555735073) (lf 3178845) (lf 1008918473160097850)))) (node (node (node (node (lf 1138821) (lf 918839884214009920) (lf 1138821) (lf 1138821)) (node (lf 105564995961004) (lf 8191327227616722354196) (lf 105564995961004) (lf 105564995961004)) (lf 15504007331) (lf 3506539)) (node (node (lf 11879456909) (lf 1130512367516958732) (lf 11879456909) (lf 11879456909)) (node (lf 175926223028272) (lf 8191237165519779430438) (lf 175926223028272) (lf 175926223028272)) (lf 7449960551) (lf 9060401210)) (node (node (lf 2214846491) (lf 1130500274499485732) (lf 2214846491) (lf 2214846491)) (lf 44535388921925) (lf 893021) (lf 112160655638556)) (node (node (lf 32438747488291) (lf 999913474338046032) (lf 32438747488291) (lf 32438747488291)) (lf 14094467220) (lf 3473717) (lf 1008918473160097844))) (node (node (node (lf 11074117765) (lf 16643981398) (lf 11074117765) (lf 11074117765)) (node (lf 34638307581975) (lf 828753600967917590) (lf 34638307581975) (lf 34638307581975)) (lf 1044961022799544484) (lf 3473785)) (node (node (lf 14161240211) (lf 1130525562193559572) (lf 14161240211) (lf 14161240211)) (node (lf 5033730115) (lf 1071971072872398928) (lf 5033730115) (lf 5033730115)) (lf 202317522370640) (lf 105560230330379)) (node (node (lf 4362346525) (lf 138004279902246) (lf 4362346525) (lf 4362346525)) (lf 130306155323533) (lf 17249018081) (lf 94564040212524)) (node (node (lf 11068532859376786292772) (lf 828743704692031500) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 52232909840411) (lf 3375425) (lf 12214550582))) (node (node (node (lf 1663115) (lf 1026932872340865100) (lf 1663115) (lf 1663115)) (node (lf 136902151184567) (lf 972867685371379744) (lf 136902151184567) (lf 136902151184567)) (lf 131407143526599) (lf 3473791)) (node (node (lf 188437) (lf 138004279771158) (lf 188437) (lf 188437)) (lf 125907840311491) (lf 2056403) (lf 123151745466379)) (node (node (lf 15235113123) (lf 1130514568956166192) (lf 15235113123) (lf 15235113123)) (lf 7449731143) (lf 3244301) (lf 126455380754476)) (node (node (lf 8707709974640019669132) (lf 7453178237092054122508) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510338139) (lf 3260747) (lf 918839882200645690))) (node (node (node (lf 1216014783430770698) (lf 137998776573974) (lf 1216014783430770698) (lf 1216014783430770698)) (node (lf 35738356244535) (lf 7305658340891777351716) (lf 35738356244535) (lf 35738356244535)) (lf 13355938164705535279146) (lf 94564040146955)) (node (node (lf 85232590957989897477251082) (lf 137999715434528) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1663051) (lf 7986798647) (lf 819740897712701468)) (node (node (lf 1368103) (lf 1130522266477199422) (lf 1368103) (lf 1368103)) (lf 123709085573325) (lf 3227943) (lf 123151745237044)) (node (node (lf 16040468655) (lf 7453376395475658784780) (lf 16040468655) (lf 16040468655)) (lf 12986944727638820388896) (lf 3440993) (lf 123151745466426)))) (node (node (node (node (lf 1138823) (lf 13690912844) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 747680004065984534) (lf 1466419) (lf 1466419)) (lf 107598678076771388835266596) (lf 3408241)) (node (node (lf 1812111379) (lf 1130534357749841932) (lf 1812111379) (lf 1812111379)) (node (lf 106115691421873) (lf 828759099868315690) (lf 106115691421873) (lf 106115691421873)) (lf 909359) (lf 9328869434)) (node (node (lf 4228112411) (lf 1130514568150859812) (lf 4228112411) (lf 4228112411)) (lf 51132458688581) (lf 2056381) (lf 125354795368476)) (node (node (lf 90068884532267570048622602) (lf 1130534362313244752) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 52232641372183) (lf 3408183) (lf 7114244148))) (node (node (node (lf 13221798021) (lf 868442) (lf 13221798021) (lf 13221798021)) (node (lf 105015777091763) (lf 7969786155846221561878) (lf 105015777091763) (lf 105015777091763)) (lf 65428391780423) (lf 3219847)) (node (node (lf 10537312389) (lf 1130493676490096662) (lf 10537312389) (lf 10537312389)) (node (lf 13356277955) (lf 130857454469230) (lf 13356277955) (lf 13356277955)) (lf 958547) (lf 1138774)) (node (node (lf 10625756967207516225564) (lf 138001058709546) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1062963875027697804) (lf 3187075) (lf 8412535047308448284716)) (node (node (lf 97318390292621) (lf 7453151215494289850380) (lf 97318390292621) (lf 97318390292621)) (lf 12765570287955624935450) (lf 3522881) (lf 12214681654))) (node (node (node (lf 1207006483456303114) (lf 1035951066443415638) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 16644571321) (lf 127554489204768) (lf 16644571321) (lf 16644571321)) (lf 9076870068535266394278) (lf 85765799510027)) (node (node (lf 270357) (lf 1130494776270176282) (lf 270357) (lf 270357)) (lf 15369543813) (lf 1728691) (lf 123154631229530)) (node (node (lf 3557138469) (lf 1071953476190060592) (lf 3557138469) (lf 3557138469)) (lf 14966989007) (lf 3211535) (lf 8265060173910305767468)) (node (node (lf 3288719399) (lf 8191102043237306908684) (lf 3288719399) (lf 3288719399)) (lf 15034212510) (lf 3178833) (lf 704570))) (node (node (node (lf 1433745) (lf 138001997799494) (lf 1433745) (lf 1433745)) (node (lf 4228341807) (lf 828759099465662500) (lf 4228341807) (lf 4228341807)) (lf 7315742797) (lf 1105972)) (node (node (lf 86871821664394) (lf 16845832224) (lf 86871821664394) (lf 86871821664394)) (lf 58829979639883) (lf 16577781943) (lf 1008892084880834588)) (node (node (lf 127005875364007) (lf 1130534361105285182) (lf 127005875364007) (lf 127005875364007)) (lf 123159329751184) (lf 3457321) (lf 105558888153140)) (node (node (lf 12819226791) (lf 675621310113693716) (lf 12819226791) (lf 12819226791)) (lf 123709958062288) (lf 3391845) (lf 7114276922)))) (node (node (node (node (lf 1204363) (lf 126457528238156) (lf 1204363) (lf 1204363)) (node (lf 12282388643) (lf 999881586956828694) (lf 12282388643) (lf 12282388643)) (lf 130307497681093) (lf 3539313)) (node (node (lf 10134659219) (lf 1130494775867523092) (lf 10134659219) (lf 10134659219)) (node (lf 106115557171377) (lf 1071984266475061296) (lf 106115557171377) (lf 106115557171377)) (lf 7449927759) (lf 9329000506)) (node (node (lf 6375858207) (lf 1130496976098770982) (lf 6375858207) (lf 6375858207)) (lf 51132458639373) (lf 140754267504828) (lf 918820093004709916)) (node (node (lf 94569476931722) (lf 138004683096174) (lf 94569476931722) (lf 94569476931722)) (lf 8120901719) (lf 3440955) (lf 1026943867054456884))) (node (node (node (lf 1138699) (lf 15033253984) (lf 1138699) (lf 1138699)) (node (lf 101717107859607) (lf 8191291199919214952470) (lf 101717107859607) (lf 101717107859607)) (lf 13208400242012120989734) (lf 3441021)) (node (node (lf 5838921751) (lf 138001058545686) (lf 5838921751) (lf 5838921751)) (node (lf 13624729795) (lf 8191291228506517274698) (lf 13624729795) (lf 13624729795)) (lf 811091) (lf 15301927012)) (node (node (lf 3422904355) (lf 1130514568553513002) (lf 3422904355) (lf 3422904355)) (lf 5436465227) (lf 3252619) (lf 918828887084318764)) (node (node (lf 97318390243469) (lf 1044916486805815308) (lf 97318390243469) (lf 97318390243469)) (lf 6241869901) (lf 3342661) (lf 918834386655871030))) (node (node (node (lf 112710479093893) (lf 1035951066443415642) (lf 112710479093893) (lf 112710479093893)) (node (lf 1414164371814629418) (lf 108863999754272) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15638249700) (lf 85769020735499)) (node (node (lf 1269787) (lf 1130507970409906202) (lf 1269787) (lf 1269787)) (lf 1468220762757849154) (lf 958517) (lf 123152416636939)) (node (node (lf 125905692565667) (lf 138002266783818) (lf 125905692565667) (lf 125905692565667)) (lf 16040714443) (lf 3326223) (lf 94565114265644)) (node (node (lf 4228243499) (lf 7453250294686092181516) (lf 4228243499) (lf 4228243499)) (lf 1843297) (lf 3391835) (lf 15435874362))) (node (node (node (lf 1695883) (lf 1130484879725854732) (lf 1695883) (lf 1695883)) (node (lf 864796144030826654) (lf 8781442902787499622436) (lf 864796144030826654) (lf 864796144030826654)) (lf 892973) (lf 12214919222)) (node (node (lf 51129505521691) (lf 114357061681184) (lf 51129505521691) (lf 51129505521691)) (lf 99740291233317385855918090) (lf 1693419988264583256) (lf 10469457948)) (node (node (lf 1035927981531652230) (lf 1130517868967493702) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1728707) (lf 3309867) (lf 704564)) (node (node (lf 401455) (lf 101165002129428) (lf 401455) (lf 401455)) (lf 1859683) (lf 3359079) (lf 112163071557696))))) (node (node (node (node (node (lf 548899) (lf 126456722931776) (lf 548899) (lf 548899)) (node (lf 106114751783085) (lf 6494001592850987663380) (lf 106114751783085) (lf 106114751783085)) (lf 15369789635) (lf 3391851)) (node (node (lf 1695903) (lf 1130496974353940492) (lf 1695903) (lf 1695903)) (node (lf 105015575691422) (lf 7305703377987562766374) (lf 105015575691422) (lf 105015575691422)) (lf 15906480301) (lf 475147)) (node (node (lf 846763051944411276) (lf 138004682096672) (lf 846763051944411276) (lf 846763051944411276)) (lf 112163810721930) (lf 1153058410315186360) (lf 105563585773596)) (node (node (lf 162730942447652) (lf 1130522267282505802) (lf 162730942447652) (lf 162730942447652)) (lf 14497235140) (lf 3375413) (lf 868404))) (node (node (node (lf 1597603) (lf 15301640278) (lf 1597603) (lf 1597603)) (node (lf 11363716796102272647188) (lf 7969732112650693017622) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 130307497435301) (lf 3408249)) (node (node (lf 12013723795) (lf 1130512368053829652) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620096901296) (lf 1071964475802632260) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 131407076245678) (lf 105558888153099)) (node (node (lf 14966579351) (lf 1130514568285077542) (lf 14966579351) (lf 14966579351)) (lf 112713566560397) (lf 210014640652382) (lf 11543150636)) (node (node (lf 24741897609229) (lf 6124985642184786214924) (lf 24741897609229) (lf 24741897609229)) (lf 52233044189211) (lf 3277119) (lf 864791191127326774))) (node (node (node (lf 1155211) (lf 16643981418) (lf 1155211) (lf 1155211)) (node (lf 9076626847213796245654) (lf 8191210137324945391642) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 131407277777063) (lf 3383707)) (node (node (lf 100066162565254) (lf 1130517865746268182) (lf 100066162565254) (lf 100066162565254)) (lf 1613893) (lf 2023635) (lf 112159514902604)) (node (node (lf 15235063971) (lf 138001058758704) (lf 15235063971) (lf 15235063971)) (lf 6375989323) (lf 3383707) (lf 11543461932)) (node (node (lf 8707709976289488486564) (lf 7453160222693544607756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12839366271999406604316) (lf 3162443) (lf 1026920777712959542))) (node (node (node (lf 7527046286980976582794) (lf 136347495776346) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12953559197) (lf 999917870841004064) (lf 12953559197) (lf 12953559197)) (lf 58830516477995) (lf 864785695783780396)) (node (node (lf 50031738707987) (lf 1130525562596212762) (lf 50031738707987) (lf 50031738707987)) (lf 126457193447558) (lf 974951) (lf 774704903854850076)) (node (node (lf 125355399856260) (lf 1130512370872401982) (lf 125355399856260) (lf 125355399856260)) (lf 1712209) (lf 3277083) (lf 100062672109620)) (node (node (lf 11879702699) (lf 855785093665898508) (lf 11879702699) (lf 11879702699)) (lf 53332287299617) (lf 3318163) (lf 1035940071326974010)))) (node (node (node (node (lf 1204357) (lf 1008911876090445888) (lf 1204357) (lf 1204357)) (node (lf 97318457409680) (lf 7010456384819777716246) (lf 97318457409680) (lf 97318457409680)) (lf 1876069) (lf 3539307)) (node (node (lf 14026940557) (lf 1130514566540247052) (lf 14026940557) (lf 14026940557)) (node (lf 175926223028256) (lf 8191291208715307974694) (lf 175926223028256) (lf 175926223028256)) (lf 909419) (lf 5771837451)) (node (node (lf 2214846487) (lf 138001058660388) (lf 2214846487) (lf 2214846487)) (lf 51132727140427) (lf 208914994790492) (lf 10469687324)) (node (node (lf 58827831894059) (lf 1130525566220091472) (lf 58827831894059) (lf 58827831894059)) (lf 14497120404) (lf 3506485) (lf 112157300195380))) (node (node (node (lf 13221601413) (lf 15033172058) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503578662) (lf 7969741119849947774998) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1062975421309026468) (lf 3506553)) (node (node (lf 1220629) (lf 1130534358286712852) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 999917876880851032) (lf 5033746499) (lf 5033746499)) (lf 202317522370608) (lf 13691314252)) (node (node (lf 6509830173) (lf 1071947978631921702) (lf 6509830173) (lf 6509830173)) (lf 130305886822541) (lf 17249018049) (lf 1008900880973856812)) (node (node (lf 11068532859376786292748) (lf 7010429357724455305228) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 50033349713947) (lf 3408193) (lf 123157516910646))) (node (node (node (lf 1155085) (lf 1117004865827848268) (lf 1155085) (lf 1155085)) (node (lf 12886417590) (lf 792724797103849504) (lf 12886417590) (lf 12886417590)) (lf 135805726941383) (lf 3506559)) (node (node (lf 5972877333) (lf 1130534358420930582) (lf 5972877333) (lf 5972877333)) (lf 15369543875) (lf 2056371) (lf 7114244107)) (node (node (lf 8338730055520019054755) (lf 1130517867491098672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7449862223) (lf 3260685) (lf 11543593004)) (node (node (lf 8707709976289488437388) (lf 8191048000041778364428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6510338135) (lf 3342667) (lf 105559156588602))) (node (node (node (lf 1187979) (lf 137999716098084) (lf 1187979) (lf 1187979)) (node (lf 4362592315) (lf 7969741127546529169444) (lf 4362592315) (lf 4362592315)) (lf 1941613) (lf 1008900880973791243)) (node (node (lf 85232590957989897410068490) (lf 137999849668640) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 50033081294923) (lf 7986667575) (lf 10469408796)) (node (node (lf 6912663591) (lf 999903578733396030) (lf 6912663591) (lf 6912663591)) (lf 123159329751244) (lf 3260711) (lf 125351036928052)) (node (node (lf 11745452199) (lf 8191264172823892541452) (lf 11745452199) (lf 11745452199)) (lf 123710025179345) (lf 3490145) (lf 7114244154)))) (node (node (node (node (lf 1204359) (lf 13690945612) (lf 1204359) (lf 1204359)) (node (lf 3691421747) (lf 792716001010778134) (lf 3691421747) (lf 3691421747)) (lf 13134604257418382180388) (lf 3441009)) (node (node (lf 1812127763) (lf 1130485979774369812) (lf 1812127763) (lf 1812127763)) (node (lf 106115691389105) (lf 855785096081817648) (lf 106115691389105) (lf 106115691389105)) (lf 7449960551) (lf 126452897726522)) (node (node (lf 6375596059) (lf 1130517866685792292) (lf 6375596059) (lf 6375596059)) (lf 51132727140421) (lf 2105581) (lf 126454307012636)) (node (node (lf 90068884532267569981440010) (lf 1130525566756962392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1777753) (lf 3424567) (lf 123151745499188))) (node (node (node (lf 1237127) (lf 16643981402) (lf 1237127) (lf 1237127)) (node (lf 105015777091751) (lf 855785094336987158) (lf 105015777091751) (lf 105015777091751)) (lf 61029808136231) (lf 3375485)) (node (node (lf 85771907383428) (lf 1130494776001740822) (lf 85771907383428) (lf 85771907383428)) (node (lf 13624713411) (lf 7674755370644922777670) (lf 13624713411) (lf 13624713411)) (lf 974947) (lf 1106010)) (node (node (lf 1335331) (lf 1130507971483648042) (lf 1335331) (lf 1335331)) (lf 1062962225558880396) (lf 3195139) (lf 819749697295401004)) (node (node (lf 130304007577771) (lf 7674512144379207122956) (lf 130304007577771) (lf 130304007577771)) (lf 12765561280206010400794) (lf 3547567) (lf 136351656640566))) (node (node (node (lf 1207006484530044938) (lf 125351439925334) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 34638576115755) (lf 972874282441244704) (lf 34638576115755) (lf 34638576115755)) (lf 9076843046387410583718) (lf 864776894657298443)) (node (node (lf 729109) (lf 1130496975293464602) (lf 729109) (lf 729109)) (lf 1026932878448541828) (lf 1126035161941164210) (lf 7114276875)) (node (node (lf 6778363941) (lf 1130534360165761072) (lf 6778363941) (lf 6778363941)) (lf 16040730831) (lf 3244303) (lf 918828889097732140)) (node (node (lf 4228259887) (lf 828755799320117260) (lf 4228259887) (lf 4228259887)) (lf 123160269275294) (lf 3211601) (lf 737338))) (node (node (node (lf 1695889) (lf 138002668888144) (lf 1695889) (lf 1695889)) (node (lf 4228309039) (lf 7305703376888051138596) (lf 4228309039) (lf 4228309039)) (lf 7315742765) (lf 425995)) (node (node (lf 1286173) (lf 138001460477984) (lf 1286173) (lf 1286173)) (lf 58829979607107) (lf 2039929) (lf 1026906483658752028)) (node (node (lf 819750800901554310) (lf 1130512371275055172) (lf 819750800901554310) (lf 819750800901554310)) (lf 123159329734800) (lf 3195179) (lf 105559156588596)) (node (node (lf 16040452263) (lf 828744804740546580) (lf 16040452263) (lf 16040452263)) (lf 140752589668568) (lf 3424613) (lf 1026943867054456890)))) (node (node (node (node (lf 1335435) (lf 13691076684) (lf 1335435) (lf 1335435)) (node (lf 12282388627) (lf 6125057705276382412822) (lf 12282388627) (lf 12282388627)) (lf 125909316706469) (lf 3359091)) (node (node (lf 10403094675) (lf 1130496974890811412) (lf 10403094675) (lf 10403094675)) (node (lf 141300197695665) (lf 909831590682116158) (lf 141300197695665) (lf 141300197695665)) (lf 16040902862) (lf 136347495383051)) (node (node (lf 10671579287) (lf 1130500274633703462) (lf 10671579287) (lf 10671579287)) (lf 100344827939109294114947084) (lf 7986864223) (lf 85769021243420)) (node (node (lf 95668988559498) (lf 5534689831825006821388) (lf 95668988559498) (lf 95668988559498)) (lf 8120967257) (lf 3473723) (lf 12214288438))) (node (node (node (lf 106507) (lf 136354475212896) (lf 106507) (lf 106507)) (node (lf 105015642742935) (lf 8191327228716233981974) (lf 105015642742935) (lf 105015642742935)) (lf 131407277777123) (lf 3473789)) (node (node (lf 10256777044239291965458) (lf 1130507970141470742) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 14161600707) (lf 8191327257303536304202) (lf 14161600707) (lf 14161600707)) (lf 811059) (lf 15436144742)) (node (node (lf 6644129827) (lf 1130517867088445482) (lf 6644129827) (lf 6644129827)) (lf 5436465223) (lf 3293443) (lf 94564040261676)) (node (node (lf 130304007577765) (lf 8781316788803793485836) (lf 130304007577765) (lf 130304007577765)) (lf 6241869853) (lf 3162439) (lf 100062672371766))) (node (node (node (lf 112711552966797) (lf 123152416637018) (lf 112711552966797) (lf 112711552966797)) (node (lf 1414164371814629402) (lf 118759604551712) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 16644907238) (lf 94561490010123)) (node (node (lf 32437539397651) (lf 1130512368456482842) (lf 32437539397651) (lf 32437539397651)) (lf 1468229558850871362) (lf 991351) (lf 136347495776267)) (node (node (lf 125905692565637) (lf 138002669437008) (lf 125905692565637) (lf 125905692565637)) (lf 14966972615) (lf 3227927) (lf 8412724198492798189612)) (node (node (lf 7449468971) (lf 8191120057635816423436) (lf 7449468971) (lf 7449468971)) (lf 53332690051153) (lf 3473755) (lf 868410))) (node (node (node (lf 1302663) (lf 1130485979237498892) (lf 1302663) (lf 1302663)) (node (lf 105565935550638) (lf 999900283352629284) (lf 105565935550638) (lf 105565935550638)) (lf 7315693613) (lf 12214951990)) (node (node (lf 51129237069845) (lf 138002668584992) (lf 51129237069845) (lf 51129237069845)) (lf 99740291233317385788735498) (lf 206716307144792) (lf 918820090991296540)) (node (node (lf 3288653861) (lf 1130525565549002822) (lf 3288653861) (lf 3288653861)) (lf 1728659) (lf 3375405) (lf 737332)) (node (node (lf 4362477613) (lf 972858889278324756) (lf 4362477613) (lf 4362477613)) (lf 6913040483) (lf 3408231) (lf 12885606464))))) (node (node (node (node (node (lf 1161964990027153418) (lf 12885770304) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 106114751766673) (lf 7969786154746709934100) (lf 106114751766673) (lf 106114751766673)) (lf 15369789603) (lf 3441003)) (node (node (lf 1695919) (lf 1130500272888872972) (lf 1695919) (lf 1695919)) (node (lf 1581121) (lf 7969786164642314584102) (lf 1581121) (lf 1581121)) (lf 130307430383788) (lf 1138746)) (node (node (lf 103364630315148) (lf 1130494776941264932) (lf 103364630315148) (lf 103364630315148)) (lf 113263322349706) (lf 1153058410315055288) (lf 864776896402423836)) (node (node (lf 1400875) (lf 1130525565817438282) (lf 1400875) (lf 1400875)) (lf 14497235092) (lf 3391797) (lf 16643981364))) (node (node (node (lf 7158066364012550996100) (lf 15435874390) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1387172460461588500) (lf 1044925283570057238) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1062977070778040516) (lf 3424633)) (node (node (lf 14161207443) (lf 1130514567077117972) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 1071967774337515594) (lf 1597507) (lf 1597507)) (lf 7449976913) (lf 105559156588555)) (node (node (lf 14966841503) (lf 1130517866820010022) (lf 14966841503) (lf 14966841503)) (lf 130306155323589) (lf 210014640652350) (lf 918828887084269612)) (node (node (lf 26941055082509) (lf 6272559594774731063308) (lf 26941055082509) (lf 26941055082509)) (lf 51133398212635) (lf 3309887) (lf 112162400469046))) (node (node (node (lf 1269899) (lf 112157300310092) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651826838) (lf 747687700647411744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 135805324288199) (lf 3408255)) (node (node (lf 819742003734659206) (lf 1130522263792844822) (lf 819742003734659206) (lf 819742003734659206)) (lf 178125984538690) (lf 2023603) (lf 1008918476045942860)) (node (node (lf 11476983971) (lf 1130507971886301232) (lf 11476983971) (lf 11476983971)) (lf 7449731147) (lf 3178765) (lf 123156845821996)) (node (node (lf 8707655931444491223180) (lf 6272586616372495335436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1826911) (lf 3195211) (lf 1116992771199942710))) (node (node (node (lf 7527046286980775231620) (lf 1117018059967381604) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12684992669) (lf 127558247759904) (lf 12684992669) (lf 12684992669)) (lf 13355938164705535475786) (lf 11543830572)) (node (node (lf 85231410240267290920763402) (lf 138004279803930) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 126457663250566) (lf 974935) (lf 8412490002516081475612)) (node (node (lf 1026915284114751620) (lf 1130514569895690302) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6510223437) (lf 3522845) (lf 105557411708980)) (node (node (lf 11879702695) (lf 1071957875780075532) (lf 11879702695) (lf 11879702695)) (lf 12986944728738600517712) (lf 3375457) (lf 112157300195386)))) (node (node (node (node (lf 1335429) (lf 105560230543424) (lf 1335429) (lf 1335429)) (node (lf 105564995960976) (lf 8191048005539336503318) (lf 105564995960976) (lf 105564995960976)) (lf 13134604257418382426180) (lf 3285391)) (node (node (lf 14027202705) (lf 1130517865075179532) (lf 14027202705) (lf 14027202705)) (node (lf 175926222913568) (lf 8191327237512327004198) (lf 175926222913568) (lf 175926222913568)) (lf 909415) (lf 9060433978)) (node (node (lf 4228128799) (lf 1130507971080994852) (lf 4228128799) (lf 4228128799)) (lf 59928820162635) (lf 2105595) (lf 10469720092)) (node (node (lf 90067113590792198824411146) (lf 138004280246352) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 52232775721031) (lf 3522869) (lf 6040502324))) (node (node (node (lf 11074183301) (lf 15301640282) (lf 11074183301) (lf 11074183301)) (node (lf 11437512784544503578646) (lf 1044926383081701398) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1062977070777794724) (lf 3539321)) (node (node (lf 3557007381) (lf 1130488178931875862) (lf 3557007381) (lf 3557007381)) (node (lf 5570650179) (lf 127557845844056) (lf 5570650179) (lf 5570650179)) (lf 1657385143260282928) (lf 1106006)) (node (node (lf 53330676293661) (lf 1130534359494672422) (lf 53330676293661) (lf 53330676293661)) (lf 1062963875027697860) (lf 17248821441) (lf 94565113954348)) (node (node (lf 11068532859376786243596) (lf 7231790286609372577804) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 12765570287955625001034) (lf 3440961) (lf 125356540198966))) (node (node (node (lf 42334217805837) (lf 126450683035734) (lf 42334217805837) (lf 42334217805837)) (node (lf 16644513974) (lf 101166210138144) (lf 16644513974) (lf 16644513974)) (lf 131407143297191) (lf 3539327)) (node (node (lf 270359) (lf 137999044313114) (lf 270359) (lf 270359)) (lf 15369609413) (lf 1859795) (lf 136348502523990)) (node (node (lf 1351717) (lf 1130525564072607792) (lf 1351717) (lf 1351717)) (lf 14027448523) (lf 3326221) (lf 136350985551916)) (node (node (lf 1433647) (lf 8781343810401557757964) (lf 1433647) (lf 1433647)) (lf 6376087639) (lf 3375437) (lf 105560230330426))) (node (node (node (lf 1187975) (lf 137999850315814) (lf 1187975) (lf 1187975)) (node (lf 4362592311) (lf 1044926384021225508) (lf 4362592311) (lf 4362592311)) (lf 893035) (lf 3892740107)) (node (node (lf 87421711769747) (lf 138000118136864) (lf 87421711769747) (lf 87421711769747)) (lf 50032947060803) (lf 16712130791) (lf 918820090991247388)) (node (node (lf 10847144912193109418018) (lf 1130525565012131902) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 114912791199888) (lf 3408169) (lf 7114014772)) (node (node (lf 12819226795) (lf 1044946173620207628) (lf 12819226795) (lf 12819226795)) (lf 141302345441489) (lf 3514795) (lf 123151745499194)))) (node (node (node (node (lf 1335431) (lf 123158993305676) (lf 1335431) (lf 1335431)) (node (lf 3959857203) (lf 101165136347158) (lf 3959857203) (lf 3959857203)) (lf 128108474425541) (lf 3457393)) (node (node (lf 3422773267) (lf 1130488178797658132) (lf 3422773267) (lf 3422773267)) (node (lf 141300197744825) (lf 8191237171017337569328) (lf 141300197744825) (lf 141300197744825)) (lf 7449960527) (lf 9060565050)) (node (node (lf 4228112407) (lf 1130525563267301412) (lf 4228112407) (lf 4228112407)) (lf 44535388872717) (lf 2105533) (lf 10469851164)) (node (node (lf 783720904639398026) (lf 1071978764957499486) (lf 783720904639398026) (lf 783720904639398026)) (lf 66526963769431) (lf 3359035) (lf 125351037190196))) (node (node (node (lf 1368199) (lf 125359358771296) (lf 1368199) (lf 1368199)) (node (lf 105015777091735) (lf 972878684648833046) (lf 105015777091735) (lf 105015777091735)) (lf 13208400242012121219142) (lf 3391869)) (node (node (lf 1237015) (lf 1130496975025029142) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 8191264204709729747014) (lf 14161584323) (lf 14161584323)) (lf 974931) (lf 737291)) (node (node (lf 2885984291) (lf 1130511270018580522) (lf 2885984291) (lf 2885984291)) (lf 1062963875027648652) (lf 3219847) (lf 864785690750566444)) (node (node (lf 130303739125925) (lf 7969660049559096819724) (lf 130303739125925) (lf 130303739125925)) (lf 12765570287405265141786) (lf 3178821) (lf 918834385582129206))) (node (node (node (lf 112710479126669) (lf 126450951569494) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638576050203) (lf 127555160375328) (lf 34638576050203) (lf 34638576050203)) (lf 9076870067985174806694) (lf 10470088732)) (node (node (lf 729121) (lf 1130500273828397082) (lf 729121) (lf 729121)) (lf 1630279) (lf 991349) (lf 9329000538)) (node (node (lf 6778429477) (lf 138001461477438) (lf 6778429477) (lf 6778429477)) (lf 13893198023) (lf 3260687) (lf 1008900880974168108)) (node (node (lf 7449485359) (lf 7010528436916257636364) (lf 7449485359) (lf 7449485359)) (lf 123160269275294) (lf 3342673) (lf 15033172026))) (node (node (node (lf 1302667) (lf 138003608412254) (lf 1302667) (lf 1302667)) (node (lf 96111964126363120197550110) (lf 7969786163542802956324) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 893029) (lf 9060401204)) (node (node (lf 18143888236565) (lf 138001997414432) (lf 18143888236565) (lf 18143888236565)) (lf 99739700883462732043010058) (lf 1693419988264583256) (lf 100066027552796)) (node (node (lf 1035923583015338118) (lf 1130534361507938372) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1728595) (lf 3244331) (lf 105560230330420)) (node (node (lf 16040583343) (lf 7969669061156398088212) (lf 16040583343) (lf 16040583343)) (lf 140752589668560) (lf 3457381) (lf 123152416636986)))) (node (node (node (node (lf 1597579) (lf 136353133035596) (lf 1597579) (lf 1597579)) (node (lf 100067571941522) (lf 6272631657866327261206) (lf 100067571941522) (lf 100067571941522)) (lf 130307766132933) (lf 3391859)) (node (node (lf 12013707411) (lf 1130500273425743892) (lf 12013707411) (lf 12013707411)) (node (lf 9445602264933595545776) (lf 936853188446388286) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16040902830) (lf 12886007872)) (node (node (lf 12819095707) (lf 138001058676774) (lf 12819095707) (lf 12819095707)) (lf 100344827939109294114897932) (lf 7986864191) (lf 1035913683316555804)) (node (node (lf 1417261) (lf 5682263784414951669772) (lf 1417261) (lf 1417261)) (lf 16711950553) (lf 3506491) (lf 1008906378532044854))) (node (node (node (lf 221195) (lf 15301689444) (lf 221195) (lf 221195)) (node (lf 7010591510958326464662) (lf 1044957169407737878) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 128108608643271) (lf 3506557)) (node (node (lf 819742003734659206) (lf 1130511268676403222) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235342531) (lf 8191327260602071187536) (lf 15235342531) (lf 15235342531)) (lf 679987) (lf 868363)) (node (node (lf 11208532131) (lf 1130525563669954602) (lf 11208532131) (lf 11208532131)) (lf 6376005711) (lf 3350935) (lf 105564659515436)) (node (node (lf 103915460010125) (lf 6051207673089068548108) (lf 103915460010125) (lf 103915460010125)) (lf 6510321741) (lf 3211591) (lf 1008906378532306998))) (node (node (node (lf 6346382602072256233604) (lf 125351439925338) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1414164371814563866) (lf 130854232637472) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 16644907236) (lf 94561892663307)) (node (node (lf 50029725442067) (lf 1130514567479771162) (lf 50029725442067) (lf 50029725442067)) (lf 1468229559387799623) (lf 8121147495) (lf 774704901304713244)) (node (node (lf 94569074278532) (lf 138003608961118) (lf 94569074278532) (lf 94569074278532)) (lf 16040714439) (lf 3326231) (lf 1026915280154820652)) (node (node (lf 4228243495) (lf 8781415867995595816972) (lf 4228243495) (lf 4228243495)) (lf 53332690018385) (lf 3490139) (lf 16643981370))) (node (node (node (lf 1433735) (lf 137998104789004) (lf 1433735) (lf 1433735)) (node (lf 105565935550622) (lf 8191327236412815376420) (lf 105565935550622) (lf 105565935550622)) (lf 7315497005) (lf 100062672109579)) (node (node (lf 10478164982626875818004) (lf 138003205521440) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 927853687049044106) (lf 136905775456441) (lf 85767947239452)) (node (node (lf 319525) (lf 138004280164422) (lf 319525) (lf 319525)) (lf 14564352197) (lf 3391789) (lf 15033172020)) (node (node (lf 401453) (lf 127553281196052) (lf 401453) (lf 401453)) (lf 7181475939) (lf 3424615) (lf 12885639232))))))
set_option maxRecDepth 524288 in
private def p22184 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7e401d8bad83ee2eb41424b9586920d145ca4bb5879e23225d9c123046e0a125d8c1f709412ce604e8b38965301c403b8b289717136c5c54baf974223ba5d6c08509412eae19c84a09717085c5c94b89971622bc08588b0821b0424477810b021a235459688b68adb123459b449b8aae15b4035849b02dd14ce2998b8911092ea606788ae974f033c4614ba5819e23025d1c93b15de24e25d0c0cf116d2e7e1818b8f0612014a5b3c139086a05ba38ec8b70ad3032c44e4533834e068c4844133806a031201dcb3703ae14dc01d8b9f006a048c11b827d050a0a1c03c808703de246c05f8b2d11a623b40858b970a26008c04d83071136040449280f708c61c7403583ab0aa224a429983d50ad20f6c099403b807600fc02088d31236047c5b34b9f8a6e2e7645a8b9b819e23b25ccc46312492e5e1a3834b172b2494577892296c301ac5b080bc9727088457f825c972319142cb4b8f80962bbc181888b064625ea5c6c4db04422c1c27c4b8b821a04444674b89834222025c3c925086a25e25c2c8d311be10d457788dc95b713042868adb0c3915162a2852897072b2c2f84b8192f62b3c4c64b7f811a2df6015805e96f718cc2ba4b79821603e4035805316ef1544318854696eb12343fc4b31869e2cc25b9c347069625e229fc5c300d614fc2ad453b8a762dc62aa806a96df01ac16e855516db18842e04b6b826a0672598c04516610b86156839305c12da621a82dc96cf2c440f78b65804206725b1c34706962d364a58aef12912c7623182ad07560bf24a2caef12f9172e04880951672235229bcb370b962c745a6816903e600dc2898235050a05d403b80850212049c08f8025026a04fc08183070a6e23c446b8887121624c44a7894b01f20eac0d286e48a6f25145b185370342068c4404b638306244a4a2c5130206221448488d511de24ec49f81a701f20eac37245cb83e600dc2e5813f128a2c7658e812316bd2d862ae86210aa92d7e45d80cf11e52c760f985130a1e2c725aec4a911c12d6e088811511912d4e23188c296a300fc02088d48b9707cc289850f0b960a0414282350549172e09185cb1166033c47545cb8246172c478890d819e22e22e5cb3703e601145a885cb121a04dc0848085006e06844a28b5296b30e4c05e4b53808a12a44ae85371662256a4a2c23502e924360f9803702ea1d6e11a89328b97144c28881f3008a2d440e28b37001e00840128b39121a01c40428109024e018c02f8307061203d42e5812316a5172e0108b39008207743ad89450306235c4a7894b012a0d341d5846305f6172c0744b458c1e159229bc1dd00820d1c23181910a6e15d24a2c8d1122e2d14489490d83e60a1411a890d030625123adc5130a2207cc5a881c50eb62d5e1428235047a22ea3adc02116720094042812702460c1c45c88b3115e230c46481a108c60eac3ad4b5396a622da5aac5130a1e01c458e4b539262235449f893b03ae00fc5a2c095069a0eac5a24b51828e0672194c13700820ca4191897713120aac0034b4f852a08d413e4b4d8a2614440e481cd009207bc5a5c14103390c961848aef064a0c8c4c0897713260aa45a3899916930d641ec4b47867a045403585510aaa14cc29d85d30b820da41e482da968b03a42b185378a6e2d0e2a9806a966f2cdc4b145cb8aca183c2e54b41808e03c2595cb2b01f201144494b3f8a26143c13e828503d20a9259ec4cd098600d401b824516452cde59b807f16792cde59b8b3d920a2cf40918b3a967b0a1411b8b3b819e233259cc11f16212cde0418b37120a034c06788ad119a026c05f4b37846e2cd64668b33819e24120b4c04902d12cc619183029413012c5044b2f8c7218120b4c1ef033105860b0800f02d12cb602380a301e52cae07a80f701f222b44498b298052017a593c349068a2c964c08aef13112c8e03e807f05092c8609f81748c2f12b42a1c5430c2d2c7e1e383f6963b0a941404b1b887206042564b1989ba149c58bcacd09ed2c56008802502bd2c4e29385458c86151431ac6350a192c4602380f2959f0d741ec427f89ba2b3a13ec27f010609f2587c25d0b2e151431184f895ff2bfc2cb4b0d878204b41f44b0b89be13da584c4dd0a512c1e31285878c72161a2a0c6270a8216bc1454b0589e214b412585068287050c0134b0389d214a22c8c6450b2116262c4828d0a8216ba580c64315ff19142c24afd8446051628681450b112bee05d822e8bb319142ec4af98a8216541174af78c5216220cbc1ed032d2bd624082cf065d2bce1cf852b0a052bc627b837587ce189c31485ea86db0db403a837485ff0aec17f4aef80960d5c15d83068a1314ac2844aed816a00840b24aeb84c6146a574c03905c510fe21f844709a92b9e28685f5028b18a431d41438286051426a4a0986b20c1a4fcca0b13f20e4450443d38c62174a17fc04b06ae0bfa190c04b056a0c821e8c3d3010a0f42190c321069e0bfa572c35105c52b8e286828b0c6e18e42d64ae184ce146a56fc4cb15bb099428d4adb8c8a18d256cc1f103312b5e26b84f9082218942f9c6390be52b56242851a95a70ee41d84ad189ae137422b8489159f13e42938acd8c462b2e322864289f7135c270839b09f52b2626b84e309f52b1e1bd837d004d2b161dc83c906f20eba561c7a9072e1eb227bc4d709ed) (q (ReplayFast.packedGroup 6 0x5fc0c0822b03be04240428083007e23c4475813904ae09dc2d185a50c42183c2b5849b02de30044824b9d819e2e7447a4c1388c624d25cec0cf173601c4041818111e62e744784c11824e23d230fc6390c3e1302607c2e3054e001a604c2871736033c6044c0d8272095c605c19f031d302603880830302083c4784c078a462482602c02f0169300e042808309412f360418077026a04e45e64c01886212925ffc0f900a12ff64a181b112312fee0ed81d1128d2fe6042808306860d1c4be8999089f113c2524bf788c6261a5fac1e3128524263f68b2112112fce06788f89643020c03e8b2092ff113c44b897e97e310c40bb4bef850e083a44bc085010611142524703912e1c0a5f6c0cf12012fae1a68b26969723e457788f6912f225c5a54be58a46250a5f1c60f0b4923ae47781b111d5225e09080850106033c44b4703965a047c45e80830e052f86143819f04112f6e1a2834911862bbc4604b4b823e215a450c947045622e2061c4cd0986034c06788a11176026c01a80c10186048c120490b921624c40248b4a976b2ed447441b1828206c25ebc03501852f2e1838912977f00d409280c0976b095c4a145b98c4216e25d4c5a90b852e7614a820e972701140d98198971707ac2504b7796ee01aa1e9c06b06d20f4c2a84b7d9262095c4a347ed809203c22bdc57b051d06c602481b103351a5e3f68696967f095c0734b23819622824b5c3b906f20f241d84903823e07a4140473581061cd2473c041031d1dde26b8776919707f4147485584da0a2a3e1c0bf0f86047c09080850106215447a88979202148c250890490ab047c04180cf0e062f723e1c7bd017d166631c85988f83183c2bc47bd962202745968bbf112a034c458473580e2083a066c7ed0d2e03343b28902819b033c3b288ca817f02fc06688d7119e060446c88d304762ea2066cbe1019a225c01a809b0e6a020c0604735819a225c04d85130e6a234c0bf88d1005e02d4081808b11cd1d9628082528e6b02fc11d88d88baf175c33fc5a90a9d166e022808b03762df22bdc6270b5d14f61368b8a81e3051c0f6819c819b034c46740bf8f7a02fc2cd80d3112d02fe05f859b019a2efc078415187b60f42078c27104e61f045968bcb179e09a407881510242232429183cb0f8623320a8c50f0a262f2c5e7826910aa0a8a078c7c10cfe2cb4023850f0a262f2c5e78269054622cc3b2815102a61cd4102870301e22c44083805d004602440d987bb060a22dc461819105de15ec00385e50a791c0e596870291ff232429188cc91cf06ec10648e383ce05d2463c4f91133143431286390c6d1f1e167842c8ae7162c30c85728f7b166c4678899165a032c458459b817e03345e58bcf04d2166c596809d162204843de80cf120209c43e08523079624143e1c7c70f851ef646488c704e21ef2463c271079e1f023f6c0d101ae22c234bc8c7019e23fa2cdc597115e034446c88e311ce14041274597806a026c06140cd819a166c457859711ca049434b80c48b2f165c3f947c78a26143c15183f70edf07ac584459b965a033405f859b013a2c440418703810a048446485230b571284466459b819a2cb426583870b36093c5ed459b8fe60e7c3f683d1176903363d080bb0fd902fe06680bf17ba236c2cd80c99146032447a459b8fe6027458881210b2e25ba05fcb3f019a1dbc34b859b017e144c44b8101015e1c0a2cdcb3911b2166c5ce88d68b370a5413e4597879e1fb2066c59b019a053c5c58764819b03342d5859b0b2e1f1c08f828503de1e9414a85130a2207143b2873509b6085c0a98b928f8f1e9414a87c703e607dc5f3803a8f8f1f04142812717c623922cbc0cd17b62f5c47940cd92ae166c3b2887117ba166c2648511042e09742cb86450b0a188c1108223029e055c3e284290eee1f1c28080cd12d51dde26e84f88b3716ac10c859b029e2c8c13e887117261dda591cb2312ae2cfe59f811f11b12c8e42c8b23052a2f9414281f303ee00ec5f38b39017d2fa622c845297cf060446b4be590b2047c0918be19752233a42ccbdd10af033c47a4855808e03cc07885130042003404e815f0376041a01dc03b12391e4e32385db8c72176a2cdc4e904322f943c984db04ba165c2cd85a10c8a18a42da85850b2a193c110822d02ae05b442a88590a51215658184c90a2221543cc8863079e215a42ac85f079e21523ccc45908511e4e3c98b0317c2191a3c9c799079e1e4a5f2c4e909ae13e43128be18c7216645e040bf965a2efc45880d3017d16ae5f082190b55216643283cf10b12f8e1e787bc97c31d9410b85ab84ba165c32285ab17bf080c14546278c52189a2acc55900d52f7646d8b2d117902fe5ee8123165a08dc05f809b112d2f764578b3911292f6e45d8bd9965a23625ebc0c911b22ce44504bd589b603241114bd389b6085c1114bd1860e259a5e6c19d12692f2e1438bcd17952f3e3e78bcd84e209b43d24bcb84de1e825e4c4e7079a14a25e3c21704412f164b3834712e52f0e08f8284965b04745964bc1843209c412e4bbf819e032c44c4bbd83ee2c261aa84a08c8719143218b08961f135c10b8b0e9777235423188de977314dc5ce8181123d2ede1b084a096b307440e9891a8b9724fc49c85cb02322d625cec1f9030200ec0fb8bb3176e08d45ce4bb78302) (ReplayFast.packedGroup 6 0x2dc0918b9f126a25cc0ee806b0aa618cc2e38491163a259a248c70301f61fb45a88b3502122f2c6018973126a07740358085010601f403b8b3a81bb0374248490f83ba22dc49f839309322142248c491024602fc07d8b4f16bd124607a8bcb166a300c05f870301f61fb45a88109126a25cc47a81dd01ee03e403588a31112154c2cd8b290c66243c0cf85350aea124247fcb51164203b404a88fe96432ed412b8b20983b2c844a14c1b966a300c07d8085010601f403b8bf516772cec1834c1986120c0a44ec8ef01ee2272605c30906d12fbe45b887d11662ca45e7c13718152f2e07d87ed18062f2c5e789429797300c5e58bf50e0603ec3f68b51166a04245e6806b0aa618cc2ba825717de063c0cf8c1897df300c5e58bf504ae1c0c07d87ed16a22cd40848bcd00d6155c30785a5017e01c4041807d026a1fb45e6817504522fbc13b4c19817e305e0388c1581060832604c17b041208a4143827697c301ac2ab860f0b4a155431085c10aa618cc2ba82a905ba10c40bb817b026a08a40c78be104ed301e007817697ff0e4c4614bf581f61fb43818be78f862eec4744bdb911a224c1d58bd188c60bf25d0c0fb0fda2e825e7c0fb0fda23bc291893f174304945d04bcd83b62fd25e5cb3518061c0c07d87ed16a20424042808300fa01dc1838bcd1286078c5e54bcd966a1c0c07d87ed16a20424041807d03b62f2e0358b3b8aaa18842e082a7004a2fc416e4b3598060d2c1a48999024a2cd24a8c307127522ee5a7895e8f9f2d3c45d40bf81f602fc3e789470a6e225c4a8490d81f21bea484c13d027611fc56d42f583b6095c001800501da0bd40ca47cf817e254405f80fb112e25544788523129e049448640cd8a46253a05fc0850106128406680fb0a6e23d405f80fb0fda14dc5c280cd0e062d4408485130a1e24142d1806b0aaa233c47782a30c42095c3e785c108c6242205fc0cd120a1c0c07d80cd0a6e1fb45c288f516a2042405f88ef08c6168c03585550c421704484c5a3010a01dc24a88f915de0c1c47b82a705b902fe5a880bf121223ba590c523127d24260848257121215d431985530b4601aa4b1caef130d24260fe81928e6f0e4c5b0449181f61fb449a870316a2021403b8137000e0644153846317a1033610180fb010a020c25085370a1e144c15181ff0fda2e1438185111642033447489430e6e071409f80fb010601f40ba896304762cea066c0fb010a020c03e8077030603340ba8909179e009409f84631795033638180fb0fda2d44084849100d6155c30785a5045209dc24680bf04ae24cc11d80cc964303ec0c18b21019e22f25b9cb7313020d0c4c44b9f92de049445e4b9d8aa201aa5cdcb3112cd1cde14482570e6d2c86487895704762c825c2cbfb03aa24d207dc0850106128407d4b4b92a2110c4a44b2784ae1fba48bc3450692259c24dcaef12c903ee24d812301f623ae47581e103c62482475c92f03be25ca07dc49b02462e6c041807701f624bc4828973133223ac4a1819d028205fc48c48eb8e0623a401f8109164e01ac2a986330aea158c042807100ee095c09c818f033e2cac07380eb00060eac4c48aef060626041848b7911262cc45a3899281f7126c0918b9b0e0603ec494896f11ca23ac49f8257122e0d1c1a58945928a261a48bc8eb127e04e438188e5007e0424042807700d6154c2aa86330c4215d42e0819508c6261c577830712fa0a9c5b448eb810601dc0ce834d828205fc48b40fb8936048c1a680fb180e020c0c088bf82fe242a07dc34d0e0603ec435cbe711a50d361a687030212021403b886b0f86234c45f8b5111aa2eec035846315de0c1c2aa8b8511ba0a9c31088d18b820b7245fc703116306c40bf88d090d703ec43588ed02fe23aa435c34d021200fc03580fb0aa218c42a3849b0246148c01f808300ee24d40cc8b93033e2ffc44445ab8a4624d207dc34d021200fc03585550c4217042a986330b8e15d42b185510c62151c24d8123010a01dc07d8aef06060c1c18482a70b560d94598886b11622da444580f9173d22c601f888301f2014a2d5c077010a126c091834d021200fc03585530c66158c2ba85c701f60c1c1538aef0aaa18842e085ab10d723b45b488f68b57126c03b808502460d34084803f00d6154c31985630aea171c07d83030612154431885d30a4625a41f0836881f700fc1a681090b56148c4908bcd10e2259c1d584630fe6064417d82fd04b2147407d45ab8b5623d22dec4630fe516ae47c825708c60eac3f9449b8936020c03b88b50b5622dc0ce814102fe22ca2d5c49b010a020c2d5849b116a07645cd88c917b62d2c38188af007e21ac08485bd11860eac23187f30a3a0964458806b0aa618cc2b185750b8e064417d82fd01f711fc00182af05622b6c07d80e88b7b021403b8aef06060c1c4608309054e0ad421a88bf05ba16f431885b7058d2e6e24d8703099a130c0938125049222f445788b5030205fc45c88b3036222dc12b8c03119a2e6c0b684950f412e6e24d8125116a060445c8c030e0622bc09388bd02fe22cc0d888b704ae2d2c01f81df02122e6c46684c9098606543fc857508ae18cc577855311860d1c0354b9b824a126c601848d11992d2e0418077026a04e40ce88b68937033c5cd8c0909362e722d1c34706962d2a24dc703119e))) (q (ReplayFast.packedGroup 6 0x73c0f581f703e203ec49a8917128e068c5bb805096570064044454b802600fc288854b00960d6c181830706120a9c15a8337009a25440e781f701f62d1c094495196aa152e1d580e5069b2fcc24840138756095c59580170026006403f8081033a2542072c0e5069a25bc0fb85399766257a1a6c257127e012407881f1031706741a6892881cb00d459580e5025207dc5bc40e5806a2cac1d580e501c2038c01f834916a62e6c1b28355177a03ec4b3804b06060c1c18482a700a6152c2a486210c6614e42a98007031601aa5cdc3ab006a2cac2888b3300960d6c181830706120a9c15a8337009a2de40e781f712fe03ea5bcc3ab16662d561ad84a09667259c0fb8b3296a72d4c1aa8b29176224d25a9c03500d214445a9804b06b60c0c59a8307126a0ad40fb8bb3066e02240458b5496a724ec4b381ef16672ecc4ad4b2b8756095c59580dd009203c40f8819d02822cd45994b3f811a073259ac04903e20674012835b060d2cce2bb89249657095c487c349075600fc487836506aa2ca449d88ef016e012c181830916f2073c2504b2986aa2c860f884a0921f0eac03485110f9e012c1ad8303060e0c2401282a7056a0cdc026890f12fe02dc0f8819c92ff00fc5a3490f839e0754044819d011624c23e7c93b009203c40f88703833a24940a0857782fe244a194c99907262332179c8931662264a07dc96f12d222241d58b9a816f24fc442893d07562cc449d406981f61c0c0428083016e01a446e8aef089e2fd205fc8cd12e6025412b80ec80d301a405b870301f61fb45a88109010a020c3e78127024a0bb460180bf06522bbc179890f0ac618cc2a9857700d5243e07480eb012a095c45e40bf98061f3c092812700d202dc042890f017e215c57785778aee2f1412b87f3092e2cca42bc98111ee2dcc1a080f9171d02fe4878c030106021407d80b70f9e049c176812500d202fc38187ed16a20424038806b0aa618cc2b185750b8e21f44bf8aef16420254076825710ad2c8645e88c305ea2f424bfc96504ae2e92487c2f30f9f03ec3f687cf1806020c04280b705da2cdc0ee80bf11472d3c49947cf980603ec05f80b70f9e01a438187ed16a2042403588a3169e2cdc4bf890f15de1c0c07d87ed16a2042403585530c66171c0348b2117a2256a590c08500fa0b8a4bfc0b712b1243e07d87ed1265228e2a986330b8e15d42b18b510212228c07580e9000621dc12b896512e62bbc5e8896691470424038807701ea21dc43e890f12ca23d457780f701f2259c451888908c600a417d830900c1243e12b8ba50fe62bbc484c52317ed21f648289731656095c0cf80ed0002063a43bcc1d1269156e2ad806a8b47148c4c3459b877a095c23183ab075a0bd40c9819505f221dc28f8908892323241d588c283772604291897c80d302dc07d808501061244093812505da01a41948aef089e15dc06781ba8aef23341a388c28653049448742ed85da076c0ee8965089e25ca176c7ed126a24e42278bcc80d301a42488125024e02dc38180fb0fda2d440848085010601ac2a986330ac615d41768aef089e0bcc19480e7000202540ca8b5311990ca624882f3024e0f1c12b8b2111e90bce07d87ed174223ba176c8c11272259404a8b3e80d321f460180690377168c482406981f61fb405b897f00d2037c07080f5017e1c0c5a8808500e201f407b80f903760d041a38b8f114e22344bc859b1652244c0cf8137031e15dc3108539181d0b8e15382e2837703e403480df01c22c94595889306760bcc176819f0376264c3f3819312320ca42bb86210a7125fe5d18347128521f6248812701f61fb44bf887d112b2f3460f487d892204944bf80e101ea02dc05f870301f61fb45a8810900e201dc03585530c66158c2ba85c7166a2e94577887d120a304447c82f508c60be40c98309009e067c032887e90fb038407a8125017e1c0c07d87ed16a203dc07c80cf112a21f42cd8bee974b03d447b80f701f22294445859b16522f3c4884b3581f61fb45d7497f816e03ec042808312fe1292248c491166a2e7e5f688c8966b12441d5890f15de2c765d388f8921f02dc2b6cba511ed124607d80b70f9e1fb406e870316a20424091812904ae076c035856d0aa618cc2b185751806039c0008195092225f44cc8aef17ed124605b84908f9f021404184a117d625f45fc89628adb03d407d87ed016e0374091812903b6095c3818b51021201ac2a986330aea300c2b6897d1332240457780f701f2261c455889108c62ca40cf81928adb04a4248c3ab0a462c92094c96512de2bbc1d5896681bb2e8c1d5893e816f1c0c07d87ed16a204246018b35016e23a446a8c1b03ba01aa05bcbcb180603ec3f680dd163a1fcc05b8127126a25cc248846312cd02de06e8b1d0fe602dc60187030ada04a206ec0dd016e2f2c59a8c030e0603ec3f68b5102122c743e7806b184204a44878b368f9f02dc5e580bf0e0603ec3f68b510212154c319856301d202543e788bc963b02dc5e58b3518061c0c07d87ed16a2042458e806b173e30860938c1f926a07744b94b9f81f61fb43818129166e07745d74b1d97962c741e3812718222c860678b9e963b02dc05f80fb0e0604a45a788f3019e02dc59a80fb010a020c03e807711920eac59d88c2816f2f2c59a8c030e0603ec3f68b510212) (q (ReplayFast.packedGroup 6 0x4a60ea81df123903ee034836107b102de1158b608027004c05b80fb025203144b782ef85de14ea062c03f0226095c4cc81dd15de25f41a5804b00d615443188547018a253c254898d16620d3c3ad8890818b2bbc4cc897d0696077403585550c4217042b580c5006e154c319857503ce166c16e843102ee04d424a81948b370774002848d032903164cc81dd12fa01a426484c31252115c09c843502de1a54114822b018a2322094c0b701f624fc02580f1125204a402581e503150d360f28b9281f7004c05b898701f625bc1a6853b925222ec29b434d816e0bbe094806903d2240414040fb802602dc4cc8347007e044c0f1806b0aa618cc2b185750b8e03ec3f6893f08c6095c2cd81950002039a07dc013016e26641a3803f0226078c03585530c6615d449480fb127e118c12b8139032903ee05b8929002626641a3803f0226078c03580fb025306044a740fb8092154c31985350aa218c42a380b7007e07945c98199033a22440cf813501bf015402882ef01bb037c00340b7816e004c1a6812901ba058c0ee804b17d6045401f806b0aa218c42a3853b0a6e251c254896911a203ea3adc1a30eb514ee0098beb007e045405b834d025203740b181dd00d6155431085c10aa218c42e9806903ce0b245d2853a923f122c179c04b05e514ee4b48b4f12b9037608a803f0a76079c06e453b83b614ec06ec52301b90bce16e82df054e0f24605830481bb2fac0ed806b0aaa18842e085510c62174c2a38aef1302255406e804b05e6264c468c1a3069e1d6e60c80548a77148c03482c917d601ac2aa86210b82154431885d315de260406e89928253004c1a6853b0eb6058c0258087060e0a9c0e78aef17d6045401f806b0aaa18842e0812903d225445b78435007504a6009816302522da4490475b8096021c18382a7039e2bbc5f58115007e01ac29185550c4217045f58981079e0b6a29dc0b7002614ec0b181dd069a2bbc5f58115007e01ac2a885550c6218842e9897f0eb6254201dc03b123d1d6e2b585c1009603743ad834f060e0a9c24788d092ff004c5f5803f022a02dc29d816303ba01ac2aa86210ad617042a886310ba60d345778069059225fc5d2caef00d20374595c96505020a544ac497f8eb625ea4b9c069064b24841928280926f08a414242c980960b223adc1dd00d2249c4b48139086a0a14114816e8a77004c1a680b7022a00fc291853a8e3f0ad42dbc08b066d14ee0ed8beb00d615442aa86310c42174c2e08bef15de26040258beb00d203744c982c9869e023c595830681bb012c1e783cb05b60da41538309060902de03480b701ba1fb449a81f30eb60a1206ec0b701ba0b240f781e50a6724840c089468593037400980b702c60d3403482c911d6075c0f08281123a0c9614a891e8593012c0ce8025060a0c240a08199033e130c57784c908ae2fac08a803f00d61544318854700aa2e9402e848d091e2dd4070871e82c72cdc4b940dd816e0d34577801317d6045401f8943123624d40f081630a7603720b1c0b7126a07a45bb40dd8aba01a414282290b9622dc5d98932816f0d34025801317d6045401f85130a220c9404381cf06060c1c184802500220a9c15a8bcf0fda079c06e8937126225fc05b806b009a15440e486310a8e16dc02a82c90a6610340b14bcf864a2f3c0f280130a462fbe4978bed830225525e7c01317c90c9600983250fda2f925e5c4a912610c96009826911d60d345f58115007e01ac2a886310a8e148c1924ba5910605fc4404325809600fc0348943033206740cf8025060a0c24192805511250d361d5834d174a259c0f981e901c92e961d5801309210d3600983ab131201a42918967050a2e9411e834c974f12a44a54ba580d22494291896705022e860c0895b052a252a248c5231311004e009849117422d52248c01317422c240098491174307ac0fa8b9f929e2e6e0c0892889231244250453986760ab416e44918026261c4c6807b06be25f45cd896f031624fc248853916b5124603482850026261c156833b09222de2480c29512bd12464c3833b007e1704310855500d60764494823d1202033c2484b9b80260d7c4be82ad00f60cec01f8113031624fc0ed806b0aaa18842e08b7985ba2d1e218849e831703c40c54013802607d40f581cf010e01e41d58115007e2d1c5778307054e1274218895116df0d245b74b7792622d4e0c0891a968f07d40f580e4967f249c599c18112992546491870383022522072c94b03022492009cb090942004c07283ab0a1e0d7c1ad8979166612441c983cb07ee1faa072cb0901c9152e024819d002e2cfa072cb5501ca076c4a883ab022a004c01f84911306025419f806b0aa2154c2aa86310c6618842e985630aea170407384a113060cfc03d808100ea0d7c4bc890f0e06063a072c3ab01ca152c025835b00320c1a4a8cb0912a12cfe2898511009206640ce808902822cfa4a8c0350026152c0ed8b55094200fc1d58983022a0cfc03585550c4217042a986330aea158c2a886310ba600d4034807b00ea0d7c4bc890f031e1c0c07380910181243e09a800502720b745f889248e0703d4288819f0e06017c032802d065d1c0e4c1833f111a013c1e583688a970eac0728b35121e2e8a072c93b009203c4381401381ca2e7c07080e3007e004c2a5836512a2) (ReplayFast.packedGroup 6 0x23ac1b1806b0aa618cc2b185c30316020400980690135062e01f811300d6154c3198563010e01ec00980db11fe062c0d88393116605fc45a45c38aaa18842e085530c66158c2a886310ba6044c03d833d002600fc16d82df054e000c18280ed01d20c2412b83690b3604b421a88ec8b6f044c043808100f60cf401f80690b8616dc03581db03be24a448d8393033a22d401080c08b870d6c089808700f60cf401f85d500d6076c0ef87cf12360ab41a6819905b6220c0cf85c3062219fc02a45d58aa6155431986210ac6170428f82da8b6f0d6c043833d0aa6155431986210ac6170428f8b788a93020404dc0c10226021c03d803f0042024404d819d01da03a412b889c8a3f044c009803f00060ab407682570f9d01465d881628027004c034805107b1113e06d810b171223d4071c23d0509019e025830680a3019c009835d06c2058c02883ed01c60c96254894881c701a4043806700260d74595805180ce004c1b0835300a225a4071894d0a6e064e0c0892681c701a4043806700260d4c028896905020a544ae405180ce004c1b081630326014429b84a9128d014600983610326019c0b1805103ba0d641ae8339007e1324261845701ca075c03580e3091e2dd20ebc5550c42170422785388327019c009835903ae064c4b38b4f12b5064e192806700260d840b1805103ba01d4043803f08c6064c24787f8832710c429c85bf041a18cc0cf857503250c960eb801306b2021c0338069064a259c142823d16390c9619c803f00ce004c1b0816300a20774071806b0aaa18842e08b3283af019c009805106b2021c03481d7064a259c140829512b50c96009836109860d74264845700ce058c043806908c61fe421a832483af019c009836102c601440ee83590672021c01f806901c601ac2aa86210b8215ac4b98139086a14e40b7893712cd0146009836100ce01440eb87ed0a6e24d20ebc01306c20d4c028806702c60d641ae83390992130c22b8bcb03ae038c5ba844f886a12a448e41d7821a244c5d3410d83ae078448e405180ce01443f688a312690146033801306c2058c1ac835d06a60ce401f84c90986115c227886f0a3e01441a6891b03c22404086853e80a30144085887e8a3f1444026831106661f9c24a87e4889f019c0098339010e00fc03480e301c2147c2278051069a24d4140829512650146033801306c2058c1ac8339110a0144441451f80ce004c1b0816306b20ce449d892500a30784028444f8622014c2a486330baa0542219cacf11ed0fb61a9835d12f50f5601b81e701110eb61ac8257030e09a4289850f0a222e2c59f8b3103920a8c1d6873904021f221d6c51301b6040c443890d11e1019e00980691692019a00cc04b060e0ad400c83030a22079c16485b70111019e009806900ce0ce41ec413d83ea113a09bc06906720f541a1833d13060fb447c80d71309019e34a81db0226004c01f806900d6154c31985630aea171c09b813d00ce2e4a09ec137002601a409e83d8874f079c25042f983022d2a09ec35d06c2260209bc01300d20f6434a81db007e044c03585530c66158c2ba85c71102019c21980370aaa18842e082570026021c1a98983121e063c0cf8ba701cf01d4043820c80cf095c0ed8113007e0eb41d382f508c60be40ca869b03260c2423f8001026e04f409d819f0a3e039c07a804f15b621a4436802b00cd10ce440848905ae1a540ed803f022601ac2a986330b8e15d42b182570992130c22b843310df2e1c5ba44338912130c16b84c908ae095c0ed8113007e0eb41d382f508c60be40ca87f9032611fc09c813d027610cc4378ada9103004c5aa888113120d844bfc1f5094122060098069110225fa5aacbb716aa0392302c6050c722f3e3238524976f004c5e781e712fe2edc4c4497f806e1a540ed803f022601ac2aa86210b82154c31985750aa218c42e98257002601a44bf853902a210c418482f10622301c34d819307b2067c03a836100c6224a5e7c01316aa26241b08b8a96ab1a540ed803f022601ac2a986330aea154431885d304ae004c4bf806902a20bc40ca83d902720d84497497f80d20f64381c35306c2264a0a8c15106d11a5600987030d2922ee175826901b6144c2878ba306960cf44a1893d16622d54442810303d623bc15180f912620a24382470380d22d2234ac01300d203ec45d869503c6044c009803f00d201ac2aa86210b821c0c3f6893b12fe2e965d28bb297972f2c49e4bb380d20f625d2c7ed06a624f4599c48f0a711c0e34a81e30226004c5b4805116661c0a5c9cacf12f11c0e009870316df01a456789228e0701a456787029667078c08980e5122700fc03480dd123a04d4440c08707b104d6024819d0282037e0c1890681bb01ac2aa86210b8201a421a853907b20d4c5994051809200fc035801300d207940d8834d033206740cf813500a22b3c4bc85530c6614d42a886310a8e00fc06f888a80a300fc03585530c6614d42a886310a8e03740bf892500a2220a06ec5530c6614d42a886310a8e00fc489888100a30ab406e805096d3078c01f811300d6155431085c100d224ec48d890112ff2b3c49c490180d210d429c893d11a30d4c1ec4695802603ec34a48bb959e2dca34ac943009203c44978bed0b37250c02480f1125e05fc5fe453b86860cf449d8b291305)))) (q (q (ReplayFast.packedGroup 6 0x1fb40a88895002600fc03582d90aa618cc2e3851f12de058c1ac8967055a21fa28fc0550fda054444a803f00d6155c30785a50aaa18842e085530c6615d42b182d900ea079c01b80130936095c076800300020b740c78431033e302224dc7ed127e0d642aa86210b821fb42cd8ba512750b660a88055002600fc034806b0aaa18842e082d902c6126c063c0c712ad126e45e839310a2125416f42d980260b64139c5230b35031e01b823b11c60084063415180aa1fb4009803f06c20d6c1af81bb02a22594439893912fa25e412b81db0fe601ac23084650a42154c31985630aea171c07580ed05ea06c60d882f68377044c08a896e82a30d6c1b080550fda00fc0dd815100d623d40ed88ee83770d9402a87ed002600fc28783f702a201ac0dd83e112de076c49f41bb8fde21740c682731269054602a81e701872d1c04dc5550c4217042a986330ac614e416e851f12cd0156034805503d20a0414a80c311e50156009809b00aa0ce45c58bc50376126a02ac055013625a4034815111a225ba0a8c055013625a404788711242004c01f8069022a05445c588eb02c601ac2a986330ac615d42e381bb12ca00e4577896705fa02240f289350272118c5e887f303220bec00182af0562096428e847f01d215261e18ada85fb012460986d68377058c49084c909860b5c2ea415180aa026c4b4892100261324261835106aa19fc4b2409b80d2026c19c83d902a105be19c801301b6144c5b9897b1662040c42b870e82a305445f5899906960d1c4b181ba82a30ce45c5409b813601545d980130992130c1a9835d06c21c0c1f685d5124d026e04d8b8b10da044c01f805501362e2c475806b002605bc16b8aef05fa054412b89090fe5054601c80690a46263449f808f02a10bf6089803f00d6154c31985c70aea158c00989930b362c94047825702720bd417b869301d6063c184804f01ea067c032889282df23ac02a80130992130c22b81bb0b86154c31985750ac6044c009803f1326166c047825710fa03aa04dc055013623ac0b781bb06a20b8e4c68523132505be26484c305ae115c4368113007e01ac2aa86210ad6021c03d801305c610d43f8825704e2148c49f8b6b02dd0b8e089803f00d6154c31985c70aea158c009899910f2264c2cd834f0922095c17a87f301d603b417b846108ca14840d8c3c30132025c56d409b810e044c02a8013007e01a41ad835506be260c4c6892712f6077c03585530aaa18cc31085630b822d1c17085491189015602a809b06722eca04dc09b1242015403483d9002600fc1ae836106b225940b18967086a0ab429c887f0b7e062e31985c68137026c19c833d06820cec5c58b2481370154034809b07b1054602481e5011102fe02583028137044c02a8013007e0d741b0835911d601ac2a885530c6218cc2e985c70136248c492892f055a0bf40a8409b807e044c03585530c66171c2ba856309860d84264835d08ae0d640408013013625e43e7818b05ed026e01f811300d6154c3198563002601a404d825701da1fc40488095086a0304466409b807e044c03585550c4217042cd8b69086a06c429c857680ab004c01f809b00aa168c05f896f12ca045401c8aef12ce2e2c475816300d6154c31985c705c621fa2d1c33f0676251205fc05501362e2c47581bb15de00fc089806b0aa618cc2e3801311021f942d18113007e004c2a986330ac6095c0768091007201a406080be910300e417147e58aa618cc2e38013007e22042cd40558136004c01f807b010e0ce43f2896f10e2259408a8aef06be259c475816300d615442a986310c66151c2b185750b8e21fc0018005055e0ac40768055126a0964231819105f6147423f834d861a2b6a02ac34d033222240cf831100a921fe5e882f7126a0c441a688888fcb0ce404d8013007e044c3f288eb00d6154c31985c703762bbc3fc887f1102168e5e885a29103148c4c3893f05ee0d34188889090ff026c00987e5067200fc08988eb00d606ec2a986330ac621b42aa86210ad602041538003000a03b4172843104e205ba3fcc5530c6615d42b18113007e2c942cd82f50ff121b649488698a4624ba3fcc5530c66171c2b18113067201d403d8013007e2c942cd82f704ae0c24185831101d625dc44980f5005a01823f2c1130672021c03d803f06b60d7c4bc892303be01ac2a885530c6218cc2a385630aea171c3e782f705ea24e41a681991116067c02a47cf83be01d403d803f06120c2c188897511160d340168939181a018a0c5c113007e0bd449c817f0362244204dc0130992130c16b809b1716115c0c5869b9242170c0b1418b81362e2c475833d007e044c0c5806a85fb2f44188891b069a220a16cc2570fa9062e19e82d71716155431085c10316154c31985c70ac6044c26184c908ae1a5416c804b060e0a9c24782dc85b30d9428783f7067a0b5c009803f05b20b745c3848b05f91a561b2850f07ee004c4cc89050b360f8459342d9802600fc00182ad05b203a447c812d10b5062e16b82db05be0a9c1568067170e262204dc2d700261324261809b12de248408a818b0cff058c2eac4570b8710d424688628317021c19e8013007e0d6c4b382ad031616de5a38538831716fc2e086330c42171c2aa82f700d60c440ec8889069a24d204dc33d05ae0d9401f81130b6e) (q (ReplayFast.packedGroup 6 0x95c07141d3807602f409e849d094207c400c89510886250209ec35f0302248a05ec01912920d7c09e891d00ab0be424e403b8032004c26484c305ae015401d8537166e115c25485c3123900ee01d806904b201540e987ed0026006405e41d38032015401d806907b205440c6c4a9074d05464a3810d819a255202ac03b176200ec4bf806904b2006401f805517f601ac2a986330ac615d404d80e3018f095c061c1811241026e01f801917f601ac2a986330ac6061c009806916fa1a3c0768091012a0c8202ac01900aa026c09481d31241026e02a803b007e01ac5a98b3503e2300404d40558032251c4988b3503e2031a01dc019002600ec3f680550a6e030c086811301c90436009801900761fb402a8537017b030c44a803f00d6154c31985630aea02f4071825701cb12a40b140e3802600fc076800103fe063a061cb7d0a3e255205ec9310952250a02ac03b010e01a41b080550376038c5ad405586b60d8401d87ed010e0064009806900aa0a141148235047a030c05e81d101be21440c687e8817b00fc03585550c4217042ae80bd12be0bbc5ff40df929e0e4c45c40c385ae24fc49d88b7055a172c1c9855f17520b6a02ac35b010e006401f80c306b600ec3f68087003200fc49a893103aa015201dc2d70032004c26484c301be115c01d8113022a058c254891d129e0b6421a835910c6118c072403b8032037c0868087007e01a403581510aaa18842b581d7050a2cdc1148b670075075e00c80df021a05440c3803f00d60b5c26184c908ae004c0ee83ed030224a4490892f06b2095c0eb886e87db0b5c26184c908ae24745be8955086a1fc20eec01903ba0604434892083bb251c2918954821b23ac0868b3682a3006404380df02a207721d3c181125d05462548bee81bf00641b080df022a2e7a06fc01901be061c0a88b5903b224720a8c069010e0544140835b05de2e8449242ef807e01ac2aa86210b8216da06fc08700f6006401f8b77033a050417783a703a6037a1d3c08700320772190c0c111710bbe043835b00d6155431085c105b2127c21881810a72249216cc08703bb22fc48e415186b6021c00c8533018f006401f812900a9030e5fd8055818601aa00cc01300d2015401b87ed03ce031c19c815103ba128416c8163068e00640478089092e1b5a16ccbeb002601a41768273959e05ba0eec1510672079c16b834300320b245c58b72803300644c1415186720cf41a0833b164a04f400c8978818f01540f3806905b2031c02a81e70fda00dc00980db00d2144c0a881dd050a08f417784a1166e2ebc139808f0592022402286d70206118c32c88f901f22232177c27306a215b2139c8fd019e23120eec151018e01540f387ed006e004c03481b1094209cc1d3844f03b909ce4b48163011e0b2428e808883bb16ac4a141b187da062c0d881dd0a460bb20eec96906a225920d8c18b13260d444c0418b86aa0d7c4bd415180aa079c009806903620a14114815117162cdc190827307b20bba0a8c1b100aa01a40f38285047a08a406387ed002600fc0a88b37064209cc177835306b224f44c181dd03150c860d8805500d2079c142823d018e1fb4009803f118a22dc16481dd1186062e03582af0316154a139c03f012a0e4c428849916c1054601f850f06c20d5418783f7127a23140a88095072621440c68b608363031c02a81e70fda004c01f80690362128444a806b0aa618cc2e383210b4a01540f380c70362128401b801300d209cc227c2570d26148c044808f132506c606380550fda00fc0d8830f112a01ac227896906a625ba227c5530c66171c063830f00aa1fb4009803f093603141a983590e060abc4c1430f86c20d544c641b1818e01540f387ed002600fc03481b1112a01ac2a986330b8e0c3c190c93512d2058c16482af12cd0c3e01f806b0aa618cc2e385750ac601d4063805503ce00dc009827304ae1fcc5f080ed01d6148c29089770006000404c809710f2264c190818f092211d4232854905ed06c601f835b06aa260c4b48875127a0ab40ed825700d61fcc2a9846108ca148431985630b8e03b40d880ea818f01540f38069018e0b66089844e84b30f640dd40c7818e015403481e705b1031e063805500d20c3c12c897f074e25bc56789648a3b0bf44b343a78fda004c03483d905db25f449f899915de095c2de898684b300fc063805503ce0c3c176806b0aa618cc2e387ed00260e9c28e8871126a058c4b28aef04b2259a187c0c700aa1fb4009803f00d215dc187889500d6154c31985c70b4a24d40b182af0032259a2d2c5530c66171c02a87ed00d2166e1ec80c5802600fc4cc893f018a0abc4c34577818e01540f387ed006e004c01f83a7112a01ac2a986330b8e147449a8163055e259c0258b3a8a3b0f1c2918694874f031c187c3a700a9031e02a81e700d2031c16cc285169e08f45af42b186be2562157c2ad17a102f616d8003055a02f446141518fde0f343f440c7818e054408981bb06ba25920a8c0c700aa1fb40a88895002600fc03585530c66171c16c8871126a25940b18aef06ba259c4b7825988c621fc3f982fb055e0ac412c851d061a0c3c56d42d980aa1fb40a88895007e01ac06380130ff2148c16c82570a3f12343f942d9927e0d7449c40c780aa01a416c81130222031c45e42d980aa) (ReplayFast.packedGroup 6 0x3ae46480cb1155030e5e680010f86030c072804100d615442aa86310c42174c2e08369123e0f2446680b7816e24ba072c943086a246a061cbcd17ca010406140e380021f0c47480e30fda0392071c00111d21f0c46980e301cb2eec1ac80c681c7000445840cd8002032647480c78a462392061c06b0aa2155431886210ba61704179403b8076000442c409781e602740644093808e2d040798015013a024c044403b83d61284000836100320d7c1ad833900f600ec0ed876f03d601a4061809711c22cb407988c5013a031606588a881870004034809b91ba2cb407988c1013a026606588a4812f0004034801311be2cb407988c3013a019606588a680771dbc01d87ed00c9024e045810680cb000446a8051965a22dc023806901e602742b4403b971607ac000807b06b60d841af80650076014400c81df00860ce40f5800100d6155431085c1002623841878b47165a0b84462403b800201a446e803b12710196000806911a600ec48d4051800201a446f893b00772d940794019822e046c4648b2d11c9004e5a38003808614fc29c4001803200040018013166e14dc0288181172d004e001800106722ec2001c0010032004c289850f00060194028803b04ae1fcc24b82a3120a0a243e6403b8002019401d8bc502c62bbc1a5816e80cb000403281f517550196000833900d2019448b83d912dd019604980650006006400980690a26143c12b809705461f341448432812f025c5cd8064812f000403281811729024e04980650006000400980db0a260d0c04b896711ea2cc4081888901f21c3a04bc00106920d0c01d80190026095c04b83ad026d025e0c385130a22261c59881c91122068c39e40938006000401d806912d2024c4bd8aef13060d145c0409380020ce44bf803b06860d244c183ad13190196000833912fe00644a38003000201a40328949169a0d140714065800200ec00c83430692252c1d6894e8007000401d801900d2000c5f5805100ca0d2c1a38273128901964a1804901e20e9a028cb6312a9000e0008003126a01445d1834501f624fa028c8bb0a75000e19c8b2080030064028800100062ee2002caef08ad000e00081f7007601a414280510006074404d8b09045200fc493823d12fe23140c5830f012a044439b400380a200ec0008bbd127a012407881928003014401d8019002600fc0348099012e1fb45c2806b0aa618cc2b185750b8e030c06380c5000225a40b1896515de259c17e846317a20bec0018005061203a40c880f5033e068c444808d00c900060d88b85013200fc12b87f30d2603b407580cd0002024c07a818f033e068c0d08b8f01ca148c2318b9305d9031606380c30076026401f80510032025c3f68b8500d6154c31985c70aa218c42a38013018a25a40b182af12ce012c598834f0eb62222062c0c7018600ec04c803f00a2006404b87ed170a01ac2a986330b8e15d42b1801300d2095c34980ed01d6000c000809301ea063c0cf81a30342033406280e50a46166a072c8ad1126246401780e4818b004c12b8693007e01d41a9834f018a2f6c291805f115a00bc48c40cd8fe612344c940c78076025c3f68013018e06c449c8941006e112417340c7818e025c06180690fda0f6443b40c7812e1fb401d893d126a030c4a18099007e014400c8b8500d6154c31985c706a6148c06240c38076026401f80510032025c3f68b8500d6154c31985750ac607d406180c712d20d54252844512e1031e0fa803b002600fc12b869301da03ac000809301ea063c0cf81a303422c24454888f122a25fc017807500bd030e0fa87ed127a0d542528445128102f65cc892e812f014406180bd012e026c4978b6f019902f604b805105ae02f406384c30992115c00c80130fe61fc424a8bee81cb023402f40bd8986025c26482d708ae004c34d809700a2026c497891b017a2ecc066c523125102f60438134813706040284097812e0266089810b11e9025e04c809700322fec0288013007e01ac2a986330ac615d40c0892104ae1a4c07680eb000203d40c7819f034606844418b7f120d0266028809716522d4a04bc0510076064a028c03b0032004c034894d012e01444aa809912922d341a8809b017a24c204dc1ef0a95026629b891d12aa144c26484c30a220b5c21a845710c61fc40bf8099030e118c0c4894b0eb22cc40e44099926207bc4854051812e09a401d8019129a12241aa8050812f006404b803b129a05441a98bb2812f00644a3811300762534594809b126100ee01d833d06820cec2d180fb164900ee04b8099166e12a401d8019012e026429b8b37064a033448e40e3959e253a066c0cd126207bc45f40cd95de252c00980bd88c620ca04cc0990952025c06687ed112a00fc04c80e5022601ac2a986330aea158c06d80bc819b026404b818c817b250c5da80e28133006404b803b128e25244aa80991766033204cc01906ba033204bc03b00d2025c0fb8285013225fc11a82b08133006404c813d176102664a4835f1761025e01d8019002600fc05e81d30fda25fc5c2836106b60d7c0dd887312f225f44b2893900d6095c2a987f30c66118423285210ac615d42e382f501da0bdc04c80970699074e01d80bd00d204f412c803b017a04f400c81d300aa24820e9c03f007602f40ea806b0aa618cc2ba856303a6))) (q (ReplayFast.packedGroup 6 0x113426a42bf857e0af426a42fb811e083a14ac021016909ee14d851a846f048c0f48295046e09ea17cc3b9021d0bde0f5820c85eb023c1b742f3842e096a177c31700a50bb616a802502c90ba611085870b5a0a2a173c4230a02117a0e0c07300e20a020dfc1c1037e146a14bc2970a350b961598ae8838f009416a41c3838e14640e142e388ee04d2170c1f705010ae62e98368856f0ae415b84d485b707dc14142d9826e062c1f342478a02117211fc23f098e091a16bc57917c609da164c4e3161d0ac60178aec855f00bc0af42a789b2104a0c8c041032103a601f80e881db00fc076428980860bda029c03d00a5089626d82248447136c111422789b6089a110c4db044106560208194850b135c27c427389ae13f212cc4d9082908f626c840e83e3136420841dd8c5217fa0ebc6290b29074e314857083a318a42fa41358c7204d20ddc6390ba106c631c857e833b18c45ce419b8c6217120ccc5b50b65065e2da85a0832716d42c7418f8b6a160a0c6c5b50acd062e2f785ec82f717bc2ef41798c3218220bbc6190c0105d630c85f6821b1914086416f8c8a180a0b1c6450bf505462d485ba827b190428641378c7e143209ac6370a1904a631e850c821f18ec286410d8c3a130207dc5e3078903e601b88e281e7136c5e340f18092065a075c03915c9018e022806281cb00dc0ba40e380960c0206fc04b0609037601b8178819b00dc0bb40c9806e05ea063c049033903160248198818701240cd4061808a018202fc04500bd030601a80c0817b00e417340b78902146a04dc58b013318642c040978a5e024e1318ad480d700e417440698f821592032c5e50b4d01562d485cc80a301c403a83d88077012456c401983e21292009c55700d5001e04783530111000e044801b01810006001800700022ce4001806903e60a1411a8b23000601a40f98b568003000c003806903e60a1411a800111b1001e06180130006000403484cd098607a41408285052a2f6412240038002216401d800100d2000c00380370fda02dc028801915de012c175800100d201545928b4d11ba03cc0118307069e12a44bd4055809601a4032805501e6008c04e8307069e0d6408680eb0952025a02ac00100d222bc5a888e9069601ac2aa86210b82015403382a705b60e4c1ec88e480cb01a4596805500ce008c0604055800223a446b834f16b901461ad897e80332d2400c400780062bbc025800100d2026c01d8003000e012c034801301e6008c18380bd069e0d641714007800201a41ad806700462c444354003800601443f68135008e01a4079809d165a019400180510fda04d4023806901e602740118b2d000e00043e187ed019a00dc4c0899b08920b92028c03b0026011c03480f3013a2cb402881810189014645c80cb113d001e00180070fda032409a4007800600ec00088eb000e015400c8051017a03e202ac03b000623ac003804700d203cc04e8021165a01541ec800311d600ec0038047165a01a4079809d018a000c01d88eb000e2cb4023806901e6024416b8b730302252c45088b901be010c5b04055810e0392003c2d716e6000447488df11a6001c08788ce800f010c00080dd018d000e001897f0076000c0038055008e01a407980150046024c49182e9088624aa049c03b0006001c02a8047165a01a40798015013a008c04c82f905d10156000805511a5001e001897f0006024c59680510076011c03480f3013a12840f8800700c90146000806907b20062003c2ad0686010c094804700d203cc04e8b2d00d6154c319853500a2001c062c8b50196226a003c04700d203cc0488139000d024e001897f0076004e000886a800700ec034807b06be024c59680f3013a026401d808700f601a404980f30042067405b809d165a00041b0801906aa020400981770862111400140b797f62e1449840038006263a009c07b00d200ec04980f3013a2cb41aa80970026019204bc0c51189004e19c803b025200041b08019010e004a049c00106c200641aa835f0672021c46b88df11c223740ea801280770004034803b11b62f740238096807700ec034851101c602dc3f681e7012603ec09a836500960c0c183871f07a902de071800100d202dc078804b15de0c1c46e802301e503c601d80e300d203c404981e50193011c03480f3013a2cb40648065008e01a4079809d165a00043e180cd88c61c72064c04700d203cc04e8b2d01d502de071806907b200ec071800100d202dc025830700462c4406440b780760b5c47580e300021f0c0348b73019a024c0f28c1d00822424023806901e6024459680010032233419480b68127144c049413580022f9a07dc0010f8601a447088e905922eea07cc08700f600043e1806906a61c0c1ac88e1130603cc2318021033a24f2072c19d01c903c600087c311d2234c4588bba8133026446040e580021f0c38e80eb08c60192071c03b01c6030e03487bc817b021c03d806901e600840ce809d165a00043e180c306b202f408b88cd1186118c45b40bd979a00043e1800301ca02f421a80eb919a032c45640038672000c032c0651185030e59684c305ae132422b808700f601a40798021033a2f3404e809100460d9419c80010f8600641b18305061203ac0618877008201ac2a886310ba60da41f080f109162412078c3cd109d) (q (ReplayFast.packedGroup 6 0x11dc25a437186a60dc2310c4770c4112de24684b681db0454076421188de08421dbc379076d0eb61dc83ac84ff135c13f42a788e20a9a2bfc46f0afd18de01f804104c10d3633a834d0d7d18ce0568226869b010c020834d07a918c609f80e4869b11b426d834c8c53010c02083d48c43055c0f8461d83f20a9230cc48d0955185e1c284c50a050ff60aa847d07f9183e0f380c88c1304fc06e4607868213da254c4b1095209ca302c46f08f211dc42545ff891e123442141d183a212b2055c0ab1621102e20580268bf713742ff40f1828e03c22f2c5e5030217ea24fc49f0dbe055c373449f82a6055437a449d893a021c24f4603891e149c32481d703ba08b425e84388c03034c50c45ff962e14921f7c3ef0a3517ee0bf8a748bef13141c345f5899e0e2a2f7c273095212aa14ec403084d09ee14e827a8bc7064c11345c7850a2c1c11145c589521dda2dcc52f07e916a651981811459168e263877685f70a6c17d45958aca2f4a2c4c3ff08e207c22b4c4030851117e22f845d080610b229fc587044d140626e852487cb121402e833685b71894115c587044107860ab80f282cf15a413940b98b8e16542808167006e00d42d380ad017208fc13486830d3e16e4339858917a502e603e81670b8e165428085a3007200dc01a86510b7219ec52d8a4f142e0cf411580b90176296416d8a5f03c214fc1f2459582ce171c01b85c5019e032c34f867313fe0e0c2d482270b0e16b42ca828e8b8b059c2dc808100fa00d41eb8a1a8b53053c0ab81530d7616a433345a7806a17120b3c0350b8e169c280803702ce08fc59e82690a5a0e5435c86af0ce6136c2738bc90c9a062c586865704ca146c23686b50b6b0ee42a241678002171c2d385010a5a168c35c867b0d5e02ec2da85e30d7617bc132851b02ce0d9c35641678ce600d40b384851446056433345ef8d7200d432b812d142d16d601b80351455169e2d3857789e2092c2bb45a78cf600d42da80370b4e28ba2e5c55f02c9169e33980350012005c0b686bd09de169c35d816502ae289a2e3c0350b9617bc582867b0b8e1abc05d8a3c8bbb05fc2ee45ef8b9616e42e38a648bdb00dc01a80d101ae284a174c21505d117ae101828e8bcf0e4450e45e594d6060c54245e388b216aa2efc55d0441177601a85d5944a033c52545d1806e00d42e6ca2d019e29422e5c6af0b930e6435c45a38b8e168c01a8039010201bc1b98abf14762ae41c886ae8b8f020403e83d68b47020403e83d70b4517162e280cf01a627d22e2c9fb0196285a2d1c5a30a0217140678a668b8b00d451f446b88d6179a2e1c48f0a4917061378b030b7f0a2c2dec1990c9d059e0048017090212140b345bb84ce12422dcc6b902621a7a2dbcaf70bd516d605d86ae8b6701fc037820e8b5f06040bf8a728b5719ec0b686bc8b53120c21745a7807200dc2d2c40308a9168e554808100de0dca2d0c4cf09a60532185c33b06160a2416385b90b9101ae1af806a8b37295c2cac18114a503b61d580ec85870b0c26a458f82f21772001c0350005160e2978aea8b0313c422d8502897712f4112423d87fe08f225ac4bb02ea07c425a84bd050a2c1c11244bb8b1618ac11284b9050912de23783cb0b0212ec25b860508cd07de59b81f7093d16061e5846f04221602224c477091a0ffc22484668b030ee41e583ae8aff122c20084668393099c242805d039115e614f81f90959051626d814483a3074430a45778a5a14122bac0ad044915c60d389d48adb09940814137826e0fa22b5c625050915a6312858717a5159e1118565832618bc27b456387860ef4362455f8906146a290c045009207240e184830a4115760ba858a8aaf085405782228aab0854111455389ae09c413f4145828a03ca2a8c6250b0e03ca2a5c4e30a93135c463454784ca14da29dc3ff03e114e62768afa8a6f01140238102803b002c00e815e887b10f426a45358252150c25545338c2e04a2290c00b003a059228fcaf90c91141e0c985068a3b01e4036820c8a1f150c094450d89ae0ca2283c62f050913f60168062829305240a584d486e30f5c038837087cb10d416f43df87be2af41f08a6087bf0f7c1f28a6289f3139429344cd86be02f2263c6430c450a9e1ff82a6898312b4254c5430c5512963c983b083df09342834137831604da044c04903de022224dc1f301c902a60548b10893300cc013435789e6135215dc357057508460bd864d0bba05e42468467096a1492105c21100e6082a24bcaf70b5d124602e810688d72b2c29243fd87fa07c2232c18b0c991186296851a889f1234293444d899e109a225c17907a90aee15d806a889308f4219c1d10c0d105626d8128882704a42a184b088230234031440f8c4a1dda1dbc3cf076d0f5623783d484bf09b412f43ed842a09bc11743d5891a11aa1e2c16f0b9d0ece2038026875b0f2c1d943a783de0a0218ec36708f20c721b1c407080a009a1aec043008211bc23541ad840206b21a6c1790251098610b82608683189c3034329913213da192c1ef17850c86006815e80c300b40304119805e059208bc11702220c8208bc117141a04645224117822e044c08d8a0e864304540898a38861f121419a430780ea01cc2504305841a021c1b7430382460302180c301067e0d2455a430195760cf455b42fd8896) (ReplayFast.packedGroup 6 0x20403e83d7124a00d451e80cb141500e649586b900720e642e4403982ce020403e83d70072172605c86ce80731ae401c8035079a28f406589f88173249405c4167810201f41eb892502ce00d42e48a3d019e29920b3c0b9015a19dc367868b1256059a497c5bd11f124ae1ce86b8925303844b54927842e0972492c6b9079a1aba1bbc587042e0ddc0864923918a053c0c381c488ab100c01c803708a90a7e0fc829e9243120c2fa842c923f07fc23d887e861f017418748d388e2234a462c4711189247629783f6847b11c411e47c789021f1a487c483121d246e1dd810e8acf085c05785669183230447c4919839a072c10280c691230f2c581433584da221a025c04500960cd2434c89110d1245e20282cd084d2456136876892270e6c3594911878e0fd2093c1270501243e203815b085105060a080c68d7f09b435f80f2921b06240d54901842e240247bc15311ed242e166837b0715242648487ef07761f8a484c3b9077e1f82483c1a105e524160c382f28ae32a4c2b88a70920309b412e48ff83ca031247ec26904fd0c8601083208c0318044fe80cf13ed1806065860086070e2c26284d306fa2b1c09f824506060902077c0ef02010fb627483ec91f309b414648f7913a125c07948f595422ab42918ab091e713cc10e84d491e309b43ce48e388fe06ba2d7c8e30b5e29a2447c39d111d23be0a9818491db054c07948eb848a029c26a421d8436087246dc03700fe236a471c18311c5087610e802691d32b1c01380b1070d2396136825a91c716bc54148e183ae192204fc09f0142135222ac45909de11523cfc217042a1e7a46fc5510eed170610185c091bb09b427c48db806a01f4140823e8eeb080c34f47738ee61dd2321c479082514ce10185328a03190c28048a184de228246cc39b0e8520ce40e83bb1065235e1e385a291ab0f3c3aa4773879e1dca469c3ff08cd2346137828a8f9f123426082728d5b17cc35643b1876218d2252c4e7079e0de425285248c73135c31c42a782b21f3c153440b87762122204c4090815231e23888c691070b1444144c789ba131a0d8c1b10b591f0624687c08baf175c1b447c188fa136409a86350f82184c0b784ad034223123f4c26f091a1fa229dc4710406074429d48cf89ce0de41e784a50a51233606d81009193123429288c7970614ea235c20309590fa6273848d08d60fa2462c3ff08d115760ab855c8ebf11bc3af455d8586157429d48c382b2177e2ef853a9183125c11145618b0e158245fc40109d6122c45ec16d087122ee1ad82c100cd163e2c78466917313643e048b7814e2f5a1acc2030e7d02fe1ac80be916b07fc25648b3858a117a458c34f017d1766246887e865f0bac162832e876317641d848af879a170a456c48d0c3d22ae27288269153080425648a7891a13a429248a5826a2f3a451c1f501c91e36201842a8e5f04c414747278e4e1e34397435788060d5a168c4e90a4d016e240801100b60b443ac460389d2180a450c48d04fd227e10a84e3045922760fe828a91370d9c3bc48998802122c234489587321dea3c7c3cd07961e3a449c39d07361e4231dc4d70c751e3623f878c91230efc1dc8788911f0e6c411488d89b62bf23dbc3bf07721eda3acc75906690b661b383bf05b112de17884b691170f34273848d0a491d5624685008e0711bc3aa437786ee12fc3814875842a138c43a4889898a0dfc28148878b7e149a441c3770709220630a8627050921fe260877690fb123c255487988aa114c1af8ae88bf70f341cb85fa90ef0f3c29247bf89c60a12381c70307151ee63df83bb0f7121d60a78b8c90e7054c161432989c60ca2438c1350b5a0a3a437c3cd161921b60ac822b89ba08aa09bc12d026d0ad615a80de8eab11e423d87548ebf11ec23b875e84571ddc56b8625097a08aa435c3bf0772211a07fc12d01fd21a63c583bb0f291c2626784c510d11bce38486f3077a1e52384c3b907821bc2383c70707721c22434c17108ad218e01882d490b302b42aa485790ae1e2c1e186f290af0efc1e086ee8a831504142437586ea09ca174c26f05d11ef63de84f690a3064c4284853892a1394292485189720882425c3cd0a491fe6278824b04810ece217842905a20eca3f8c55d044d1fa62df861e8fcb0564161c21504410b0616082c28bc7178c09e472788ea11cc39347cf8aba08923e1c34f01c50ca626d83288f830ffc2388ae703e11ef631285db15891e4e27784568edf0384389475b88ca0f9a3acc067069e0cda39ec26308c11cde22f842e8c73138431c471f8042008c063808700cd1b7e04180850dbd1c7608f82808e0702b411146f58a56146a2bdc57b09ed187e274826f0a4d041605680db020915ae20084df0c3e15aa373cbd302972c1c3bb41418296050421446df818e0094033460789be181c2bf46d78b86190e32186488d7f2c0429342db85b609ca228c4590806114214ec45905391af659786ad8c2612aa2e1c4e50b851a6e1ff86208d2b0e54582445189de1142349caf7044d1a3e1e7885282cb00440b244b582ae12d2130c26115fe03ca263c4c709ed19fe24685fa8cb32ba422b4651891a2c62322c15d0859190e313877689f3123c27c440f826a103a320c4dd0a9118fe1a083d48c7b11dc433463b913209ca31cc39706510c2e155830a896b))))) (q (q (q (ReplayFast.packedGroup 6 0x6460c8873f048e2c141ca824b0a5a07c41cf87430e8e0f3415486e1026f0f0409b42a98e860f3427381f104ca0a84134854504af0ee43a24247848e0ada0c8c72504ae091c05682a90e8e0e7c15b82870416080c163874902ae064453b85ad01ae17aa163c4590e960aee2ad826d0e710ade23c87410f8e1d7a154c0ad026221ac39c42578aee1cfc12384f10e4a082c10182570e9210a421585150706140a12bc15714f1091e39282570e9202b41fd824684af02b426884c907f6133c39283570e961d34245846f0e72085c111858b02ee150c2728b1a848f055c3f8862084870f04370423b883e116a11bc39f0a1107c626d872483d711643a441e984de156a0a8c15703c9014e163815100a5079626d8129027a05d40c981e483cf11f40ac85f30b0e079647581f083c7154413941df84da2f220d3c04d0346287c0d38a3083a30afc5744029820600a408040d9815e03642b08554839f073c0c1817f1499073e5248181148d069623d848f03a20ff20cec363085506561b384aa832317cc2c384bb03e104fe26d8ae2824b2a440bf8a808247099c08040118046004405a411d909e0f3442d4113898a134c121410b8a5e09941504109890a0dba035c03700d503b635e81a481d311bc44c40cf891612aa066c483085901a62178bc1032201a407440a7858a0bac18740a58742239a051c33f0236067204bc2650545024618883ab01d22d142a6805280270c8c20880110f85001e003801280d704fc15b401b86de025c1b940078212001c009c9351339001e0038013137a07d44d281eb05f5004e00980a3133e00fc05380a5019a21ec00d806b1376024421f89b081230d2c5a1406b8036028c4cf8013007e03340e78b428037028c4cf800700d626a40f489ad03ca269c12b81e7134a04e404380cd00462dec0ca8463003501ae0c089a5135608ec09140138146267c08589a0800f001c4d6811d134a06044d482371355001e051899f012200840928007168a004c1b0835b137226cc076825703bd004e09280a7014a21ec009843d1375006e03389b28027128c0924007824a028c4cf8113007e029c05280cd10f6004c003833d067626c44d982fd0575001e01180a5014e0494051899f022600fc066811d134a004c00d8015019e01ac4dc89b5000e0bea035c87b069226c417e806a83bf031c4d341cf86960d1c4784125937a028c4cf8113023a269406680230042031c4d3813904ae04940ca84631366282449b4125807e03345bd8b4306960d1c4d88aef13650476455811c8247033c099411d80420392066c11d039e0084072811d019a26f40f18440819b04740e78021019904764d281d9134e073c01080c682130304067c9bb021226c406789bd088626ac1238938821312644d28935133a048c4d681df021204744cf803f05ee26d419e8b7116da0494154843507c226f2154c2dd02fe0aa44d189ab13760b9c4d743e1810a020c600412585ee26d449a899d134204944dc83e1136e0fcc1c7882285ef12644d2887b019e24e44de89ab05ee0bee0c089a885ef1ae4042807106e6020c17d82f7090a0fba220c4411359126644b80cf1379033624c80cc912f225c4dd4939936e035c4d040cf9342033c4ce8123135a049449bc52313710af615e838a926b033c4d048f193660aec4d84499888a26ea15bc2b7093122ae11d89aa888308d44d5443d888210f222fc48308bd069652e80d1142d035606880d501ae27ca0d1c1a3034a06844e141a3937e068c510428d97aa0a32369c26f11e11b1e27388aa8d8b09b4571404b89020b3c025458f8b1e1b1c1dc86c48b1f0eec1df86d2875f0bc4239858f075d24ce0d281a3140523062428ae090d7085c460485d841e070a1d9c48107652036246891e8e03120421345f5859e17d43e3455d88e21572224c50b12550cde19b87ef07821bfa19bc3bd07721c02199c33706660b1417584488e0f1c1c1e083bd1019102e435840b10b9191624182d30c8924c6203815b0f8d1436237850c8a0f138c28382c28f371e6c0aa872c8ebb055c0a9875c91d712f4110424989e60922463c8c7089d22f60ab88de89d713ac45e45738ae623ba33bc1f90ced09161208245024623ac06041c7801e071a495c15704552496201892389020b3c21348fd890610a2473c2cf07092206440818102fe29e2440ca6f03062a22436c51902051e6609f8118879313841e48af0885f09c410c825a86a3120421740bd86a202f23b1c88109611cce3cc876302a61cca3ccc15702aa1c82367c0d7019e28ca1ebc0d707ad1af606b80cf146d007e00f82d485eb0d4c17a46b980e202141b7454f801a153a345c21904b916fe09281328af3010401f89c68a9f008c16a415182a2153a2b5c52b07f107b62018798828f051c0f680e48ab713e410185be88d311ec43643a9891a1ab42c4435d84d2184c2bc429f889e09a414f4345958e0e1216bc3bd0269095626b83c3081d015624684dd09ae10043bb827f0a0221fc48f86250c56046c10181fb165e05dc2a1835d0afe11a421b843910fa0d14156816d0ab604ec02a856b081e0ea418682888277095409d82d711cd19de1ff817502f2248c0f845c9891a23f415181f910fd165635e84668a3f13a428f8b0287af033c51240b989c2165201cc03901720e820b3c4e70a3e2f2201cc03902ce) (q (ReplayFast.packedGroup 6 0x97620182d304b90b5e1bf84d48593047c1704299859e113447341e384e618bc0cc86250b3209b40f1890710a909760e7828e83e7133c0f9838684b703cc24b8854845f11e448d422b8b5213ec387421983f21d8a0ecc3c30e2d04e62ab8712822b09c444883cb01c20974323411185320f2c1e7882280ff0174081406980d21ed441a87df043209c403f882a81fb0f2c2da407f81760f3c28f406980fe044408a813904e21ddc31285990d16161c10c84d708ee01a432082d701fa088c3be413982221d8437b80af0dcd04563d7878104e2172c16441118f3a1da427182150882171a03fc0f500fe044409c85d100d309c410c84e30eee154c2d186250c46124c2cc8acb0b2210bc5e0822f045a0454034413984ca1ebc3c0827105920adc37341118fb21da423b892a80ff03d40a4807f0eee1894311859915961644115854109c60864345825b045e08b40ec811100d3025409c85a30d16138c23b844f0c820e943be846900d115063bb86250b321d8423486e7124e1cc405680db024508ae3bb86230b2205243ce87690f9211dc271822b0923227c0be8540805b124401645df8a5e025a2eec4770c81174645e87608b971dbc41741498da61e8c36982710f91030e0a480c28b7b0f042a440d9825a0e6406c45b38be205bc46245ab87721c3a2d4c3bd0786205227dc3bb0e15131e37b83c10f5912fe37b83bd0f5512d637d83bd0fa90f5e1eb83c30782205a22ac7fb06ce20021ebc711077e1c2a1e4c47708de20fa068c3d71496034450843b382a605543c0402d870e0e341bd82d5005a041a1b1c81b077620c21a2c3b910290c0e1cd881284af0ee41e441d184ae1d1a03fc7d91082200c3d7807f0f01050e26784d303a1002600481428537002425f41f3801207ca044c00901110676004819c851f0024479428380120d8a135c009068908fe0048302843b0024474420d80120872104c0090765009e0048026839f0024563412b840604ac147418f958a1d1208cc59105ed02e635c83f681030a2c0c381f9039101fe13584e3042e171c1648541015a036c10081230e9101f6242873c807300e42c4406f8a8611dc33b84ac8073063c2fc4035811a0dba00bc6130811002611f85ed039e082401c800100fa00240e780b90ad6092c00b808100fe01bc01a84550ce61abc33d86bb0036055c08c80bb041a0604510423f8172005c2ee85d0841301f4004824b0b55073e0e780b980720e7c004401780fa00242968016806f02b42e340158a5e099415240098d860024339824f0171002601c86af09f618942c3839b00fa000401b80350a5e131c11f86730012099434188ed117a0a0c3334009802e19cc03e8001002a002432b80b5015e089c25a820902a61aec14d855f0ccd131e13484c7079e1ad2141c55f0d75083e53f817f151d057e0b68602802f002400b820f02bd082601b820902fe060c502420f80fa098c0008009002e172a104c0371402060450141cf806a03b208cc037006a02ec2f68a2c80fb01f410787650231035e06b81ce823300e42d9820900fa000400a80170bbe16a406587750b7a281c60281190506094a2d4c037006a16a22efc69f0406034406b80351429082634f807f00de00d4104866703fa1b3c50a80d114a916f601b85bd01a229dc0bf8a868b7b00dc01a859b944205fc514455195e60e7c2fb420f806e01fc037820f00fa1a7c01a820304a6166c2a886ce8b4f120c5704579817628622aac2670389137e26f85548ac317cc2c388eb0c411556237848b058d1536133805d090a0732141c26709061bd205cc5a7015a00d407683950d5e02e4341407d91b619ec03f807d05061a7c037820f04de15322a8c39f007115361018a94819f11bc067454586ce1f4229ec16b0461050e04f8381028510ce21988d28a131d743cd44bb8f1e12ec3ca418f831e0fca268c03d0086272a260c041007a010c4ed44bf958e0e2a25dc3cf0f21128e2a884f686832b24566861e81d32c2c1a080e8800f24cc0034499808200f44ec4457829e03ca0e8c1d108ad07860f085870b5a11c6101885488c7239c26787c685c71364171425d8b32176c12e84bf15a5007e38883bd1059002e005801e888302bc37d415188ee054221fc217087b055c1f04439829e14f207bc0f711f110d61388b02881311ec45441eb89ca07aa1fec4e710950fce23a890c87e300f42bc43ef84c624621f0c4710bbd0ec623888c8875711d4461431d877e0c7215ec2b305790a6641083cd1059050e01781428113047c044429385260a6428d4361873e14ac1f841f3816602c420440c983e603221a5c36509610d261b6898a868f080c438433d891e14d2191c0bb02cf09c410c8166832b11e40ca431182e2053217ec39f16090bee125810a85ef086429c42e789ce09b442a85bd0a510b761de80e107610b1e2608284856f02b446642a988061f1a087c47b021d091e22c857683e311bc3e741e98ee207a43b041eb8802125421c41a583fe06920d3c477091a1ab411e41a3834e068c4e040d9817603620c8c1f10b0e16b40c8873103d61cfc10188d083d707ac0f8858b02ee05d40c887310e4a1d3434d8749048e22fc3a542478a5a13bc28183830f1907ae0f8858b02ea1c9412381eb02ae16243a6424783e2162c0bb81910e621d2c45f874c83e31c940c888590e61) (ReplayFast.packedGroup 6 0xe8422080b304d502ae13284f308060a8c1198279046a02aa0a6c703092d0316201800104ba00ec061401584ca13cc20180150a8e177c1198279046a05a40628511015705341ab80ab0051050e0858239080609042418263038a0734066807580c20b343f684f300ea0c1c32c40f18a5e0e92062c52f0002146a061c21b062100ee27980f1018a00ec0618087028508e627a824f04ca08e424181c5039a01640248565059a120c132845d121e094410e852f074108e612784f50216067422e849d074217fc560419d84ca14bc00a85470bbe08cc11c823502d2117412882930b66133c0ce838a85271444169841b0299093e27a824100e7120c13180730389090626e84f70c4a161c3818241049d094621484c90a35093e19785490e4e11cc2b38094848313742a485ed09f501ce22e8737121e01ca117c29304f609020ddc39b0e19042e034810b037617dc1f5822e821706ec1f5810b045f1654561863a84330efc20941d987de0efc1dc87508377138c0ec854b00d209941278251058e120c1428625037608bc1cb8219102508be27182850c462b2c11787e309262122117c2850c4e135c117882c858f1c0c27184d7050a1894313858710e60e741f74251849e076403482650a96138c27b86250c4606ec565840709060b1c10c831f0fa21524128840a863f138c285846f0a1a126c42342c783b2152c127840709c60b1c241806904ca13d40e287ed063d159606680b11241101e27184f70c4e159426b870307de15fc3a883b90a91086623c8367077e0862163c1f9058e1f8c1288848858f11e4163848d1075093e0ec806904ca13d4297824f0542005413480010b4e023c46b83f687df1d5c48d87528507120c203828300b20fba286c5490a1a11e43f3454b89c60764034854b0f0a0a14315854308de180c30c410b83b201a427a824f02160054134808f11ae24722a5c785095311bc132852f0b91126e138889088e711cc37443eb88de168a194c46f08f21c6a18fc24f0b5d07660ec831f1586076426b84e3050a18942e883d70269086627a8218863f0fac3d383eb03b20c7c194846f10390fae0ec84790b8d0ca61eb8328863f1d840ec88930dda076424d84e3050a18b40c58857113604b41f54219843207340e2804d028e0c7c45988808937138c14281d910ae126c03482630f1618940dd848309ea173430184a903f207340e2804d028e0c7c44082c508bd126e0ec861f03f2135c1eb854b0f4e126c321454b87ae1c0c2a5456589c61594439461f83b21c0c30f863d07ae152c398463d89ea07fc0a9824f14e5187e26b88570c06104c0ff87248c07226c3bf45cd88f21e2a0ecc0690a5e076413180010abd076638181d90b9917de24180010b0517b647682888ba311bc23c881c8b9b08ac2a587a683b3135c0ec85cd0a9604d432387ab11aa1ea22e6c3c307761c3a0ecc1d90a961eca2e5c3dd0955171e1eb863a8b6b0d9458f407387de01cc06345b388ba10aa080c39910dd025623d84790e7500ae0808107005602520a6c14d09a906c6024804500da01e442e414d829a073a0d5c1ab036222720d4c1b1035116a62d985888b4b183c04b419b88de18f205ccbbf0171049e09380b90501058e0b18634822f12ac1b2819a812b16940834091822e28d452180950121169603180711621155e05d8a408937126c3d3404f809e238a0bfc5d502fe173224dc3670f59111e1c2804b039d10ce41383cf10610afe07c849b054503ae075817f030229da075ca87030629b205ec0bd01d6111c15f435388661622182c35307e9023e0478304853705c4122406787a2257a02fc5f500960b3c240890b0eb200ac14d893100be01d4046806715e90e3e200849510a60e3c21b44fb8aae0f0c27d432f865e0f0c1dd86e4865f1b8c1de875085130a241e183bb0dfd0a263f083bd0df9066e2f98b2f047a0cbc46940fb81f6066c14445a388f21eea07bc90101ee2f4a2cac7b70f71163e2fa82cf1262057414d457f877e15222abc6ef07761bc22a9c45d121d0436441810c88e311bc09a425184e21942034c069073620a4034825107361ea2128c8a100d20e6c3fe406980d209443d287a104e618bc0cc847084a3154c03484e309ee188c2c886250b0e1e1413782508aa701a4403449182ae0b0a034c0690f46080c0f84341829e02b42fa4069868201a427184f70c4a161c38285570ee109462718491058501a61a0806904a21944138876684a3138c27b86250b0e21cc161814f0e7e13d41288267090607c40fc85af028e07121f1c3e30bd502c605980b10505033e2bf830d019d03be5eb80ef026511ce23986e284af0e5c12b405588de0152104c2e10411101629783f885c3101417044d1807e13421bbc4db06ed0ebe237859483b70eec1d7413b83b604ea1d4c4770751150623b846f0f8913ee1de878887030e0426a44978b1e18ea14fc48d0c26191c14f84ac889f2384227449384e2113a1a0c48d068111365eb859706fa0e1a16ec379079e0b7214cc4810531024654f8a9d1546290c04889e4823b04741e5868e88830e3427e810680d313d4034442f8e820eec3a2441d8ef20eec3be43a580a20fda1bfc46f08f61d3216bc41d05ad0b8616587008567100c2d282b310f1067605880b303390976166825c852f14bc56e407380e60182148c291052d))) (q (ReplayFast.packedGroup 6 0x13bc43c8631010e07d45748450829717fc0924137925e077a006c00d0ef501560ff816d0ae621ca006c00d0e86073c414400d801a209c0a587fd026e14b44158055105104de0008137104a120c0a58aeb0ff9052e3e9800d0d8e04dc412821704da06cc35f8527029e191c3278599033203dc47288550e1a061c0fc81a10e86120c2aa4137826e1f4a006c7d30ef60034412813782ae085c1f0882880cb11f445a401783ce005a006c00d08de20a2006c1bb08b220ac2e2800d091204dc0dd845910561dec0a5814d088a13cc114840308621ac425684ab03f2080c0fd8ad10a02046c19f855916e201945b6827705be03cc0a785e4839f1f4c0e5c1ff013506ee20181bb0e86120c4878427026e1acc000825c837704dc3bd800d091207fc0a9891f1056091c3fe825b0fa504de00684890d621ea409b874308f607fc3bd84db02a621cc2c58585032602642a18acb035e13a42938525027a12bc13a811b067e0c641ee83d2826f1ea40dd845910561efc3128587026e053c161877a826f06ec22c8137105506ee24187a90806003447e8427121e053c3bd8507105613bc45182b2833b080c174400d83761ff4414877b039607fc3a181cf0f5200342ae8824801b1ea40ce882b0ef621d4154800c833b120c20184ef08a211640ce829d08a618c404382e4839f1ff4237877b09b612340e78825048e120c41587770a0218943158543095604d400083dd0b06208a0e7c1570d3617e40c980f30fa5072e0dd87fd105211bc3bd81cb091a00ec256882b0c26091c2f9869b1049072e414846f0ef6072c246803b095a20ac30984ef0be61a6c412840317d1072e3d4877b02d6085441481cb04e21f4a0e5c4e9089e08b20ddc829091a080c23784ad0c36066442a87d28137054c1f9809b11d906ce24688288363136426d878080d70dec26284cf08b221e41be84d30996140c1c6851500d607b207bc1990326065c07b41ab922a1dc20aec15d02b6009a0d3c24d09e2094a0d1c3cd05cd025e2968096833b116447e4005917600120bbc3970f7905ce101825a80df122c037416589b6178a0a6c4430999050e0a781418f8e000a09bc2a90005049e09385e5030606042f340d581aa1802093c5e50722166a06bc0d701d5048e45b8386822f07f40d5406180c20b3c1a8411388b21412085c90f004e057410440fb899e19140e740f18c7217ec1cb84a706e903a6167856481cf0e6409b40cd88f6143c45a40cb879a0f9c23285c2818f055c0aa8724814f069c05383ae818b055c45c40c380220af2060c2c101bd02e63fe888b100d02c60c58100815711dc246811680f7191c2c3859900f5024618588d2811f000414b408b8986146a012c02502c901ee5e982b7124d01e6161878480ef161c2484059879e0162039c2cf088d01b623c82d880c711bc2e4402d84ce00b202cc37903b501260008ae0808b0c94436400783fe06ba001c4f5021600340308003080603340d88645059a0834279840304a6000414d825c800701840068403021613d41298003072a244c4478059018a132c269842d0a2a001a001c06102160034381840304e6189431385870c76018c001842d0a221454022880d09ae1e1404581e30fce0eec3f940458c4a161c27a8253000e134c109838b015a088c392400789e6100c1ab824506fa05cc093811301720302001c061021613d400682530e0618ec10580c5056a011c024804500da01dc03c807b0ac60dbc001828109420f6404888f5070601cc2b881a30196001a039c66104da1992031c4d70c76242443488ed03b101860398061001a13d4298808f00e613d41d08062811f120c133845d04a1022e405891b101d01ce039800d09ea01840d8856505a60b3404583950aa60872045c4dd050a188c565806104ce120c045875503e207e40e2818701d210ca045c81d08f220cc2a4407380c200341ed80f50e061374142862b0c4605dc2a18acb00e613742a482850c56150c0bb8625165e20cc33f848d09560cfc21980cf0802181c21b82ad074603ea031c00d09ba0a1431581770a86188c565806300e7137446c80730bfe1022031c4f5001a018a03ac30507f101ce3fe8807071e2012031c45d04a62aba030c5d109ba08ac2a44015899e02c41c5400d801a0e5400a888f080a0bd42dc403b88de176200ac00d007600542fb888e802b003408584f5111e00540ce403b821613d401d848304c607140e680730ad2100c03a845e80b303141c2403b801a2364181847f04aa06ea006c05904ca00ec08584f500c20034241873705a60b3403180450366022c010808e81170a0c01388fd01861172031c483040a072c055845d0281003627a805900c200ec132851d001a022c27e8063001e086a006cc170a3a15b45888021001a008c047c3a1043901862fb808f0075016601d810b00b2100c1208207019a0184055c48304c6072c0248403019a13cc32282cd041a1fb4000822e811f14bc073808f07ee03c460a83d880b300ec27a82410906098c10382050e6e1174030890f018e072a01dc10b0472100c0a182650076120c0e281cd019a148402c82cd0fda08342798001048a13cc148838104922cb4091403b8286099427a803b01561cdc28a82a48157042c11c8143002a0534062403b8286042c11c801509ea053406287370a22145401d80aa8437) (q (ReplayFast.packedGroup 6 0x2c142cb82b10d2e01f406881530321043645b80d4816f14b413280b7070e0e34083832d15bd02de00682650a5a02dc05681cd09da08540b481390732000441d807d021a05840c841698a5a099405b816902c204e406381c2839b14b413280b7001a2c140e6816902c21ccc0e141cd87321eb20e1cb050b2e17520b4c00115a9025e0b488ff012d069e132852d03b102de05b84cb11cd066e582812382460352097c27102bd04865eb80d4805300a409083d8819303242d24045839a01140e14115962604d41ae40ed821203b2027c1ff009d0426582844c8187030c5744105834e2bca078c46f0c81039e1cd800c81c307fc1ac406d879a0384073839900d9039e09683db01ce0384184837106ce23ea073c0e106120d9c1ed83cd06910386070810501e2066c08486471116219c097886481c304141e083cd09ce0384237848d1116229432384d909b6176c494879681c304141e083cd01ce11dc42f80e11252045446784a50bb6150413684a70bd2204434a83e681cf0f343c284db01cd04be26c82dc821303c41e085db05c624a4430410583f209b413880f1079a139c08286470a4a222c40387b3108a091c2ff4105825e161c08283c1025a04243c241f9845a2f22097c239025e07e211cc3c10ef2054409c41f9848203d43fd8239048e07e2120c0f107822134096810881e30f0407842398e16206c457822d816219320fcc3cd07b60f441eb81f90df209c421a864706521c6c09a848d132e2eb44b641f9902a0f6c1eb80e1022a129424687ba81430b3c02f80a108c504fe0a681ec827b136c09f8145027a07e40a78197120a071208bc475022d08962018224808f11bc3bb84dd091a00ec320862b0b7a09fc28081d50786150c02384aa8433080c01d40b584e20b42018c031002202d44318417013d079623e81e4841316dc079411f8096163a054c11f015106b6237829e834311ec0d640ff815e0f0407f4195815e040429f85e8829b11640a68b150906245a097c12f026d064e1b3821882870994230410f8eee18ac2a1848f04fe1b5c104887d0b7a08b2023c33f008d018609c8061021e1e9c0a187b500061ddc31285870481050e23c84db08b21ec40a187ad06ce0efc19e414382861bdc26d82390a5611643d8848f019a0684398414388f2136c1e18641026a1ed4309864708b21ec4247833d0b8606541b283c706c21eb2087c139049a043c22c87b1091e050c39880930f461b4c2ad414389b612fc06640938a5a024a087c24d0f6a11743bb84030c4a189c2c381430cfa136c11380ad0b1e1cc425f810e80c3064c3da84dd050a18942c38061000609060a780f30f39018604686f7015e089c0a7892500c1064e0c98241048a092412686f7015e024c127873081270004049424f89b6043c0a98692849b006c398824d0f3909263ce824900361cc4126c1cb0f650926263839f053109160c98241049a044c3d8848f01d1090626d852d0a561e8c3d681310bd616b41198135011a131a119c46f0f65064e26d87a708f2064c296852b0f461eb409883bf068d064e3d3847903261bdc05783c3111a085c3ce41938f4e068439881530466064c11cc3bb0f55064e0c980ad0aa108ce23c87ad077e05143ce41a18002169a0c9c4db044e064c1f5813c827304e43d78233100620bc0d0823907a20bf442041a18342210411cc4dd050a188c565800d11aa20fa0d0c1390f5e08cc40181b105fa092c5828837072a0f2c036895f103201f40b08749076629f209cc1a1027108d617b800c827308d409c85851596229c41f413982721e0211ac23310061e0413287d904e201ec21a42338fb220fc117c00d03c7080c0f141a383460032116c11b067e07541e941a1834220ba037c06f025108962778459056610aa10ec785101a1cb210dc7f50ed6055c3f7821b0be22b2c3fb81270fd5086e2c487f68413123c43f4207903a1f443a081cb0ef1073e24681ce840b080c36241fb81f6239a038c45900e1062620983650ad5028601780a0822f062408b40a7891a121405340ef8b2e03ba084c399079a0fa2046c923059e012c00a4029820600a4046810882ef138412b817706ca0bac57a41f588de12342f741f1829e07b20f1c26d091a139c44341df9536060c54041098656042420840a1816a02841c24053862e014a0aec3170bae0bba053c3ff00ba0ccc1b280a6807307fc0aa80388217142c24685cb0ea903a624e8ab280ff054c309861b0b0e066411380d3119501c62778502808f028c15c401b84ce01fc2dd809d008e153400d8070808f03a42dd826700fe0274023815d0596076c18740e98b76099c03f809d00360724038c7351621006e074810b08460f94187834f04ce16ec03f809d162201c4000801a83b71b7c58840e98a8e03a2085c54705c2099c08585bb013a01fa040c5bb015a2f4c2c28587172216b404082f2820b2f4c1a080f281b709b402e80db0b5a161c2cc8bd3020a249a06dc85503f201fc2a680db087103f6274827101f9001e23d887302a6162c04c8006811f120c047411784da045a0ecc001016d049e273848d10ed03ae09380ea81e30f3407841cf879a1d6c1fe400f801e0a520d9c4d7036506ee23d88b4836704f4428854883430f3c00641878176244428f410d87fe056426c8225054e04342c2411389de044a0a6c40308b2) (ReplayFast.packedGroup 6 0x8e1c9800c80330064011828509ba0062011c0230052008c3c240298c4a166431b86988047006402180410c7e1dda00cc0230c1a065c018803f00820064353825f0d21006600c80230c1605ec014816f007e010c1de83b5096611bc31a40238086010401183d5005300fc02186d5076e1b32011c5e1032e00c401f80410c52025a00cc0190086010432d802f003200c401f80410ca6097c32a401980321a7400c805300a1006601880350046006401f80410052097c13685990b5a0a2c47c81fd026219b2014c0190fae197c01e80410cde04c40fe81530352232a011c0190cc61a0401f8041008a19c200cc07d0052008c268803d008601044ed801913d2070404440198086008c01e8029003227c41e88074803300a401e80430046134416489e900fa2cb44e283d113da01741c989eb010a00f402180410032276a042c03d0086110c4f7407d8052008c1e8803d0086021c2688b2d138a27b438e89e900fa0d7c04e89ea80fb010c01e80b68047008c043808506b60a0403e80a880470f4401480b301520fc401e80410592275c05f81c90e6a008a05fc041007a0fc459689c113ba0bfc24c809d87260172011cb11004602742dd80e2815300a41f8803d0082221405f890304fa02a40e484f1018102fe01e80290082277c1e889dd0a46275a059cb350dbe0e9c03ec07d07a200a401f803d0166273205bc9f100eb148c4f6405d8d4a09b43464029807e010c02080b700ba00a403a40b78d521b6c1ea860d032e097c3eb4029807e010c01e8041063a173c5c88029012f1a6412f86aa80eb00fc02180410d461b241ea860d032e097c34440358a5601d400088c1012e0e7c01a40978a56000446080b7012e130205bc03d008602dc13380010dea06dc4e881b50306278205bc26700fa040a04bc0bf11620d8203ac031012d00d6295856b00ea00d2059c9c90a46273a04bc03f007a010404b86710cba19bc0d0857d1722097a04fc34b07f1025e04b803f008619a432f86370b3e05ec1db866a812f1a1401f8041008b054c1304031808a00c4045c39f001501f638f81da80a716740bc804100860f5436e40518c6e19e2022c04500a21b6401f8043075a0f2c36e80430421014635b867507720d34021803f075a00fc2f0818d032e03fc31b852d005a194a022c6d10d9600fc021877f0fae18dc2cf817b076d00c602180410cf21b7434e8637005f112c2ce4029808600f4020831d078a0f52012c469033e08743bb8623159618ac2a1878502161f02010c61d03250046110877e801f055c1d4400b8a5a003c0088b0504ca03bc017802100160094068815700f900961e8836d0efe12ec44a889b157d002e008800f00160e141c680b304ca14dc1358b050a5a03242d084cb15ba025c0da81b9008a0a8a005c00f0a5a0094005841f0059002e582800b0a5a00840078265038e0afa005c00f006200842968071001607cc076802509fe0044582800d04ca03bc0178029005b000456e40298a9e071c10f851101a20e04016802880630094007852d000208ec56e40298a120e640bf4025960a0044296850309de12742ff80288023003c132852d002200941c284250846022c28140258022003c29684c50996140c2108adc8023003c2968161004a00441c2838d09961e6456e81bf037a008406f802f06da01441e8805315d20ce4018405380620c0419d83431571014601781108063003c028805300622a340c08a98806303d4018405393a606044f140519516060454b403182ba014c15583de80230094010803305a9003e0088021006200cc007842305d9003e00880310a5a140c44484c3070e003c15882af084a1cf2018c52d0c2e004407684ff006210640288083980a000404f4051960a04341c4403180220ac41c6401180220e34028800d160a165c018802f0a5a03440ab807d093a04442ff855700c101f60388138806300bc0068b050efe12ec1cc8a3d01761bac0968a6480232c140918b05004203b403e8001006214b4041801110c609ec20f849d029500c6582852d004213bc281844d000200c2041c60f01f201c40e3407d81da008408480d7000201f427f80318062035203ec52d160a140c44484ef01ba003c1c3405187a200be29683f50a5a0fe403a802100a20dba014c1250c1e077a010c02f004202dc2968463160a048401480d107661c92010c021034e0282010c0290efe2c1401085bf005e00a40068b0500fa1c8c191872080fb00bc0b0800d00522c14068873302aa02ec0b3876c804300bc00680290efe0e6401081a702c22c1413280ef01a21ccc05d84bb1479008600680290efe00bc58280210b2e003c15784630732034424f8733025a15e2010c00d00521dfc1cc802f160a03545eb813300420c8404184bb01ca083a017c00d005200bc3bf839900fa12ec1e88994805f121413180010de900a6049802f0a5a01d4017852d07ea051c01780c3005202dc582852d001a04840b4838d001e0f640418c1701ca03aa0b4c00d160a14b4076802f0242000401480b7064e09ec07583d90106039400780d4828f00bc29683f8818700bc29683f9005200bc1b580c2805314b401785b9080a099403a800100520a5a090c5bf07e902de0b083210902000414b8c05160a0482039c1470c1e0712017c0b70336003c0b48073005e118a0b4c0b70336)))) (q (q (ReplayFast.packedGroup 6 0x136c23680e1040a005c00a8206802f146428a85110abe1ce200ac4db08da1464094809902a600a40d78165009a02b408386fa801f003c00380150e7e201c1d582170f91005600780170e9a123400a402191ba03dc327401d84da01ec46e4017802e0564100825b091a1f7200ac0c70a75004e3a3840b1002045c484400f890a004c0078013090a001c23681570d3617cc309848d075211ac22a4013800e004c40381e10fb9004e0098229033e10f425c848d02ae16a429d83b1118e046c09d4013890a001c00987a7103a1fec10a88ad04de0054323864f0b0e0664146401380060e7c0094015915a23841f64013802612341ff800d00b21eac10a8515001a001c0a481868027000c00385150f66201c10a826f001a0e7c0c340078006002c1cf8007090604e400984850f0a003e2058150800f004c0078015000e04e43d9874d00aa085443988430b0a1644001800d029a02ec276853d0449001e00a8013001e000c2368157003a1ecc3a681e70fca07fc0d280070ade184c2c58843009a061403284b102ea05ac24483650c4209641fd82c50f262bbc198401d881a121a00ac7850027123400a800f003a00e421f87250ec21214009401d802a003c01580b504e219240eb8234802b1da400a81390a321454288855f001e00ac00e858710e61ce200ec0150272120428c85150a22157c2468003001611b430981bb09561d041b3839f0e8d0056246800f08da00543b081570d360ea41a981750be6184c0dd8731090a1e9c1868414802b004c2468485018e16242f986130376157439240138006157400983ff091a002c1d7839f0c05004e3bc82f10ef9003e00a8013090606c409c851900061214125851508da0064007881d004220ea007c00300160e54007843f0c061dfc0e7800c801f1da401a800e8033022c00140158026120c09c8003090a002c1cf840b121210fc4344013800615dc12585190a2a11b400a81130902107c2ff849d040e25845528013019a0454272874a80270c6c189831513ce2a9c0098aaa802b000c12585190a2a04e4063800d054209a428a846d09ce231c3c2874d03ce07fc3098647096214a45e48365078e0fdc41d400580060e7c1eb40038062135c001840f0062005400185dd009e03c409c85d10bee1ddc3178199100e006c0958716800700c42858003027200643c287770c4a17cc3118acb0c56150c5978005001900660188003089204e2002c23d091a18640938090800700140188015004a1ddc31285870032000c0a788df044212f400e852f04ca018c3ee401d8eee18ac2a18625165e142c3ee848d0c320864233830d0ff500660028031002a00942068031003a023401b802a800b00c400a8025081a142c26e803b0e2e0f0c00c8843003a001201dc7770c56150c3128b2f004a103428583db0076123413f850103aa186419f803f007a174c1b480cf003a1c54002c005005500963c28025007e1bb2012c78509520094392878500d21dc410084df000a1e0a012c01b083900560128139008e005402186f3003621a2021c0250272005402380310086006c001800d01ce053c27084a31211010e0128139008e00541eb804b008500560128139008e00c43bb86250c4e161c022801507ae010402f80ad02a6089a00ac50b09ae014c02582cf00a2005417c87c708ae1f5a029c00308ae2422028c04b059e00543e3814f01e61f52022c047008a1dfa023c031008e013e26b837f081d011e01281390062135c07886c10eee189409a85d1008724c407d80a4804b00c43bb862505c6010c01887770c56150c3128025090a02ac02340258eee188c565862b0a8600943a6810b0e8d011e2248784808700c43bb8625081a135c3028135081600c43bb86250be608f416283ff10d2188c00684e106ee2422020c2430e8d00c6006803110121f7c0f1884480631f7c018874f008e1e1a018c7df108a1e1c02080310bee20f2018c84500621c641e0878709b611c4323888b001900c63ef8043107a1e1c02788450082006c40f848d0061013e3a7804783962112021c7870fbe21140e5874f011e010610b843d027100de002845c805701843b04027820a08da00ec21509c6141c0a78003006e17d2002c04108061ddc31285870282053c002801d044e02b402f87770c4a161c0a780f3012a010a002c005003b100c0a0815b00821ddc3128587029e03cc34380fb0002100c279825d008e1352002c02b009601043bb86250b0e100c0a0814f09ea00ac1678b150642011c02d80270c6605c4167848109e62c543ac80570806248c1c584cb000a2bd405e870906aa0dcc14b801c8057039c02087770c4a161c2018141029e00ac16d82270972080c069857a80571ddc31285870082100c0a0814f01e60254313804f0c660c84015404f89ae09943e5891b0f99011e26982130aea0e2a021c289036501063c280430eee188c56580410ea9010e02187770c462b2c07387850a5e07d42da875480871dfc021889b11261ddc316818b097621a41f340438806050427980430036020c08f40438efe1ddc31284d7008611ec09a804587721df2021c72902ee1caa020c77304321e1200ec01d059e017c129805b047d006600c810e807f0064023403d8032028a01ac5450fad00c623c84db077e0d9c29a402f8c1201ca014c153009d00463bf879f0021) (q (ReplayFast.packedGroup 5 0x540078263000a001c01181388027001400784e5002a006413180030a5a103423885fd035a22fc0094019802a00143c284db003a174440e833d06ce006441d401d80060054049800e802b005400f801d0e2e201c01087dc803b11bc00f84db000a11c430985fd086217fc0f584ad0a6605f400bc1450f91005600a8431001e13940028003093a17fc014824b003e007421885ff001e001426d853302a2005c2e8401d802a000c2188005001e139424e85ff0052092c003826700021bd4403801d004d00a6001800704ce000437a896101d2116c00d85d106da2aac29984550a5a0452013c8070ffe200425b87fa804b0db426d86031321008e23784d900dd0076007801b014e04e200ac00f04ce10c4003802f002a009400e802302be09bc403401d800a0072012c01503d1008e24a816d000a10c424e846f117e24b40b1401d8f66031401540158006001c296802c8027092c015400f801e004c1008287000a10c424e85ff019a082c4a940138576003e00780130e4a000c005839f0efe00342478015115d004e00780030a5a002c0028007073e0034009813902ae07943a3802d032a1b82009c003001600341cf8395000a10c40098747115e032c323836506ce176c3a08af505d6063a009c4db0bfe0332007c771001e1cfa002c0050026001c0018725003a001400fc7710356156a002c005025e004c39c80050452001c001815f02920076000873c802f006c09c4005802610c400180170e721cc400f873f001614b400e8005004a010200ec007000600740a1401f8026005c15d401d891e10c4001851303ee074400e82fb0e7d005e00380170092007c25f8431004500961cf80a10b01008e001822b073e1604498804b03f5007e00f83c10b55005e001852b0a5a005c38384b5003e00842d54017800614b428b8017000614b429585171212007440083bf0ff5005e00d8139014e201c06d87dc8027004c007c00f002e123c00181a5037607fc0a9802b0c261854308858703a62b2c476822111de13e43e4821302d609a43fc40178026123c03f81ba8027123c00784e500061d843b480130ee2003400a88af05fa1dfa00ac64b0a8606ea009c2010669003e272816d091e06ec30a861103ae077456584eb0876170c25e80230461001e00780070ee21da41178784801f003c09c80070026201c28c85150a22157c39f80e101361f22009c5190a22003c09c84810a2a157c00a842f0a32000c288800f0272080400a8017077e120428a855f000e054c1058013073e009c0388421093a17fc53d40178a321454288800f0272157c2408206802b1464288800f0272001c28a855f0902) (ReplayFast.packedGroup 4 0x11bc42140198022136c001801908b22494101801b0e5e16b409a83bf0689006e0018459124a174200cc015002204e423b82030ac205442d6861307c612c200ac0070006053c0f68014802f004410181a28023000c3bf80051072001c0088139053a07b4167814f102e11e441683bb028a1f5a009c2d700d500463bf87d7087e20ea007c003001e001c008813f027100460018013002e055c206852d000e003401680190f5a004410d858504e2046200cc0190dee1e7410481008033036405d81670df5005e3bf8761001a0c8c3b440138026200400b801902721c141e0800d079a13643d184e908ee229424688068033001c001813f001d005e0098801001e000c0038771003604e40f68459003202340a787fb077e005a00dc0130ee2136c3d188010f921ffc23b80fc803311ec23c873f00361fea00ac1570271004e00a800300261dfc10a800f000e003400e858700320b0c0f88138803b09bc2c985388033005400980770efd004e00a8013001e09bc00180070b82080c5ef87e90b5a16c42c38543003204e40f6814f00f1006617183dd096100563d681310f5a003409b879c802708cc00783c90006001c0f6814f08de06743c2400f800a20e43d8800d06461f6a002c01d0032125400a8003001610c40028013093a0e7c01240058032))) (q (ReplayFast.packedGroup 3 0x6c0c4400b8ac2184c04f40098012000c002878309de0004295839f001607ba004c00d00060004295839f05fa1dc410183f5078e0b9c3b44001802200040048771001a04c409b8768801300040088007000614b43b4800d00da00b43764001801e00140018017000220141258009023a019a004c0050002000c00b88050fb6085c006852d0022001c56e8715015e088c058858c8003000400980170022002409c80150ac2191c05c40138022000c00b80090272001c2968add02a20f0419b843f0e2d0026001800f09e2001c12381ed08b2100c14e86a10066245c1068001051e002400940178032001400b87da8037) (q (ReplayFast.packedGroup 2 0x1c400a8203027211dc0054007800a001c004801502e5001e002800309de000457980050012000c22c8139087e201a002c005100a00240028007001a1f6c136800f0e96099c04080110ba204f2008c0050fb602041b1400f84da23dc004400d800a1c5400683bd106100360018001073e002400284db0406) (ReplayFast.packedGroup 0 0x180010116001c3e480050012000c000852b073e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22184 : (runProg 6 (evenMask 217) (s22184,get4 s22184 0) p22184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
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
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h90 h93 h100 h106 h107 h109 h110 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s22184 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5591 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u56 Z1197 56),Z7082,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u57 Z2518 57),Z3789⟩,⟨⟨(R u71 Z329 71),Z6048,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z7566 u52 52),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u126 Z2815 126),(R Z4371 u93 93)⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z6340 u80 80),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,(R Z1920 u117 117),Z3117,(R Z4972 u93 93)⟩,⟨⟨(R u20 (R u4 Z976 4) 20),Z6652,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,(R u106 Z2171 106),Z3531,(R (R (R Z5357 u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5672 u36 36) u100 100) u107 107) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z7204,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2599,Z3854⟩,⟨⟨(R u65 Z422 65),(R Z6132 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1655 u80 80),(R Z7737 u28 28),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4424 u36 36) u100 100)⟩,⟨⟨(R u71 Z746 71),Z6416,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1951,(R u63 Z3230 63),(R Z5193 u90 90)⟩,⟨⟨Z1077,(R Z6886 u80 80),Z1077,Z1077⟩,(R (R (R Z2293 u76 76) u100 100) u107 107),Z3596,(R (R Z5427 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5696 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1389,Z7291,Z1389,Z1389⟩,Z2644,Z3879⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z6208,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1703 65),(R Z7851 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u57 Z2948 57) u61 61),(R (R (R Z4500 u36 36) u100 100) u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z6488 u52 52),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1987 7),Z3333,(R (R Z5247 u36 36) u100 100)⟩,⟨⟨Z1121,Z6905,Z1121,Z1121⟩,(R u62 Z2364 62),Z3645,(R (R Z5484 u109 109) u117 117)⟩⟩,⟨⟨⟨Z295,(R Z5826 u109 109),Z295,Z295⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7475 u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2729,(R Z4200 u93 93)⟩,⟨⟨Z609,Z6276,Z609,Z609⟩,(R Z1791 u3 3),(R u57 Z3021 57),(R (R Z4925 u36 36) u100 100)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6565 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u71 Z2023 71),Z3433,(R (R (R Z5315 u36 36) u90 90) u100 100)⟩,⟨⟨(R u7 Z1148 7),Z6986,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2463,Z3741,(R (R Z5534 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5596 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1229 u84 84),Z7155,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u121 Z2547 121),Z3806⟩,⟨⟨(R u71 Z333 71),Z6068,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1614,(R Z7586 u52 52),Z1614,Z1614⟩,Z2825,(R Z4379 u93 93)⟩,⟨⟨Z705,Z6356,Z705,Z705⟩,Z1924,(R Z3123 u122 122),Z4984⟩,⟨⟨Z1032,Z6672,Z1032,Z1032⟩,(R (R u106 Z2186 106) u122 122),Z3566,(R (R Z5365 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5676 u36 36) u100 100) u107 107) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1341,Z7216,Z1341,Z1341⟩,(R Z2608 u122 122),Z3861⟩,⟨⟨(R u65 Z430 65),Z6152,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),(R Z7760 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u56 Z2888 56),Z4443⟩,⟨⟨(R Z754 u80 80),Z6440,(R Z754 u80 80),(R Z754 u80 80)⟩,Z1963,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5199 u90 90) u107 107)⟩,⟨⟨(R Z1097 u30 30),Z6890,(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2306,Z3613,(R (R (R Z5445 u36 36) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5734 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1393,(R Z7400 u80 80),Z1393,Z1393⟩,Z2649,Z3883⟩,⟨⟨(R u12 Z547 12),Z6224,(R u12 Z547 12),(R u12 Z547 12)⟩,(R (R Z1735 u2 2) u36 36),(R u121 Z2958 121),(R Z4539 u117 117)⟩,⟨⟨(R u65 Z854 65),Z6508,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1995 7),Z3373,(R (R Z5252 u36 36) u100 100)⟩,⟨⟨Z1126,Z6923,Z1126,Z1126⟩,Z2402,Z3665,(R (R (R Z5509 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5878,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1553,(R Z7491 u28 28),Z1553,Z1553⟩,(R Z2741 u61 61),(R Z4219 u107 107)⟩,⟨⟨Z621,Z6292,Z621,Z621⟩,(R Z1817 u107 107),(R u63 (R u57 Z3031 57) 63),(R Z4933 u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6584,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R Z2052 u8 8) u36 36),Z3469,(R (R (R (R Z5328 u36 36) u90 90) u93 93) u100 100)⟩,⟨⟨(R u71 Z1163 71),Z7003,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2477 u64 64),Z3759,(R (R (R Z5551 u93 93) u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5639 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z7188 u80 80),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R Z2582 u52 52),Z3826⟩,⟨⟨Z387,Z6092,Z387,Z387⟩,⟨Z1633,(R Z7632 u52 52),Z1633,Z1633⟩,(R u63 (R u56 Z2833 56) 63),(R (R Z4391 u93 93) u109 109)⟩,⟨⟨(R u7 Z716 7),Z6376,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1928,(R u126 Z3197 126),(R (R Z4995 u36 36) u100 100)⟩,⟨⟨Z1046,Z6685,Z1046,Z1046⟩,Z2198,Z3572,(R (R Z5383 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5682 u36 36) u100 100) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1365 u28 28),Z7227,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2613,Z3866⟩,⟨⟨(R u106 Z473 106),(R Z6176 u80 80),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u1 Z1678 1),(R Z7765 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R (R Z4479 u36 36) u100 100) u107 107)⟩,⟨⟨(R u12 Z777 12),Z6452,(R u12 Z777 12),(R u12 Z777 12)⟩,(R Z1972 u110 110),(R (R Z3315 u120 120) u127 127),(R (R Z5210 u36 36) u100 100)⟩,⟨⟨Z1103,Z6894,Z1103,Z1103⟩,(R Z2318 u61 61),Z3617,(R (R Z5449 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),(R (R (R Z5792 u107 107) u109 109) u117 117),(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7419 u80 80),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2660,(R (R Z3927 u36 36) u100 100)⟩,⟨⟨(R u12 (R u4 Z555 4) 12),Z6240,(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,Z1757,(R u121 Z2962 121),(R Z4623 u109 109)⟩,⟨⟨(R u20 Z866 20),(R Z6528 u52 52),(R u20 Z866 20),(R u20 Z866 20)⟩,(R u71 Z2010 71),Z3382,(R Z5260 u109 109)⟩,⟨⟨(R u7 Z1132 7),Z6953,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2448 u107 107) u109 109) u127 127),Z3672,(R (R (R Z5521 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5918,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u63 Z1566 63),(R Z7502 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u62 Z2777 62),(R Z4263 u90 90)⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z6308 u80 80),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,Z1879,(R u121 Z3048 121),(R (R Z4944 u90 90) u109 109)⟩,⟨⟨Z958,(R Z6596 u52 52),Z958,Z958⟩,(R Z2080 u120 120),Z3510,(R (R (R Z5340 u36 36) u90 90) u100 100)⟩,⟨⟨(R u71 Z1171 71),Z7026,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2501 u110 110),Z3775,(R (R Z5561 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5657 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1248 57),(R Z7198 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2590,Z3830⟩,⟨⟨(R u1 Z405 1),(R Z6112 u80 80),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1641,Z7724,Z1641,Z1641⟩,(R u63 Z2840 63),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u7 Z723 7),Z6400,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1939,(R u126 Z3208 126),(R (R Z5000 u36 36) u100 100)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z6708,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R u12 Z2249 12),Z3591,(R (R (R Z5393 u90 90) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5688 u36 36) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1374,Z7262,Z1374,Z1374⟩,(R Z2635 u52 52),Z3875⟩,⟨⟨(R u12 Z499 12),Z6192,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u65 Z1695 65),Z7824,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2941 57),(R (R Z4486 u36 36) u100 100)⟩,⟨⟨(R u1 Z823 1),Z6468,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1977,Z3321,(R (R (R Z5223 u36 36) u93 93) u100 100)⟩,⟨⟨Z1112,Z6898,Z1112,Z1112⟩,(R u62 Z2351 62),Z3635,Z5457⟩⟩,⟨⟨⟨Z290,(R (R Z5812 u107 107) u117 117),Z290,Z290⟩,⟨Z1464,(R (R Z7444 u28 28) u80 80),Z1464,Z1464⟩,Z2694,(R Z4092 u109 109)⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z6256 u28 28),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,Z1779,(R u62 (R u57 Z2970 57) 62),(R Z4643 u109 109)⟩,⟨⟨Z882,(R Z6544 u28 28),Z882,Z882⟩,(R u71 Z2018 71),Z3388,(R Z5287 u109 109)⟩,⟨⟨(R u7 Z1141 7),Z6975,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2453 u107 107) u109 109) u127 127),Z3733,(R (R (R Z5526 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5950,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1585,(R Z7520 u52 52),Z1585,Z1585⟩,(R u62 (R u56 Z2786 56) 62),(R Z4307 u90 90)⟩,⟨⟨Z654,(R Z6328 u80 80),Z654,Z654⟩,Z1894,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4955⟩,⟨⟨(R Z967 u84 84),Z6632,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u57 Z2095 57),Z3522,(R (R (R Z5352 u36 36) u90 90) u100 100)⟩,⟨⟨Z1182,Z7050,Z1182,Z1182⟩,(R (R Z2506 u80 80) u110 110),Z3783,(R (R Z5577 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5592 u36 36) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z7084,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,(R u121 Z2535 121),Z3801⟩,⟨⟨(R u71 Z330 71),Z6052,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1604 u127 127),(R Z7578 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u126 Z2816 126),(R (R (R Z4374 u36 36) u93 93) u100 100)⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z6344 u52 52) u80 80),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,(R (R Z1921 u109 109) u117 117),(R Z3118 u122 122),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u20 (R u4 Z982 4) 20),Z6656,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,(R u106 Z2177 106),Z3534,(R (R (R Z5358 u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5673 u36 36) u100 100) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7205 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2602,Z3858⟩,⟨⟨(R u65 Z424 65),Z6136,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1656 u80 80),(R Z7738 u28 28),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z2876 u120 120) u127 127),Z4427⟩,⟨⟨(R u71 Z748 71),Z6424,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1954,(R u63 Z3231 63),(R (R Z5194 u90 90) u93 93)⟩,⟨⟨Z1079,Z6887,Z1079,Z1079⟩,Z2297,Z3609,(R (R Z5431 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1390,(R Z7353 u28 28),Z1390,Z1390⟩,Z2645,Z3880⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z6212,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,(R u65 Z1704 65),(R u121 Z2954 121),(R (R Z4506 u36 36) u100 100)⟩,⟨⟨(R u65 Z845 65),Z6492,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1990 7),Z3335,(R (R (R Z5249 u36 36) u100 100) u107 107)⟩,⟨⟨Z1123,Z6906,Z1123,Z1123⟩,(R u62 Z2368 62),Z3651,(R Z5490 u117 117)⟩⟩,⟨⟨⟨Z296,(R (R Z5828 u109 109) u117 117),Z296,Z296⟩,⟨(R u126 Z1541 126),(R Z7476 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2735,Z4203⟩,⟨⟨Z615,Z6280,Z615,Z615⟩,(R (R Z1813 u100 100) u107 107),(R u57 Z3022 57),Z4926⟩,⟨⟨(R Z913 u84 84),(R Z6568 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2024,Z3443,(R Z5321 u90 90)⟩,⟨⟨(R u7 Z1149 7),Z6989,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2469,Z3742,(R Z5535 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5604 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7167,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u121 Z2548 121),Z3808⟩,⟨⟨(R u71 Z363 71),Z6076,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7609,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u56 Z2826 56),(R (R Z4386 u93 93) u107 107)⟩,⟨⟨(R u7 Z707 7),Z6360,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1925,(R u62 Z3191 62),(R (R Z4991 u36 36) u100 100)⟩,⟨⟨Z1034,Z6677,Z1034,Z1034⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3568,(R Z5366 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5678 u36 36) u100 100) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1358,(R Z7217 u28 28),Z1358,Z1358⟩,(R Z2610 u122 122),Z3862⟩,⟨⟨(R u65 Z431 65),Z6160,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1666 1),(R Z7762 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z4455 u117 117)⟩,⟨⟨(R u12 Z770 12),(R Z6444 u52 52),(R u12 Z770 12),(R u12 Z770 12)⟩,Z1966,(R u126 Z3302 126),(R (R Z5200 u90 90) u109 109)⟩,⟨⟨(R Z1098 u30 30),(R Z6891 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2310,Z3614,(R (R (R Z5446 u36 36) u100 100) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5739 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1427,(R Z7407 u80 80),Z1427,Z1427⟩,Z2651,Z3884⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z6228 u52 52),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,Z1744,(R u121 Z2959 121),(R Z4595 u107 107)⟩,⟨⟨(R u65 Z856 65),Z6512,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1996 7),Z3375,(R (R Z5253 u36 36) u100 100)⟩,⟨⟨Z1127,Z6926,Z1127,Z1127⟩,(R u63 Z2404 63),Z3666,(R Z5510 u93 93)⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),Z5886,(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,⟨Z1554,Z7494,Z1554,Z1554⟩,(R Z2743 u61 61),(R Z4223 u109 109)⟩,⟨⟨Z623,(R Z6296 u80 80),Z623,Z623⟩,Z1871,(R u57 Z3033 57),(R Z4937 u90 90)⟩,⟨⟨Z917,Z6588,Z917,Z917⟩,Z2058,Z3501,(R (R Z5333 u90 90) u93 93)⟩,⟨⟨(R u71 Z1165 71),Z7016,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2480 u64 64),Z3760,(R (R Z5552 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5654 u36 36) u100 100) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1235,(R Z7189 u80 80),Z1235,Z1235⟩,Z2585,Z3827⟩,⟨⟨(R u1 Z392 1),Z6100,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1634,(R Z7633 u28 28),Z1634,Z1634⟩,(R u63 (R u56 Z2834 56) 63),(R (R Z4392 u93 93) u109 109)⟩,⟨⟨(R u7 Z719 7),Z6380,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1929,(R u126 Z3199 126),(R (R Z4996 u36 36) u100 100)⟩,⟨⟨Z1047,Z6688,Z1047,Z1047⟩,Z2207,Z3574,(R (R (R Z5386 u90 90) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1368,Z7244,Z1368,Z1368⟩,Z2630,Z3868⟩,⟨⟨(R u106 Z484 106),Z6180,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u65 Z1689 65),(R (R Z7768 u28 28) u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2936 57),(R (R (R Z4480 u36 36) u100 100) u107 107)⟩,⟨⟨(R Z782 u8 8),(R Z6456 u28 28),(R Z782 u8 8),(R Z782 u8 8)⟩,(R Z1974 u110 110),Z3318,Z5216⟩,⟨⟨Z1105,Z6895,Z1105,Z1105⟩,(R Z2319 u61 61),Z3619,(R (R (R Z5450 u36 36) u100 100) u117 117)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),(R Z5797 u107 107),(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z7421 u52 52) u80 80),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2661,(R Z4067 u93 93)⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z6244,(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,(R u106 Z1758 106),(R u121 Z2963 121),(R Z4624 u109 109)⟩,⟨⟨(R u20 Z875 20),Z6529,(R u20 Z875 20),(R u20 Z875 20)⟩,(R u71 Z2012 71),Z3384,Z5261⟩,⟨⟨(R u7 Z1135 7),Z6968,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2450 u107 107) u109 109) u127 127),Z3689,(R (R (R (R Z5523 u36 36) u93 93) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5926,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u63 Z1568 63),(R Z7512 u28 28),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u62 Z2780 62),(R (R (R Z4266 u36 36) u90 90) u100 100)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z6312 u28 28) u80 80),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,Z1885,(R u121 Z3059 121),(R Z4945 u90 90)⟩,⟨⟨Z961,Z6600,Z961,Z961⟩,(R (R Z2081 u100 100) u120 120),Z3512,(R (R Z5343 u90 90) u107 107)⟩,⟨⟨(R u71 Z1172 71),(R Z7038 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2502 u80 80) u110 110),Z3776,(R (R (R Z5562 u93 93) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5658 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1276 121),(R Z7199 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2592,Z3832⟩,⟨⟨(R u65 Z415 65),Z6120,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1643,(R Z7732 u52 52),Z1643,Z1643⟩,(R u63 Z2842 63),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u7 Z725 7),Z6404,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1942,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z5008 u117 117)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6712 u52 52),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u12 Z2252 12),Z3593,(R Z5397 u90 90)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5689 u36 36) u100 100) u117 117),Z194,Z194⟩,⟨Z1375,Z7284,Z1375,Z1375⟩,(R Z2638 u52 52),Z3876⟩,⟨⟨(R u12 Z503 12),(R Z6196 u28 28),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1698 65),Z7834,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2945 57),(R (R Z4490 u36 36) u100 100)⟩,⟨⟨(R u1 Z828 1),Z6472,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u7 Z1981 7),Z3322,(R Z5224 u93 93)⟩,⟨⟨Z1114,(R Z6899 u52 52),Z1114,Z1114⟩,(R u62 Z2356 62),Z3641,(R Z5460 u117 117)⟩⟩,⟨⟨⟨Z291,(R Z5818 u109 109),Z291,Z291⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z7446 u28 28) u80 80),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z4107 u117 117)⟩,⟨⟨Z599,Z6260,Z599,Z599⟩,(R (R Z1787 u3 3) u36 36),(R u62 (R u57 Z2972 57) 62),(R Z4659 u117 117)⟩,⟨⟨Z897,(R Z6548 u28 28),Z897,Z897⟩,(R u71 Z2019 71),Z3390,(R (R Z5288 u109 109) u117 117)⟩,⟨⟨(R u7 Z1143 7),Z6976,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2454,Z3735,(R (R (R Z5527 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z6032,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1600 u93 93),Z7521,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u62 (R u56 Z2787 56) 62),(R (R Z4322 u36 36) u100 100)⟩,⟨⟨Z656,(R Z6329 u80 80),Z656,Z656⟩,Z1895,(R (R Z3094 u28 28) u64 64),(R (R (R Z4967 u36 36) u93 93) u100 100)⟩,⟨⟨(R Z968 u84 84),Z6636,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u121 (R u106 Z2117 106) 121),Z3524,(R (R (R (R Z5354 u36 36) u90 90) u100 100) u107 107)⟩,⟨⟨(R u56 (R u20 Z1189 20) 56),(R (R Z7072 u28 28) u80 80),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,Z2507,Z3784,(R (R Z5587 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5593 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1210,Z7096,Z1210,Z1210⟩,(R u121 Z2541 121),Z3803⟩,⟨⟨(R u71 Z331 71),Z6056,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z7581,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u126 Z2818 126),(R (R (R Z4375 u36 36) u93 93) u100 100)⟩,⟨⟨(R Z703 u110 110),(R Z6348 u80 80),(R Z703 u110 110),(R Z703 u110 110)⟩,(R (R Z1922 u109 109) u117 117),(R Z3119 u122 122),(R (R Z4979 u36 36) u100 100)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z6660,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,(R (R (R u106 Z2183 106) u110 110) u122 122),Z3563,(R (R (R (R Z5359 u36 36) u90 90) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5674 u36 36) u100 100) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1312 u28 28),Z7211,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2605,Z3859⟩,⟨⟨(R u65 Z427 65),Z6144,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1658 u80 80),(R Z7747 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R (R Z2877 u117 117) u127 127),(R Z4435 u107 107)⟩,⟨⟨(R u71 Z749 71),Z6428,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1957,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z5196 u36 36) u90 90) u100 100)⟩,⟨⟨Z1082,Z6888,Z1082,Z1082⟩,Z2299,Z3610,(R Z5439 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5703 u36 36) u100 100) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1391,Z7367,Z1391,Z1391⟩,Z2646,Z3881⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z6216,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,Z1712,(R u121 Z2956 121),(R Z4524 u109 109)⟩,⟨⟨(R u65 Z847 65),(R Z6496 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1992 7),Z3341,(R (R (R Z5250 u36 36) u100 100) u109 109)⟩,⟨⟨Z1124,Z6911,Z1124,Z1124⟩,(R Z2370 u42 42),Z3661,(R Z5495 u117 117)⟩⟩,⟨⟨⟨Z297,(R (R Z5833 u109 109) u117 117),Z297,Z297⟩,⟨(R u126 Z1542 126),(R Z7483 u80 80),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2738,Z4204⟩,⟨⟨Z618,Z6284,Z618,Z618⟩,(R (R Z1815 u100 100) u107 107),(R u63 (R u57 Z3029 57) 63),(R Z4929 u109 109)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6576,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2030,Z3446,(R (R Z5323 u90 90) u117 117)⟩,⟨⟨(R u71 Z1158 71),(R Z6992 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2472,Z3756,(R Z5537 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5625 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7179,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2560,Z3809⟩,⟨⟨(R u71 Z364 71),Z6080,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7624,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u63 (R u56 Z2827 56) 63),(R (R Z4387 u93 93) u107 107)⟩,⟨⟨(R u7 Z710 7),(R Z6364 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1926,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R (R Z4993 u36 36) u100 100) u107 107)⟩,⟨⟨Z1038,Z6680,Z1038,Z1038⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3569,(R (R Z5369 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5680 u36 36) u100 100) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1363 u28 28),Z7223,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2611 u122 122),Z3863⟩,⟨⟨Z440,Z6168,Z440,Z440⟩,⟨(R u1 Z1672 1),(R Z7763 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z4470 u36 36) u100 100)⟩,⟨⟨(R u12 Z771 12),Z6445,(R u12 Z771 12),(R u12 Z771 12)⟩,Z1969,(R u126 Z3303 126),(R Z5201 u90 90)⟩,⟨⟨(R Z1100 u30 30),Z6892,(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2313,Z3615,(R (R Z5447 u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,(R Z5748 u117 117),Z247,Z247⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z7412 u80 80),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2656,Z3885⟩,⟨⟨(R u12 Z550 12),Z6232,(R u12 Z550 12),(R u12 Z550 12)⟩,(R u106 Z1746 106),(R u121 Z2960 121),(R (R Z4607 u107 107) u117 117)⟩,⟨⟨Z859,Z6516,Z859,Z859⟩,(R u7 Z1997 7),Z3376,(R (R (R Z5254 u36 36) u100 100) u117 117)⟩,⟨⟨Z1128,Z6929,Z1128,Z1128⟩,(R u63 Z2407 63),Z3670,(R (R Z5513 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5898,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u63 Z1557 63),Z7497,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2772,Z4227⟩,⟨⟨Z625,(R Z6300 u80 80),Z625,Z625⟩,Z1873,(R u57 Z3034 57),(R (R (R Z4940 u36 36) u90 90) u100 100)⟩,⟨⟨(R u20 Z926 20),Z6589,(R u20 Z926 20),(R u20 Z926 20)⟩,(R (R Z2077 u100 100) u120 120),Z3503,(R (R Z5334 u90 90) u93 93)⟩,⟨⟨(R u71 Z1167 71),Z7024,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2485,Z3762,(R (R (R Z5555 u93 93) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5655 u36 36) u100 100) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 Z1239 57),(R Z7191 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2586 u52 52),Z3828⟩,⟨⟨(R u1 Z398 1),Z6104,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1637,(R Z7688 u28 28),Z1637,Z1637⟩,(R u63 Z2836 63),(R Z4402 u93 93)⟩,⟨⟨(R u7 Z720 7),Z6384,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1935,(R u126 Z3201 126),(R (R Z4997 u36 36) u100 100)⟩,⟨⟨Z1049,Z6692,Z1049,Z1049⟩,Z2242,Z3575,(R (R Z5390 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5685 u36 36) u100 100) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1372,(R Z7248 u28 28),Z1372,Z1372⟩,Z2632,Z3873⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6184,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1692 65),Z7818,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2939 57),(R (R (R Z4482 u36 36) u100 100) u109 109)⟩,⟨⟨Z811,Z6460,Z811,Z811⟩,(R Z1975 u110 110),Z3319,(R Z5218 u117 117)⟩,⟨⟨Z1106,Z6896,Z1106,Z1106⟩,(R Z2320 u61 61),Z3620,(R (R Z5452 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),(R (R Z5803 u107 107) u117 117),(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,⟨Z1458,(R Z7440 u80 80),Z1458,Z1458⟩,Z2663,Z4071⟩,⟨⟨(R u12 (R u4 Z561 4) 12),Z6248,(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,(R Z1761 u100 100),(R (R u121 Z2964 121) u122 122),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u20 Z877 20),Z6532,(R u20 Z877 20),(R u20 Z877 20)⟩,(R u71 Z2013 71),Z3385,(R Z5264 u117 117)⟩,⟨⟨(R u7 Z1137 7),(R Z6972 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2451 u109 109) u127 127),Z3690,(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5934,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u63 Z1571 63),Z7515,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u62 Z2781 62),(R (R (R Z4267 u36 36) u90 90) u100 100)⟩,⟨⟨Z652,(R Z6316 u80 80),Z652,Z652⟩,Z1888,Z3071,(R Z4946 u90 90)⟩,⟨⟨(R Z964 u84 84),Z6604,(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R Z2082 u100 100) u120 120),Z3519,(R (R Z5344 u90 90) u109 109)⟩,⟨⟨(R u71 Z1174 71),(R Z7043 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2503 u80 80) u110 110),Z3778,(R Z5566 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5659 u36 36) u100 100) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1277 121),Z7202,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2596,Z3833⟩,⟨⟨(R u65 Z418 65),Z6124,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1650,(R Z7735 u28 28),Z1650,Z1650⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4415 u93 93)⟩,⟨⟨(R u71 Z742 71),Z6408,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1948,(R u63 Z3228 63),(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z6884,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R u12 Z2261 12),Z3594,(R (R (R Z5419 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5691 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1384,Z7287,Z1384,Z1384⟩,Z2640,Z3877⟩,⟨⟨(R Z519 u3 3),Z6200,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u65 Z1700 65),Z7837,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2946 57),(R (R Z4494 u36 36) u100 100)⟩,⟨⟨(R u1 Z830 1),Z6476,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u7 Z1984 7),Z3325,(R (R Z5227 u93 93) u109 109)⟩,⟨⟨Z1115,Z6900,Z1115,Z1115⟩,(R u62 Z2358 62),Z3642,(R (R Z5477 u107 107) u117 117)⟩⟩,⟨⟨⟨Z293,(R (R Z5819 u109 109) u117 117),Z293,Z293⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7449 u28 28) u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z4191 u90 90)⟩,⟨⟨Z605,Z6268,Z605,Z605⟩,(R (R Z1788 u3 3) u36 36),(R u63 (R u57 Z3019 57) 63),(R Z4715 u117 117)⟩,⟨⟨Z909,(R Z6552 u28 28),Z909,Z909⟩,(R u71 Z2021 71),Z3425,Z5292⟩,⟨⟨(R u7 Z1145 7),Z6979,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2456,Z3738,(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z6036,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z7528 u28 28),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u62 Z2790 62),(R (R Z4324 u36 36) u100 100)⟩,⟨⟨Z659,(R Z6332 u80 80),Z659,Z659⟩,Z1897,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4968 u93 93)⟩,⟨⟨(R u20 Z971 20),Z6644,(R u20 Z971 20),(R u20 Z971 20)⟩,(R u121 (R u106 Z2119 106) 121),Z3527,(R (R (R (R Z5355 u36 36) u90 90) u100 100) u109 109)⟩,⟨⟨(R u20 Z1193 20),(R Z7078 u80 80),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u57 Z2509 57),Z3786,(R (R (R Z5589 u36 36) u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R Z5594 u36 36) u100 100) u117 117),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1222,Z7124,Z1222,Z1222⟩,(R u121 Z2542 121),Z3805⟩,⟨⟨(R u71 Z332 71),Z6060,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1606,Z7584,Z1606,Z1606⟩,(R (R Z2821 u117 117) u120 120),(R (R (R Z4376 u36 36) u93 93) u100 100)⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z6352,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,(R (R Z1923 u109 109) u117 117),(R Z3120 u122 122),(R Z4983 u109 109)⟩,⟨⟨Z1023,Z6664,Z1023,Z1023⟩,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3564,(R (R (R Z5361 u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5675 u36 36) u100 100) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7213 u52 52),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R Z2607 u122 122),Z3860⟩,⟨⟨(R u65 Z428 65),Z6148,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,(R Z7758 u28 28),Z1659,Z1659⟩,(R u56 Z2881 56),(R Z4439 u109 109)⟩,⟨⟨(R u71 Z751 71),Z6432,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1962,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5197 u90 90)⟩,⟨⟨Z1088,Z6889,Z1088,Z1088⟩,Z2304,Z3611,(R (R Z5443 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5728 u109 109) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1392,(R Z7398 u80 80),Z1392,Z1392⟩,Z2647,Z3882⟩,⟨⟨(R Z545 u107 107),Z6220,(R Z545 u107 107),(R Z545 u107 107)⟩,(R (R (R Z1734 u2 2) u36 36) u42 42),(R u121 Z2957 121),Z4528⟩,⟨⟨(R u65 Z849 65),Z6500,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1993 7),Z3372,(R (R Z5251 u36 36) u100 100)⟩,⟨⟨Z1125,Z6920,Z1125,Z1125⟩,Z2401,Z3663,(R Z5504 u117 117)⟩⟩,⟨⟨⟨Z298,(R Z5858 u117 117),Z298,Z298⟩,⟨(R u126 Z1546 126),(R (R Z7486 u52 52) u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2740 u61 61),(R (R Z4206 u36 36) u100 100)⟩,⟨⟨Z620,(R Z6288 u52 52),Z620,Z620⟩,(R (R Z1816 u100 100) u107 107),(R u63 (R u57 Z3030 57) 63),Z4931⟩,⟨⟨(R Z915 u90 90),Z6580,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u56 Z2044 56),Z3458,(R (R Z5327 u90 90) u93 93)⟩,⟨⟨(R u71 Z1161 71),(R Z7000 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2475 u64 64),Z3758,(R (R Z5538 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5628 u109 109) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7185,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R Z2581 u52 52),Z3823⟩,⟨⟨(R u71 Z370 71),Z6084,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7627,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u63 (R u56 Z2830 56) 63),(R (R Z4390 u93 93) u109 109)⟩,⟨⟨(R u7 Z713 7),Z6368,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1927,(R u126 Z3195 126),(R (R (R Z4994 u36 36) u100 100) u109 109)⟩,⟨⟨Z1044,(R Z6684 u52 52),Z1044,Z1044⟩,Z2194,Z3570,(R (R (R Z5382 u90 90) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5681 u36 36) u100 100) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1364 u28 28),(R Z7225 u52 52),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2612 u122 122),Z3864⟩,⟨⟨(R u12 Z452 12),Z6172,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u1 Z1677 1),(R (R Z7764 u28 28) u52 52),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R (R u56 Z2902 56) u64 64),(R (R (R Z4478 u36 36) u100 100) u107 107)⟩,⟨⟨Z774,Z6448,Z774,Z774⟩,(R Z1971 u110 110),(R u126 Z3306 126),(R (R Z5204 u90 90) u117 117)⟩,⟨⟨(R Z1102 u30 30),Z6893,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z2316 u61 61),Z3616,(R (R Z5448 u36 36) u100 100)⟩⟩,⟨⟨⟨Z267,(R (R Z5791 u107 107) u109 109),Z267,Z267⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z7413 u28 28) u80 80),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2658,Z3886⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z6236 u80 80),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,(R u106 Z1755 106),(R u121 Z2961 121),(R Z4614 u107 107)⟩,⟨⟨Z864,Z6524,Z864,Z864⟩,(R u71 Z2007 71),Z3380,(R (R Z5256 u36 36) u100 100)⟩,⟨⟨Z1129,Z6931,Z1129,Z1129⟩,(R u63 Z2413 63),Z3671,(R (R Z5517 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5902,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u63 Z1560 63),(R Z7499 u52 52),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u62 (R u56 Z2774 56) 62),(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z626,(R Z6304 u80 80),Z626,Z626⟩,Z1876,(R u121 Z3046 121),(R Z4941 u90 90)⟩,⟨⟨(R Z943 u3 3),Z6592,(R Z943 u3 3),(R Z943 u3 3)⟩,(R (R Z2079 u100 100) u120 120),Z3509,(R (R (R Z5336 u90 90) u93 93) u117 117)⟩,⟨⟨(R u71 Z1169 71),(R Z7025 u52 52),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2497,Z3763,(R (R Z5559 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5656 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1242 57),(R (R Z7192 u28 28) u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2589,Z3829⟩,⟨⟨(R u1 Z404 1),Z6108,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1639,Z7709,Z1639,Z1639⟩,(R u63 Z2839 63),(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R u7 Z722 7),Z6392,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1937,(R u126 Z3203 126),(R (R (R Z4998 u36 36) u100 100) u117 117)⟩,⟨⟨(R Z1072 u117 117),Z6705,(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2248,Z3589,(R (R Z5391 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5687 u36 36) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1373,(R Z7253 u28 28),Z1373,Z1373⟩,(R Z2634 u52 52),Z3874⟩,⟨⟨Z493,Z6188,Z493,Z493⟩,⟨(R u65 Z1694 65),Z7820,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2940 57),(R (R (R Z4483 u36 36) u100 100) u109 109)⟩,⟨⟨(R u1 Z817 1),Z6464,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1976 u110 110),Z3320,(R Z5222 u93 93)⟩,⟨⟨Z1109,Z6897,Z1109,Z1109⟩,(R Z2321 u61 61),Z3632,(R Z5456 u109 109)⟩⟩,⟨⟨⟨Z288,(R (R Z5807 u107 107) u117 117),Z288,Z288⟩,⟨Z1461,(R (R Z7442 u52 52) u80 80),Z1461,Z1461⟩,Z2665,(R (R Z4074 u36 36) u100 100)⟩,⟨⟨(R u12 (R u4 Z564 4) 12),Z6252,(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,Z1765,(R u62 (R u57 Z2966 57) 62),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R u20 Z879 20),(R Z6536 u28 28),(R u20 Z879 20),(R u20 Z879 20)⟩,(R u71 Z2016 71),Z3386,(R Z5285 u109 109)⟩,⟨⟨(R u7 Z1139 7),Z6973,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2452 u107 107) u127 127),Z3696,(R (R (R Z5525 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5942,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1574,Z7518,Z1574,Z1574⟩,(R u62 (R u56 Z2783 56) 62),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z653,(R Z6324 u80 80),Z653,Z653⟩,Z1893,(R (R Z3092 u52 52) u64 64),(R (R Z4954 u36 36) u100 100)⟩,⟨⟨(R Z966 u84 84),Z6628,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2083,Z3521,(R (R Z5348 u90 90) u117 117)⟩,⟨⟨(R u71 Z1175 71),Z7049,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2504 u80 80) u110 110),Z3780,(R (R Z5568 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5661 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z7203,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2598,Z3835⟩,⟨⟨(R u65 Z421 65),Z6128,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1654,(R Z7736 u28 28),Z1654,Z1654⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4422 u36 36) u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z6412 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1950,(R u63 Z3229 63),(R Z5047 u117 117)⟩,⟨⟨Z1076,Z6885,Z1076,Z1076⟩,(R u106 Z2280 106),Z3595,(R Z5424 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5694 u36 36) u100 100) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1388,(R Z7290 u52 52),Z1388,Z1388⟩,Z2642,Z3878⟩,⟨⟨(R Z540 u76 76),Z6204,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1701 65),Z7843,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2947 57),(R (R (R Z4499 u36 36) u100 100) u117 117)⟩,⟨⟨(R u65 Z840 65),Z6484,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1986 7),Z3328,(R (R Z5235 u36 36) u100 100)⟩,⟨⟨Z1119,Z6903,Z1119,Z1119⟩,(R u62 Z2362 62),Z3644,(R Z5481 u109 109)⟩⟩,⟨⟨⟨Z294,(R (R Z5824 u109 109) u117 117),Z294,Z294⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z7452 u28 28) u80 80),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z4199 u93 93)⟩,⟨⟨Z606,Z6272,Z606,Z606⟩,(R (R Z1790 u3 3) u36 36),(R u57 Z3020 57),(R Z4921 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6560 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u71 Z2022 71),Z3430,(R Z5299 u117 117)⟩,⟨⟨(R u7 Z1146 7),Z6981,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2459,Z3739,(R (R (R Z5530 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z6044 u80 80),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z7561,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u62 Z2792 62),(R Z4355 u117 117)⟩,⟨⟨(R Z675 u30 30),(R Z6336 u80 80),(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1919 u109 109),Z3106,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R u20 (R u4 Z973 4) 20),(R Z6648 u52 52),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,(R u106 Z2164 106),Z3528,(R (R (R Z5356 u36 36) u90 90) u100 100)⟩,⟨⟨(R u56 (R u20 Z1195 20) 56),(R (R Z7080 u52 52) u80 80),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,(R u57 Z2512 57),Z3787,(R (R (R Z5590 u36 36) u100 100) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22184 ok22184)
