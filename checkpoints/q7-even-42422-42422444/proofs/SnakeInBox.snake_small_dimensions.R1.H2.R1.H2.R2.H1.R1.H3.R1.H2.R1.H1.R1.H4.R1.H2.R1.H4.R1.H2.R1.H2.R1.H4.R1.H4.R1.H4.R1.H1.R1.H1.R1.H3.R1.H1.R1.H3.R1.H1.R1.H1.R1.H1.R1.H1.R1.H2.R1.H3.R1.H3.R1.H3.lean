import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s34561 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7822284261949826400280) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 9150503900445091135552) (lf 106113677893777) (lf 106113677893777)) (node (lf 1614019) (lf 1130496975964553252) (lf 1614019) (lf 1614019)) (lf 141303419363505)) (node (node (lf 95118293049477) (lf 8412580074508629049372) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416491657) (lf 9150539935839179931724) (lf 12416491657) (lf 12416491657)) (node (lf 130305886871693) (lf 1130514569895690302) (lf 130305886871693) (lf 130305886871693)) (lf 3252619)) (node (node (lf 83417800140907063963435012) (lf 9150503889449974857772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 1080990361923174502) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 909804095509053452) (lf 66526963769417) (lf 66526963769417)) (lf 3342697)) (node (node (lf 7969822190145161576596) (lf 1035926877187604532) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136902151184565) (lf 1130500273425743892) (lf 136902151184565) (lf 136902151184565)) (node (lf 61029808365607) (lf 1071944679627227168) (lf 61029808365607) (lf 61029808365607)) (lf 119853210615815))) (node (node (node (lf 1597587) (lf 1116976278525247512) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 105560230592576) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 138001058676774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2023603)) (node (node (lf 647199) (lf 9150539909450900865052) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 8855419056655101018196) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107603027) (lf 138002266128458) (lf 6107603027) (lf 6107603027)) (lf 3211535)) (node (node (lf 117108525670533) (lf 8855464070661142249516) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607919) (lf 1103475376321282056) (lf 132504104607919) (lf 132504104607919)) (node (lf 50033282596890) (lf 7969669061156398088212) (lf 50033282596890) (lf 50033282596890)) (lf 918820090991050763)) (node (node (lf 144131132739452940) (lf 864793390150582330) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 32438948806682) (lf 1130496975025029142) (lf 32438948806682) (lf 32438948806682)) (node (lf 62129454227529) (lf 101166210678822) (lf 62129454227529) (lf 62129454227529)) (lf 1117018059967332363))) (node (node (node (lf 13221568645) (lf 1116976278525444120) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 112157300195400) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745221) (lf 1130522265135022122) (lf 57730333745221) (lf 57730333745221)) (lf 8121024600)) (node (node (lf 11879456909) (lf 9150666010240467468316) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 9150666041026793046100) (lf 97318390292621) (lf 97318390292621)) (node (lf 48384216547396) (lf 6493929528659879837704) (lf 48384216547396) (lf 48384216547396)) (lf 3277083)) (node (node (lf 18143619768341) (lf 8043645206227906461748) (lf 18143619768341) (lf 18143619768341)) (node (lf 483379) (lf 137997836943368) (lf 483379) (lf 483379)) (node (lf 6510329944) (lf 101165002719252) (lf 6510329944) (lf 6510329944)) (lf 981883680853491719)) (node (node (lf 2080595991) (lf 9150539925943575281722) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405487) (lf 137999715434522) (lf 106115691405487) (lf 106115691405487)) (node (lf 15906676909) (lf 972881985465417790) (lf 15906676909) (lf 15906676909)) (lf 8855139800492854706200))) (node (node (node (lf 10268778629) (lf 8043591149838238384156) (lf 10268778629) (lf 10268778629)) (node (lf 8412526040113556504708) (lf 125351037239368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410282221763) (lf 1130534360165761072) (lf 120410282221763) (lf 120410282221763)) (lf 2007277)) (node (node (lf 5570256915) (lf 8043645201829859950636) (lf 5570256915) (lf 5570256915)) (node (lf 4228243499) (lf 1035953265466703968) (lf 4228243499) (lf 4228243499)) (node (lf 16577716441) (lf 5903624713299868942348) (lf 16577716441) (lf 16577716441)) (lf 3309867)) (node (node (lf 101715631349911) (lf 7822338320538517733428) (lf 101715631349911) (lf 101715631349911)) (node (lf 99517816152213) (lf 1103478675124649996) (lf 99517816152213) (lf 99517816152213)) (node (lf 1876069) (lf 101166210138138) (lf 1876069) (lf 1876069)) (lf 918839882200645643)) (node (node (lf 53330676293663) (lf 1080966172667363386) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691389089) (lf 1130500274231050272) (lf 106115691389089) (lf 106115691389089)) (lf 7449927727) (lf 810731502924365848)))) (node (node (node (node (lf 286727) (lf 8486367048604578218008) (lf 286727) (lf 286727)) (node (lf 864779649745649816) (lf 8486457142587358347328) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1663171) (lf 138001058660388) (lf 1663171) (lf 1663171)) (lf 1153054011731837104)) (node (node (lf 774704907479523460) (lf 9150449837458353291292) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 96768164659336) (lf 1035940071327137868) (lf 96768164659336) (lf 96768164659336)) (node (lf 130305886822541) (lf 134702925938750) (lf 130305886822541) (lf 130305886822541)) (lf 3318163)) (node (node (lf 99516071190675) (lf 8855392013067104190508) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695672337) (lf 1103458883646619656) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711885013) (lf 738667311682322444) (lf 16711885013) (lf 16711885013)) (lf 3252619)) (node (node (lf 50031738724379) (lf 9150611980239078457396) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526425) (lf 1103489670777962516) (lf 12953526425) (lf 12953526425)) (node (lf 16577847527) (lf 792723701350400036) (lf 16577847527) (lf 16577847527)) (lf 1117012562409111559))) (node (node (node (lf 872488965) (lf 954846690329395224) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 1026926275271098432) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 1130514568285077542) (lf 125908377182403) (lf 125908377182403)) (lf 1859795)) (node (node (lf 1433745) (lf 9150566931048665137180) (lf 1433745) (lf 1433745)) (node (lf 102266259734699) (lf 116555346870356) (lf 102266259734699) (lf 102266259734699)) (node (lf 1745107) (lf 134704670769240) (lf 1745107) (lf 1745107)) (lf 3326223)) (node (node (lf 7822122132367603810436) (lf 9150620983040286703660) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607917) (lf 134702523547656) (lf 132504104607917) (lf 132504104607917)) (node (lf 1126021967331868874) (lf 6493974571253223391252) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1035913683047514123)) (node (node (lf 17594132365324) (lf 981886979388538938) (lf 17594132365324) (lf 17594132365324)) (node (lf 137451705688234) (lf 1130507970141470742) (lf 137451705688234) (lf 137451705688234)) (node (lf 13282160193960349040712) (lf 792726999885283370) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 131948912394247))) (node (node (node (lf 11074183301) (lf 8855473066865280729112) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 116554675683400) (lf 125905692565667) (lf 125905692565667)) (node (lf 57179504148488) (lf 134702523875376) (lf 57179504148488) (lf 57179504148488)) (lf 141303956054201)) (node (node (lf 1187977) (lf 8043591158634331406380) (lf 1187977) (lf 1187977)) (node (lf 130304007577741) (lf 1080983764853325914) (lf 130304007577741) (lf 130304007577741)) (node (lf 48384216432660) (lf 6493974564656153624584) (lf 48384216432660) (lf 48384216432660)) (lf 3178789)) (node (node (lf 48930482233367) (lf 864790091615698996) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170915) (lf 1130484879725854732) (lf 12148170915) (lf 12148170915)) (node (lf 1859683) (lf 828750302432985110) (lf 1859683) (lf 1859683)) (lf 1080962874132037643)) (node (node (lf 6375596055) (lf 9150566947541339553850) (lf 6375596055) (lf 6375596055)) (node (lf 105565935583390) (lf 16443179034) (lf 105565935583390) (lf 105565935583390)) (node (lf 62129856929895) (lf 972885284000301124) (lf 62129856929895) (lf 62129856929895)) (lf 774702703623634968))) (node (node (node (lf 221195) (lf 9150395794262824747036) (lf 221195) (lf 221195)) (node (lf 11745419427) (lf 136347495694408) (lf 11745419427) (lf 11745419427)) (node (lf 119860459299010) (lf 134703731900490) (lf 119860459299010) (lf 119860459299010)) (lf 901182)) (node (node (lf 12013723795) (lf 8855301941074556616748) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 126450951569504) (lf 7449600047) (lf 7449600047)) (node (lf 16577667223) (lf 6493920523659648335884) (lf 16577667223) (lf 16577667223)) (lf 3260721)) (node (node (lf 119309428007063) (lf 9150503893848021368884) (lf 119309428007063) (lf 119309428007063)) (node (lf 9002839869819446395028) (lf 1130507969470382092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 55531914428452) (lf 107764488110106) (lf 55531914428452) (lf 55531914428452)) (lf 105560230330379)) (node (node (lf 53330676293661) (lf 954868679756546112) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197695665) (lf 1103489671583268896) (lf 141300197695665) (lf 141300197695665)) (lf 131957436235950) (lf 837753098406936600)))) (node (node (node (node (lf 286739) (lf 918817891968155672) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 981890278326222912) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 1103503965503078436) (lf 15235375299) (lf 15235375299)) (lf 6577340466)) (node (node (lf 918828892453707908) (lf 1035913683047874588) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1400875) (lf 8486529206778466173004) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1103500669115629636) (lf 7449862223) (lf 7449862223)) (lf 3260681)) (node (node (lf 117110136283283) (lf 981879283881033772) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124826914795126800) (lf 1130485978969063432) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136354006204568) (lf 792710507210866700) (lf 136354006204568) (lf 136354006204568)) (lf 864774695634010119)) (node (node (lf 85232590831888008332066826) (lf 1116991671688314932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1116998273120764056) (lf 1130525562193559572) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1108016365720846502) (lf 828755801064947750) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 126450683084811))) (node (node (node (lf 1409392645) (lf 981868288093667352) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 8855473088855513284672) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 134701315325990) (lf 125908377182341) (lf 125908377182341)) (lf 2040053)) (node (node (lf 1140957193) (lf 1080949679992864796) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131685) (lf 1026937270387376212) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794259) (lf 1130534363252768862) (lf 1794259) (lf 1794259)) (lf 3162391)) (node (node (lf 7822230220957885309060) (lf 7084387492795500675124) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174686353) (lf 1103489669972656136) (lf 16174686353) (lf 16174686353)) (node (lf 6510338127) (lf 720657311219318804) (lf 6510338127) (lf 6510338127)) (lf 837764092583575559)) (node (node (lf 10738704524) (lf 102261695512634) (lf 10738704524) (lf 10738704524)) (node (lf 35738356244527) (lf 1130522263792844822) (lf 35738356244527) (lf 35738356244527)) (node (lf 60480320979018) (lf 7231979454286396899370) (lf 60480320979018) (lf 60480320979018)) (lf 1117024657037197323))) (node (node (node (lf 188423) (lf 9150666008041444212760) (lf 188423) (lf 188423)) (node (lf 15369347237) (lf 1080980466318344264) (lf 15369347237) (lf 15369347237)) (node (lf 50032947060803) (lf 1130511270421233712) (lf 50032947060803) (lf 50032947060803)) (lf 1121531563521802424)) (node (node (lf 1204243) (lf 7084387488397454164012) (lf 1204243) (lf 1204243)) (node (lf 1062944631225090188) (lf 8855464095949909688410) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098997070630109380) (lf 828753600028393480) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3227943)) (node (node (lf 48929945329673) (lf 954862082686779444) (lf 48929945329673) (lf 48929945329673)) (node (lf 837768498751226002) (lf 137998104739852) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 7181459523) (lf 7010528442413815775254) (lf 7181459523) (lf 7181459523)) (lf 981886979388424203)) (node (node (lf 14966595743) (lf 1080966172667281466) (lf 14966595743) (lf 14966595743)) (node (lf 1581121) (lf 138002265882650) (lf 1581121) (lf 1581121)) (node (lf 7584211047) (lf 882809987549134910) (lf 7584211047) (lf 7584211047)) (lf 9150359763266782461976))) (node (node (node (lf 42334217707533) (lf 837755299040804892) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879637157) (lf 1117018059967332424) (lf 11879637157) (lf 11879637157)) (node (lf 5167988804) (lf 134705074077790) (lf 5167988804) (lf 5167988804)) (lf 17249018049)) (node (node (lf 29139004465171) (lf 94564443029548) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040468655) (lf 136347495776352) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568621060246) (lf 7453151215494289850380) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3195205)) (node (node (lf 119307280490633) (lf 954862084163272756) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228276247) (lf 1130525561656688652) (lf 4228276247) (lf 4228276247)) (node (lf 1099008066820260036) (lf 828759099197227040) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 126450682888203)) (node (node (lf 87045020344130017658339344) (lf 1035933474257174592) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1153027620231119024) (lf 1130522264463933472) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16040902830) (lf 837753100017549336)))) (node (node (node (node (lf 1204357) (lf 1026904284635660312) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 8855419045659984740416) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 1130534359360454692) (lf 55530505183301) (lf 55530505183301)) (lf 2007251)) (node (node (lf 385041) (lf 9150503880653881835548) (lf 385041) (lf 385041)) (node (lf 90068884478223274941366282) (lf 1117004865827848268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16107798672) (lf 1103512763743715396) (lf 16107798672) (lf 16107798672)) (lf 3244301)) (node (node (lf 99516071190661) (lf 94565114314796) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783085) (lf 1103472077786349576) (lf 106114751783085) (lf 106114751783085)) (node (lf 50033349713947) (lf 7453340366678639755276) (lf 50033349713947) (lf 50033349713947)) (lf 774704900767711243)) (node (node (lf 18143888236565) (lf 8043645209526441345082) (lf 18143888236565) (lf 18143888236565)) (node (lf 32439015923739) (lf 137998775828502) (lf 32439015923739) (lf 32439015923739)) (node (lf 66528037642343) (lf 882806693175001126) (lf 66528037642343) (lf 66528037642343)) (lf 136347495694347))) (node (node (node (lf 4630814725) (lf 9150566928849641881624) (lf 4630814725) (lf 4630814725)) (node (lf 55528357404707) (lf 9150666030031676768320) (lf 55528357404707) (lf 55528357404707)) (node (lf 1026937276495052932) (lf 1130500274902138922) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16712130791)) (node (node (lf 3288473609) (lf 8855473069064303984668) (lf 3288473609) (lf 3288473609)) (node (lf 26391299309604) (lf 8855473099850629562452) (lf 26391299309604) (lf 26391299309604)) (node (lf 14698569875) (lf 6493920521460625080328) (lf 14698569875) (lf 14698569875)) (lf 3293463)) (node (node (lf 10671562903) (lf 9150422829054728552500) (lf 10671562903) (lf 10671562903)) (node (lf 434227) (lf 1130522262853320712) (lf 434227) (lf 434227)) (node (lf 12913153249393756454942) (lf 7453250299084138692628) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 94565113888779)) (node (node (lf 2214846491) (lf 918836585008037946) (lf 2214846491) (lf 2214846491)) (node (lf 4228341807) (lf 137998776467478) (lf 4228341807) (lf 4228341807)) (node (lf 16175177957) (lf 101166881767472) (lf 16175177957) (lf 16175177957)) (lf 702645109585575960))) (node (node (node (lf 9739988966106397196292) (lf 8855211860285916020764) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 1035947767908483144) (lf 99517413499013) (lf 99517413499013)) (node (lf 99739700883462732043010058) (lf 1103503966308384816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2105595)) (node (node (lf 5570207763) (lf 837764095804915756) (lf 5570207763) (lf 5570207763)) (node (lf 3288719399) (lf 9150621008329054142554) (lf 3288719399) (lf 3288719399)) (node (lf 1098997070629994644) (lf 101164197412872) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3162411)) (node (node (lf 84122774184073) (lf 1035926877187407924) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557179412) (lf 1130493675819008012) (lf 3557179412) (lf 3557179412)) (node (lf 15369789603) (lf 1071939182069088278) (lf 15369789603) (lf 15369789603)) (lf 1080966172666970123)) (node (node (lf 999903581619609750) (lf 9150611983537613340730) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4362584096) (lf 138004682096666) (lf 4362584096) (lf 4362584096)) (node (lf 61030076833871) (lf 1071961172301643838) (lf 61030076833871) (lf 61030076833871)) (lf 8043591147639215128600))) (node (node (node (lf 81000834017446539126980612) (lf 864776895194464284) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879637129) (lf 131948912394312) (lf 11879637129) (lf 11879637129)) (node (lf 13758980293) (lf 134706147819630) (lf 13758980293) (lf 13758980293)) (lf 3187075)) (node (node (lf 46732801155093) (lf 1080958476085690412) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 9150621013826612281444) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332377) (lf 8781316788803793485836) (lf 53332287332377) (lf 53332287332377)) (lf 3318163)) (node (node (lf 119309428072601) (lf 981883681927544884) (lf 119309428072601) (lf 119309428072601)) (node (lf 3355754518) (lf 137998641610772) (lf 3355754518) (lf 3355754518)) (node (lf 1099008066820014244) (lf 972878685319921696) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1117004865827602443)) (node (node (lf 106113677910173) (lf 7822338327135587500096) (lf 106113677910173) (lf 106113677910173)) (node (lf 1597507) (lf 137999447556128) (lf 1597507) (lf 1597507)) (lf 62129789796400) (lf 8855274908481676066840))))) (node (node (node (node (node (lf 155653) (lf 8043645190834743672856) (lf 155653) (lf 155653)) (node (lf 106113677861009) (lf 8043735284817523802176) (lf 106113677861009) (lf 106113677861009)) (node (lf 13624713411) (lf 1103478676735262756) (lf 13624713411) (lf 13624713411)) (lf 16175194289)) (node (node (lf 112710479093893) (lf 8486367050803601473564) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416589961) (lf 981896875395989580) (lf 12416589961) (lf 12416589961)) (node (lf 15906480325) (lf 1103500668712976446) (lf 15906480325) (lf 15906480325)) (lf 3260675)) (node (node (lf 83418980732527781374738436) (lf 8043735273822407524396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622125) (lf 1117019159479009382) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287234073) (lf 1071933684510310412) (lf 53332287234073) (lf 53332287234073)) (lf 3244399)) (node (node (lf 7969822190145161560200) (lf 98963160825908) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416622745) (lf 134702523645972) (lf 12416622745) (lf 12416622745)) (node (lf 16040911075) (lf 828753601907441700) (lf 16040911075) (lf 16040911075)) (lf 119853210615819))) (node (node (node (lf 1597603) (lf 918817893310365720) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 1080969471202164800) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115941660810297348) (lf 1130507971215212582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2056419)) (node (node (lf 647215) (lf 8412697168098940895260) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 9150566961834990714964) (lf 102816082649251) (lf 102816082649251)) (node (lf 5704933443) (lf 1130534361910591562) (lf 5704933443) (lf 5704933443)) (lf 3244303)) (node (node (lf 117110136348821) (lf 9150611975841031946284) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460909) (lf 1130496974085505032) (lf 12953460909) (lf 12953460909)) (node (lf 137453853434066) (lf 675621314945531924) (lf 137453853434066) (lf 137453853434066)) (lf 981870486713761803)) (node (node (lf 17594132414484) (lf 8855301948771138011194) (lf 17594132414484) (lf 17594132414484)) (node (lf 105015911276715) (lf 1130500273559961622) (lf 105015911276715) (lf 105015911276715)) (node (lf 66527500738633) (lf 1071957877524906022) (lf 66527500738633) (lf 66527500738633)) (lf 126450951569419))) (node (node (node (lf 10000375941) (lf 1026904285038542872) (lf 10000375941) (lf 10000375941)) (node (lf 11611185315) (lf 1080976068271767624) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 1130525563669954602) (lf 48933166948361) (lf 48933166948361)) (lf 991336)) (node (node (lf 1187981) (lf 7084360466799689891884) (lf 1187981) (lf 1187981)) (node (lf 95119232770189) (lf 1026940568519573594) (lf 95119232770189) (lf 95119232770189)) (node (lf 48384216547348) (lf 828744803935240200) (lf 48384216547348) (lf 48384216547348)) (lf 3178785)) (node (node (lf 13745439023113) (lf 864790090944610356) (lf 13745439023113) (lf 13745439023113)) (node (lf 417827) (lf 1103512759717183496) (lf 417827) (lf 417827)) (node (lf 53332622901280) (lf 7969903248337021779988) (lf 53332622901280) (lf 53332622901280)) (lf 981883680853491723)) (node (node (lf 4228112411) (lf 981886979791339578) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405471) (lf 137999849668634) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906480301) (lf 104465953521726) (lf 15906480301) (lf 15906480301)) (lf 9150287705672744402968))) (node (node (node (lf 10268844169) (lf 810733701276532764) (lf 10268844169) (lf 10268844169)) (node (lf 1368103) (lf 126450683084872) (lf 1368103) (lf 1368103)) (node (lf 119860459299010) (lf 134702926594110) (lf 119860459299010) (lf 119860459299010)) (lf 140754267570412)) (node (node (lf 10134659219) (lf 864785692898099244) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 125351439925344) (lf 7449468971) (lf 7449468971)) (node (lf 14967054487) (lf 6051198665889813790732) (lf 14967054487) (lf 14967054487)) (lf 3178801)) (node (node (lf 119307817394327) (lf 8043699249423435006004) (lf 119307817394327) (lf 119307817394327)) (node (lf 101716973625493) (lf 1130500272888872972) (lf 101716973625493) (lf 101716973625493)) (node (lf 57731139018789) (lf 1071947978161569818) (lf 57731139018789) (lf 57731139018789)) (lf 954868679756480523)) (node (node (lf 35736342732825) (lf 1116994970223198266) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 134702523744288) (lf 106115691323553) (lf 106115691323553)) (lf 110620845065368920025317422) (lf 8855247886883911794712)))) (node (node (node (node (lf 548871) (lf 864774698452910104) (lf 548871) (lf 548871)) (node (lf 864779649745649808) (lf 954868681233039424) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1728707) (lf 1130507971080994852) (lf 1728707) (lf 1728707)) (lf 811091)) (node (node (lf 918820095555379332) (lf 954848888547246108) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101166211170440) (lf 112157300359244) (lf 101166211170440) (lf 101166211170440)) (node (lf 1062962225558880396) (lf 138001460822078) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3178761)) (node (node (lf 117108257235091) (lf 9150539918246993887276) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446929) (lf 1130480481410842632) (lf 62126769446929) (lf 62126769446929)) (node (lf 14564368537) (lf 828753600296828940) (lf 14564368537) (lf 14564368537)) (lf 3187075)) (node (node (lf 50031738740763) (lf 8855473082258443518004) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711688377) (lf 1130514567077117972) (lf 16711688377) (lf 16711688377)) (node (lf 135805726941351) (lf 855785095276511268) (lf 135805726941351) (lf 135805726941351)) (lf 1117012562409111563))) (node (node (node (lf 1409359877) (lf 8412670144302153367576) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 8855464081656258527296) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 1103500667102363686) (lf 125908377247941) (lf 125908377247941)) (lf 1859763)) (node (node (lf 1433759) (lf 1026906483659112476) (lf 1433759) (lf 1433759)) (node (lf 102266125508770) (lf 1080980466318442580) (lf 102266125508770) (lf 102266125508770)) (node (lf 14698586323) (lf 1130534362850115672) (lf 14698586323) (lf 14698586323)) (lf 3178773)) (node (node (lf 7822230220957885309074) (lf 1080958476085968940) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132503030833297) (lf 138001058430984) (lf 132503030833297) (lf 132503030833297)) (node (lf 1826911) (lf 828750302298767380) (lf 1826911) (lf 1826911)) (lf 85769020735499)) (node (node (lf 88521223348365) (lf 102261024423994) (lf 88521223348365) (lf 88521223348365)) (node (lf 137451504287914) (lf 1103489670912180246) (lf 137451504287914) (lf 137451504287914)) (node (lf 61030076801099) (lf 972878685991010346) (lf 61030076801099) (lf 61030076801099)) (lf 131948912394251))) (node (node (node (lf 13221666949) (lf 9150620972045170425880) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436579) (lf 1026937269984591944) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 138001058758704) (lf 1663051) (lf 1663051)) (lf 1153058410315284696)) (node (node (lf 11879587985) (lf 810742497369554988) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 1117012562409160794) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530437) (lf 828750301493461000) (lf 119311307530437) (lf 119311307530437)) (lf 3195173)) (node (node (lf 48929945346057) (lf 8855301945472603127860) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148170899) (lf 1103464381473275916) (lf 12148170899) (lf 12148170899)) (node (lf 6913040483) (lf 7969714098252183502870) (lf 6913040483) (lf 6913040483)) (lf 1116991671687872519)) (node (node (lf 6375858207) (lf 1026922976333529146) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299262110) (lf 16845832218) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7584211051) (lf 107764488405060) (lf 7584211051) (lf 7584211051)) (lf 7822194189957278826520))) (node (node (node (lf 352267) (lf 7084387479601361141788) (lf 352267) (lf 352267)) (node (lf 15503515811) (lf 1035953265466703944) (lf 15503515811) (lf 15503515811)) (node (lf 14631395522) (lf 138002266783818) (lf 14631395522) (lf 14631395522)) (lf 770110)) (node (node (lf 14161207443) (lf 9150449846254446313516) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 1080990361923141728) (lf 11879702699) (lf 11879702699)) (node (lf 1827027) (lf 828743704692031500) (lf 1827027) (lf 1827027)) (lf 3309873)) (node (node (lf 88520954912905) (lf 8043735278220454035508) (lf 88520954912905) (lf 88520954912905)) (node (lf 1098977826827436180) (lf 1130514566540247052) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 57181383196708) (lf 118759604551706) (lf 57181383196708) (lf 57181383196708)) (lf 1080969471201902599)) (node (node (lf 35736342700049) (lf 981890277923422272) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197695649) (lf 1130511269347491872) (lf 141300197695649) (lf 141300197695649)) (lf 131957436235950) (lf 7527109335172172431384)))) (node (node (node (node (lf 548883) (lf 954846689523990552) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 8412697187890150195264) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 1130525563267301412) (lf 1613893) (lf 1613893)) (lf 2023669)) (node (node (lf 139275) (lf 1080949679992668188) (lf 139275) (lf 139275)) (node (lf 58827831877675) (lf 9150611993433217990732) (lf 58827831877675) (lf 58827831877675)) (node (lf 16174915729) (lf 1103503967650562116) (lf 16174915729) (lf 16174915729)) (lf 3293449)) (node (node (lf 86321931657349) (lf 8855419034664868462636) (lf 86321931657349) (lf 86321931657349)) (node (lf 91882494649641645491191824) (lf 137997836304392) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1794139) (lf 882806691430170636) (lf 1794139) (lf 1794139)) (lf 83569326358539)) (node (node (lf 85232590957989897477251082) (lf 9150666023434607001652) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 134700107366420) (lf 1531963) (lf 1531963)) (node (lf 62129454243941) (lf 7010528451209908797478) (lf 62129454243941) (lf 62129454243941)) (lf 7114326027))) (node (node (node (lf 2483134469) (lf 8412697165899917639704) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 9150620994035402981440) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839618) (lf 137999850209318) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2007269)) (node (node (lf 2214731789) (lf 1116978477548699676) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131661) (lf 8855464092651374805076) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728707) (lf 134706147213416) (lf 1728707) (lf 1728707)) (lf 3211543)) (node (node (lf 1237015) (lf 837768491569725492) (lf 1237015) (lf 1237015)) (node (lf 132504104607889) (lf 1103492968507588616) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510338079) (lf 7453223277486374420500) (lf 6510338079) (lf 6510338079)) (lf 837764092583575563)) (node (node (lf 10537304204) (lf 1080966172667084858) (lf 10537304204) (lf 10537304204)) (node (lf 4362592315) (lf 1103503964563554326) (lf 4362592315) (lf 4362592315)) (node (lf 60480320978986) (lf 7453340383171314171946) (lf 60480320978986) (lf 60480320978986)) (lf 6641530511643681980440))) (node (node (node (lf 319495) (lf 774704902646890524) (lf 319495) (lf 319495)) (node (lf 12148056197) (lf 1117009263874179144) (lf 12148056197) (lf 12148056197)) (node (lf 58829979623499) (lf 1130514568956166192) (lf 58829979623499) (lf 58829979623499)) (lf 1153058410180837560)) (node (node (lf 1543675923) (lf 837764093523214380) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693858444) (lf 9150612001129799385178) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098997070630109332) (lf 7010528434717234380808) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3260711)) (node (node (lf 48930482233353) (lf 981883680853655604) (lf 48930482233353) (lf 48930482233353)) (node (lf 1482805) (lf 1103469879031496716) (lf 1482805) (lf 1482805)) (node (lf 7181459491) (lf 855785094336987158) (lf 7181459491) (lf 7181459491)) (lf 1026922976333217803)) (node (node (lf 12819095703) (lf 1116994970223116346) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 138003205521434) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129856897103) (lf 8781532989073698357310) (lf 62129856897103) (lf 62129856897103)) (lf 810731500642664472))) (node (node (node (lf 42334217805837) (lf 837755299711893532) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416508069) (lf 126450951569480) (lf 12416508069) (lf 12416508069)) (node (lf 5167988748) (lf 138003608961118) (lf 5167988748) (lf 5167988748)) (lf 17248952513)) (node (node (lf 46732801122323) (lf 1026915279751938092) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 1117024657037197408) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 7969660049559096819724) (lf 1777753) (lf 1777753)) (lf 3195211)) (node (node (lf 119309428007061) (lf 8855392017465150701620) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228177943) (lf 134699570495500) (lf 4228177943) (lf 4228177943)) (node (lf 1099008066820260004) (lf 855785095008075808) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1026932871938015243)) (node (node (lf 87046200935750735069642768) (lf 105560230395968) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1153027620231119008) (lf 1103503965234642976) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1974385) (lf 8412553050711841521688)))) (node (node (node (node (lf 1335429) (lf 1035911484024619032) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 9150566950839874437184) (lf 3422871587) (lf 3422871587)) (node (lf 55531042054213) (lf 1130496976098770982) (lf 55531042054213) (lf 55531042054213)) (lf 2007219)) (node (node (lf 647185) (lf 954848889352650780) (lf 647185) (lf 647185)) (node (lf 90068884532267570048622602) (lf 9150666036628746534988) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16107798672) (lf 1130534361507938372) (lf 16107798672) (lf 16107798672)) (lf 3260685)) (node (node (lf 117108257235077) (lf 1080958476085887020) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030849709) (lf 1130493675550572552) (lf 132503030849709) (lf 132503030849709)) (node (lf 51683154083914) (lf 855760901994168332) (lf 51683154083914) (lf 51683154083914)) (lf 810733698323546123)) (node (node (lf 18143888236557) (lf 864793389479493690) (lf 18143888236557) (lf 18143888236557)) (node (lf 34088820293674) (lf 1130491477466808342) (lf 34088820293674) (lf 34088820293674)) (node (lf 62129454243913) (lf 909828290939273254) (lf 62129454243913) (lf 62129454243913)) (lf 1035953265466703883))) (node (node (node (lf 9463472261) (lf 1026904284635856920) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338053) (lf 954875276826345544) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276964839556) (lf 138001058709546) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2040055)) (node (node (lf 3288604689) (lf 9150620974244193681436) (lf 3288604689) (lf 3288604689)) (node (lf 26391299309580) (lf 9150621005030519259220) (lf 26391299309580) (lf 26391299309580)) (node (lf 1744981) (lf 828743704423596040) (lf 1744981) (lf 1744981)) (lf 3162395)) (node (node (lf 10671546515) (lf 864790089333997620) (lf 10671546515) (lf 10671546515)) (node (lf 3959857203) (lf 1103503963624030216) (lf 3959857203) (lf 3959857203)) (node (lf 14967070879) (lf 7453277320681902964756) (lf 14967070879) (lf 14967070879)) (lf 1116987273641295883)) (node (node (lf 2214846487) (lf 918836585679126586) (lf 2214846487) (lf 2214846487)) (node (lf 516155) (lf 1130534358420930582) (lf 516155) (lf 516155)) (node (lf 16175177933) (lf 7453340386469849055280) (lf 16175177933) (lf 16175177933)) (lf 7822122132363240767512))) (node (node (node (lf 79791760533807327459983364) (lf 9150359765465805717532) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 119853881704520) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291179273090748661770) (lf 1130525564072607792) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2056429)) (node (node (lf 1812127763) (lf 9150422824656682041388) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 1080983764853407834) (lf 4228259887) (lf 4228259887)) (node (lf 14967054547) (lf 1071931485487693832) (lf 14967054547) (lf 14967054547)) (lf 3195179)) (node (node (lf 101715094462613) (lf 98963160629300) (lf 101715094462613) (lf 101715094462613)) (node (lf 29140413874196) (lf 1130494775330652172) (lf 29140413874196) (lf 29140413874196)) (node (lf 15504007363) (lf 101165807435802) (lf 15504007363) (lf 15504007363)) (lf 1116994970222804999)) (node (node (lf 1318945) (lf 1035930175990972474) (lf 1318945) (lf 1318945)) (node (lf 35738289045536) (lf 1130493677161185312) (lf 35738289045536) (lf 35738289045536)) (lf 7449960527) (lf 810731502253277208))) (node (node (node (lf 95118293082253) (lf 7822284264148849655836) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416508041) (lf 136347495776328) (lf 12416508041) (lf 12416508041)) (node (lf 13758980237) (lf 138004682702958) (lf 13758980237) (lf 13758980237)) (lf 3195139)) (node (node (lf 29139004465157) (lf 1116987273641525292) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040452263) (lf 1080989262411546724) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865737) (lf 765688905285713932) (lf 66526426865737) (lf 66526426865737)) (lf 3342687)) (node (node (lf 119309428007049) (lf 8855419039062914973748) (lf 119309428007049) (lf 119309428007049)) (node (lf 4161060886) (lf 1103472078591655956) (lf 4161060886) (lf 4161060886)) (node (lf 1892455) (lf 101165808025632) (lf 1892455) (lf 1892455)) (lf 1026937269984591883)) (node (node (lf 106113677910169) (lf 8043699256020504772672) (lf 106113677910169) (lf 106113677910169)) (node (lf 5033730115) (lf 1130534359092019232) (lf 5033730115) (lf 5033730115)) (lf 7584202800) (lf 9150422813661565763608))))) (node (node (node (node (node (lf 286725) (lf 864774697781821464) (lf 286725) (lf 286725)) (node (lf 7084274890716363292816) (lf 954868680561950784) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14161584323) (lf 1130500274499485732) (lf 14161584323) (lf 14161584323)) (lf 16175177905)) (node (node (lf 112711552835717) (lf 864776897476165660) (lf 112711552835717) (lf 112711552835717)) (node (lf 828759099600830600) (lf 9150566957436944203852) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13758931085) (lf 1130522266477199422) (lf 13758931085) (lf 13758931085)) (lf 3285391)) (node (node (lf 83418980840616371656237060) (lf 954857685445673004) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737416605713) (lf 9150666050922397696102) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769369) (lf 828750301761896460) (lf 66526963769369) (lf 66526963769369)) (lf 3285391)) (node (node (lf 32437539397651) (lf 1080962874132398132) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711622837) (lf 138001058529300) (lf 16711622837) (lf 16711622837)) (node (lf 131407143526567) (lf 828755800930730020) (lf 131407143526567) (lf 131407143526567)) (lf 1035947767908483083))) (node (node (node (lf 106663500726404) (lf 9150503878454858579992) (lf 106663500726404) (lf 106663500726404)) (node (lf 12013838499) (lf 1116998268757999680) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 1103489671985922086) (lf 117111747289283) (lf 117111747289283)) (lf 2056403)) (node (node (lf 81605370723245044590002182) (lf 981870487788011548) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 837765199746654370) (lf 1026937269984690260) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5704933395) (lf 1103503968992739416) (lf 5704933395) (lf 5704933395)) (lf 3260687)) (node (node (lf 117110136283269) (lf 1035922479409578028) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686381) (lf 1103478674856214536) (lf 16174686381) (lf 16174686381)) (node (lf 137453853434058) (lf 101165002080276) (lf 137453853434058) (lf 137453853434058)) (lf 85768349646859)) (node (node (lf 17594132414476) (lf 9150449853951027707962) (lf 17594132414476) (lf 17594132414476)) (node (lf 1126004372998078634) (lf 134702523662358) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66528037642313) (lf 855775195645329446) (lf 66528037642313) (lf 66528037642313)) (lf 1080990361923141643))) (node (node (node (lf 11074117765) (lf 8855464059666025971736) (lf 11074117765) (lf 11074117765)) (node (lf 12148056227) (lf 1117004865827602504) (lf 12148056227) (lf 12148056227)) (node (lf 57729259970569) (lf 138000118644778) (lf 57729259970569) (lf 57729259970569)) (lf 991320)) (node (node (lf 10805715081) (lf 810742495758942252) (lf 10805715081) (lf 10805715081)) (node (lf 130303739125901) (lf 1035947767908532314) (lf 130303739125901) (lf 130303739125901)) (node (lf 396363501956268052) (lf 7969669054559328321544) (lf 396363501956268052) (lf 396363501956268052)) (lf 3244321)) (node (node (lf 48929945346069) (lf 8412580087702768582708) (lf 48929945346069) (lf 48929945346069)) (node (lf 417811) (lf 1130534357481406472) (lf 417811) (lf 417811)) (node (lf 6510329888) (lf 792716001010728982) (lf 6510329888) (lf 6510329888)) (lf 1026919677798285323)) (node (node (lf 6375596059) (lf 981886980462428218) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299262110) (lf 138000118136858) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1080994217999302828) (lf 1071961177267748926) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 6862963498122637312024))) (node (node (node (lf 83572548509828) (lf 8412526031313100505116) (lf 83572548509828) (lf 83572548509828)) (node (lf 6912598055) (lf 7114326088) (lf 6912598055) (lf 6912598055)) (node (lf 13691871426) (lf 138001461477438) (lf 13691871426) (lf 13691871426)) (lf 7449862207)) (node (node (lf 12013707411) (lf 8412580083304722071596) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 1080989262411497568) (lf 4228243495) (lf 4228243495)) (node (lf 2023641) (lf 6124985642184786214924) (lf 2023641) (lf 2023641)) (lf 3211569)) (node (node (lf 101715094462601) (lf 918833286473154612) (lf 101715094462601) (lf 101715094462601)) (node (lf 1098979476296319140) (lf 134702523580428) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 57181383442500) (lf 972874282441244698) (lf 57181383442500) (lf 57181383442500)) (lf 981890277923356683)) (node (node (lf 53328528777241) (lf 9150666026733141884986) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744801) (lf 138001058627616) (lf 141300197744801) (lf 141300197744801)) (lf 132507192058031) (lf 9150395792063801491480)))) (node (node (node (node (lf 155659) (lf 8855301930079440338968) (lf 155659) (lf 155659)) (node (lf 864779649745617040) (lf 8855392024062220468288) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1859779) (lf 1130514568150859812) (lf 1859779) (lf 1859779)) (lf 811059)) (node (node (lf 918828891648401540) (lf 85768350007324) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101166882275464) (lf 1080976068271931468) (lf 101166882275464) (lf 101166882275464)) (node (lf 6375989323) (lf 1130534361105285182) (lf 6375989323) (lf 6375989323)) (lf 3211529)) (node (node (lf 99516339626131) (lf 981879283209945132) (lf 99516339626131) (lf 99516339626131)) (node (lf 11215908654132681342992) (lf 1103463281693196296) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711884953) (lf 828755799320117260) (lf 16711884953) (lf 16711884953)) (lf 3219847)) (node (node (lf 50031738707987) (lf 9150620987438333214772) (lf 50031738707987) (lf 50031738707987)) (node (lf 136902151184537) (lf 1103500665894404116) (lf 136902151184537) (lf 136902151184537)) (node (lf 16040911015) (lf 101166076461092) (lf 16040911015) (lf 16040911015)) (lf 125351037239303))) (node (node (node (lf 2483101701) (lf 8855392002071987912728) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 9150611986836148224064) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 1130522264866586662) (lf 117111747289221) (lf 117111747289221)) (lf 1728691)) (node (node (lf 11678236816) (lf 1035913683048071196) (lf 11678236816) (lf 11678236816)) (node (lf 102266259726498) (lf 1117009263874277460) (lf 102266259726498) (lf 102266259726498)) (node (lf 14295916739) (lf 134705073422430) (lf 14295916739) (lf 14295916739)) (lf 3195157)) (node (node (lf 7822230218758660702340) (lf 1116987273641803820) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953460881) (lf 1103486371437723656) (lf 12953460881) (lf 12953460881)) (node (lf 53332690034767) (lf 7010483405318030360596) (lf 53332690034767) (lf 53332690034767)) (lf 1080949679992307723)) (node (node (lf 87971467526284) (lf 1026922976333332538) (lf 87971467526284) (lf 87971467526284)) (node (lf 1564735) (lf 1130514567211335702) (lf 1564735) (lf 1564735)) (node (lf 61030076604459) (lf 101166479114282) (lf 61030076604459) (lf 61030076604459)) (lf 136347495776263))) (node (node (node (lf 13221798021) (lf 1080947480969691160) (lf 13221798021) (lf 13221798021)) (node (lf 12148121765) (lf 1035944469373550664) (lf 12148121765) (lf 12148121765)) (node (lf 50033081294923) (lf 1130507971886301232) (lf 50033081294923) (lf 50033081294923)) (lf 1153058410315284664)) (node (node (lf 1319057) (lf 8412526040109193527340) (lf 1319057) (lf 1319057)) (node (lf 1062946280693907620) (lf 8486529214475047567450) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 117112149942421) (lf 7969714090555602108424) (lf 117112149942421) (lf 117112149942421)) (lf 3162407)) (node (node (lf 18143619751945) (lf 9150449850652492824628) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824099) (lf 1130485979237498892) (lf 12550824099) (lf 12550824099)) (node (lf 7181475939) (lf 720658410730946582) (lf 7181475939) (lf 7181475939)) (lf 1116991671687872523)) (node (node (lf 10805829783) (lf 1035930175722487866) (lf 10805829783) (lf 10805829783)) (node (lf 105565935485086) (lf 138001460477978) (lf 105565935485086) (lf 105565935485086)) (node (lf 62129856929871) (lf 972888582535184458) (lf 62129856929871) (lf 62129856929871)) (lf 8043555118842196099096))) (node (node (node (lf 614411) (lf 837755297430192156) (lf 614411) (lf 614411)) (node (lf 15503581351) (lf 125351439925320) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 134704671424600) (lf 1679437) (lf 1679437)) (lf 7382745150)) (node (node (lf 945853788350218387) (lf 954857684640268332) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 11879702695) (lf 1117019159478976608) (lf 11879702695) (lf 11879702695)) (node (lf 2023647) (lf 7010429357724455305228) (lf 2023647) (lf 2023647)) (lf 3350935)) (node (node (lf 119307817394325) (lf 954862083492184116) (lf 119307817394325) (lf 119307817394325)) (node (lf 1098979476296204436) (lf 1103500665357533196) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 125909316706469) (lf 828753601639006240) (lf 125909316706469) (lf 125909316706469)) (lf 1080969471201902603)) (node (node (lf 53330676293657) (lf 105559559307328) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197630113) (lf 1130514567882424352) (lf 141300197630113) (lf 141300197630113)) (lf 16108085422) (lf 7822257240352062128152)))) (node (node (node (node (lf 548899) (lf 981868287690866712) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 8486484164185122619456) (lf 2885984291) (lf 2885984291)) (node (lf 46734412128323) (lf 134701181108260) (lf 46734412128323) (lf 46734412128323)) (lf 2056437)) (node (node (lf 139271) (lf 1116978477548503068) (lf 139271) (lf 139271)) (node (lf 58827831894059) (lf 8855473095452583051340) (lf 58827831894059) (lf 58827831894059)) (node (lf 1966284) (lf 1130525565414785092) (lf 1966284) (lf 1966284)) (lf 3178765)) (node (node (lf 99516339658901) (lf 9150566939844758159404) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124835161333678096) (lf 1103469878763061256) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232909905947) (lf 101164465848332) (lf 52232909905947) (lf 52232909905947)) (lf 1035911484024225803)) (node (node (lf 85232590957989897410068490) (lf 864793387868880954) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576115739) (lf 137998642249748) (lf 34638576115739) (lf 34638576115739)) (node (lf 66527500755045) (lf 828759099599880230) (lf 66527500755045) (lf 66527500755045)) (lf 131948912312331))) (node (node (node (lf 2483200005) (lf 981868288764755992) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 1080969471202246720) (lf 1351717) (lf 1351717)) (node (lf 954875284410613892) (lf 1130534359494672422) (lf 954875284410613892) (lf 954875284410613892)) (lf 2007253)) (node (node (lf 3288473613) (lf 8486529180390187106332) (lf 3288473613) (lf 3288473613)) (node (lf 24741897609229) (lf 9150611997831264501844) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728659) (lf 138004682096744) (lf 1728659) (lf 1728659)) (lf 3227927)) (node (node (lf 10256524826167014998022) (lf 837768493180338228) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8855301943827497320592) (lf 1130514566271811592) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376087631) (lf 828753600833699860) (lf 6376087631) (lf 6376087631)) (lf 981879282806915079)) (node (node (lf 87971467526284) (lf 1116994970222919738) (lf 87971467526284) (lf 87971467526284)) (node (lf 532543) (lf 1130525562327777302) (lf 532543) (lf 532543)) (node (lf 60480320782378) (lf 855777394668585002) (lf 60480320782378) (lf 60480320782378)) (lf 6862891440528599253016))) (node (node (node (lf 1122313) (lf 8043555121041219354652) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 119853210615880) (lf 15369412773) (lf 15369412773)) (node (lf 58829979639883) (lf 1103500667773452336) (lf 58829979639883) (lf 58829979639883)) (lf 2056411)) (node (node (lf 1812111379) (lf 8043618180232095678508) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 1035947768177016922) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 855785093397463048) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3309863)) (node (node (lf 396334361072533512) (lf 98962489540660) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 29140480991253) (lf 1130491476795719692) (lf 29140480991253) (lf 29140480991253)) (node (lf 15504023779) (lf 972878684648833046) (lf 15504023779) (lf 15504023779)) (lf 102261695397895)) (node (node (lf 14966579351) (lf 1026922976736215098) (lf 14966579351) (lf 14966579351)) (node (lf 35738289045536) (lf 138003608223770) (lf 35738289045536) (lf 35738289045536)) (node (lf 7584211023) (lf 909831585313407038) (lf 7584211023) (lf 7584211023)) (lf 7527082313574408159256))) (node (node (node (lf 80999653353768227677749252) (lf 8855274910680699322396) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11208532105) (lf 1080990361923141704) (lf 11208532105) (lf 11208532105)) (node (lf 42336164282380) (lf 16443179112) (lf 42336164282380) (lf 42336164282380)) (lf 141303889133760)) (node (node (lf 29139004497941) (lf 1035922479140896812) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 1035953265735155812) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 8191020978444014092300) (lf 53332287332425) (lf 53332287332425)) (lf 3260747)) (node (node (lf 101715631349897) (lf 9150539922645040398388) (lf 101715631349897) (lf 101715631349897)) (node (lf 4161159206) (lf 1130534357749841932) (lf 4161159206) (lf 4161159206)) (node (lf 1099004218327990436) (lf 882806692772347936) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 112157300195339)) (node (node (lf 87046201075363972919787536) (lf 1080969471201968192) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1153027620231053472) (lf 1130525562998865952) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 62129856913457) (lf 8486340027006813945880)))) (node (node (node (node (lf 1597573) (lf 83569997840408) (lf 1597573) (lf 1597573)) (node (lf 3422904355) (lf 1026926274868412480) (lf 3422904355) (lf 3422904355)) (node (lf 55531042086981) (lf 1130500274633703462) (lf 55531042086981) (lf 55531042086981)) (lf 2056439)) (node (node (lf 385031) (lf 8412670146501176623132) (lf 385031) (lf 385031)) (node (lf 90068884532267569981440010) (lf 981901273442500692) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1966224) (lf 1130525565817438282) (lf 1966224) (lf 1966224)) (lf 3293453)) (node (node (lf 117110136316053) (lf 1116987273641721900) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460911) (lf 1103473177297993736) (lf 12953460911) (lf 12953460911)) (node (lf 51683154083866) (lf 6493929535256949604372) (lf 51683154083866) (lf 51683154083866)) (lf 837755296490422283)) (node (node (lf 15944730714125) (lf 8412580091001303466042) (lf 15944730714125) (lf 15944730714125)) (node (lf 34088820293658) (lf 1130493676490096662) (lf 34088820293658) (lf 34088820293658)) (node (lf 66527500755017) (lf 972878685722574886) (lf 66527500755017) (lf 66527500755017)) (lf 125351439925259))) (node (node (node (lf 10000343173) (lf 83569998037016) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 112156629106760) (lf 55528894341157) (lf 55528894341157)) (node (lf 1892547) (lf 1130507971483648042) (lf 1892547) (lf 1892547)) (lf 2023655)) (node (node (lf 9731940489) (lf 1080949679992946716) (lf 9731940489) (lf 9731940489)) (node (lf 24741830492172) (lf 1080980466318524500) (lf 24741830492172) (lf 24741830492172)) (node (lf 46734814781461) (lf 7969660047360073564168) (lf 46734814781461) (lf 46734814781461)) (lf 3195163)) (node (node (lf 86871620378770) (lf 7527136372163099492404) (lf 86871620378770) (lf 86871620378770)) (node (lf 3557187619) (lf 1130525561388253192) (lf 3557187619) (lf 3557187619)) (node (lf 14967062686) (lf 855785094202769428) (lf 14967062686) (lf 14967062686)) (lf 864790088797028363)) (node (node (lf 4228128799) (lf 9150503897146556252218) (lf 4228128799) (lf 4228128799)) (node (lf 516143) (lf 134700912082970) (lf 516143) (lf 516143)) (node (lf 16175177901) (lf 855780693203468336) (lf 16175177901) (lf 16175177901)) (lf 8412417942723020161048))) (node (node (node (lf 9740205138888510980100) (lf 7084360458003596869660) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 1080983764853276744) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 134701986414640) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2105589)) (node (node (lf 5570224147) (lf 864785691287486508) (lf 5570224147) (lf 5570224147)) (node (lf 7449485359) (lf 1117012562409242714) (lf 7449485359) (lf 7449485359)) (node (lf 1777875) (lf 5534689831825006821388) (lf 1777875) (lf 1777875)) (lf 3244331)) (node (node (lf 119307280507029) (lf 1080962874132201524) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557064724) (lf 1103475376589717516) (lf 3557064724) (lf 3557064724)) (node (lf 15504007331) (lf 855771894291628058) (lf 15504007331) (lf 15504007331)) (lf 1116994970222805003)) (node (node (lf 53328528793629) (lf 8855473085556978401338) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362469408) (lf 1130494776672829472) (lf 4362469408) (lf 4362469408)) (lf 7449960495) (lf 8412526029114077249560))) (node (node (node (lf 112710479126669) (lf 8043645193033766928412) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589989) (lf 1117024657037197384) (lf 12416589989) (lf 12416589989)) (node (lf 130305886871749) (lf 1103489673596534846) (lf 130305886871749) (lf 130305886871749)) (lf 3219847)) (node (node (lf 46732801187861) (lf 8043699245025388494892) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 1117018059967381604) (lf 16040583343) (lf 16040583343)) (node (lf 48933972287513) (lf 101164465209356) (lf 48933972287513) (lf 48933972287513)) (lf 3178857)) (node (node (lf 6789122479188201341064) (lf 9150566944242804670516) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526453) (lf 1130494775867523092) (lf 12953526453) (lf 12953526453)) (node (lf 57731273482279) (lf 7969849211738563002400) (lf 57731273482279) (lf 57731273482279)) (lf 1035944469373550603)) (node (node (lf 88521223381137) (lf 8412634137495366893632) (lf 88521223381137) (lf 88521223381137)) (node (lf 5570650179) (lf 1130494776941264932) (lf 5570650179) (lf 5570650179)) (lf 7584153648) (lf 864774696171208728))))) (node (node (node (node (node (lf 548869) (lf 8412580072309605793816) (lf 548869) (lf 548869)) (node (lf 725166411895472272) (lf 8412670166292385923136) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15235326147) (lf 134702523777060) (lf 15235326147) (lf 15235326147)) (lf 17248952497)) (node (node (lf 112711552966797) (lf 8855301932278463594524) (lf 112711552966797) (lf 112711552966797)) (node (lf 101166882275492) (lf 1026932871938179148) (lf 101166882275492) (lf 101166882275492)) (node (lf 15906480269) (lf 1130525565012131902) (lf 15906480269) (lf 15906480269)) (lf 3293443)) (node (node (lf 86321931657363) (lf 954857686116761644) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446957) (lf 1117024657037197418) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426767385) (lf 7010483400919983849484) (lf 66526426767385) (lf 66526426767385)) (lf 3342703)) (node (node (lf 50029725442067) (lf 1116991671688233012) (lf 50029725442067) (lf 50029725442067)) (node (lf 136901614280857) (lf 1130507970007253012) (lf 136901614280857) (lf 136901614280857)) (node (lf 15504007335) (lf 765702103586127908) (lf 15504007335) (lf 15504007335)) (lf 119853881704455))) (node (node (node (lf 1089541) (lf 8043735262827291246616) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 8486529200181396406336) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311491) (lf 1130511269750145062) (lf 125907840311491) (lf 125907840311491)) (lf 2056371)) (node (node (lf 1302673) (lf 8855419025868775440412) (lf 1302673) (lf 1302673)) (node (lf 95669055742114) (lf 1035944469373648980) (lf 95669055742114) (lf 95669055742114)) (node (lf 6107586627) (lf 1130525566756962392) (lf 6107586627) (lf 6107586627)) (lf 3293455)) (node (node (lf 6641530511650192507012) (lf 8855473077860397006892) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766673) (lf 1130500272620437512) (lf 106114751766673) (lf 106114751766673)) (node (lf 137453652033738) (lf 855765297221812244) (lf 137453652033738) (lf 137453652033738)) (lf 1026906483658555403)) (node (node (lf 15944663597068) (lf 954865381221662778) (lf 15944663597068) (lf 15944663597068)) (node (lf 137451705688242) (lf 138001058545686) (lf 137451705688242) (lf 137451705688242)) (node (lf 13282196226605860044900) (lf 828759099868315690) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 1117019159478976523))) (node (node (node (lf 13221601413) (lf 9150611964845915668504) (lf 13221601413) (lf 13221601413)) (node (lf 15369281699) (lf 981901273039798344) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745161) (lf 1130534359763107882) (lf 57730333745161) (lf 57730333745161)) (lf 8121024600)) (node (node (lf 11879456905) (lf 7822230229749414133804) (lf 11879456905) (lf 11879456905)) (node (lf 97318390243469) (lf 119853881753690) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734747664404) (lf 675614717875765256) (lf 46734747664404) (lf 46734747664404)) (lf 3277089)) (node (node (lf 18143619768329) (lf 8486367063997741006900) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550840499) (lf 1103463281961631756) (lf 12550840499) (lf 12550840499)) (node (lf 6510280736) (lf 6493974572352735019030) (lf 6510280736) (lf 6510280736)) (lf 98963160465419)) (node (node (lf 4228112407) (lf 8855419042361449857082) (lf 4228112407) (lf 4228112407)) (node (lf 105565935583406) (lf 138000520839194) (lf 105565935583406) (lf 105565935583406)) (node (lf 1957999) (lf 909834889216999492) (lf 1957999) (lf 1957999)) (lf 7084324427007554584600))) (node (node (node (lf 106507) (lf 8855247889082935050268) (lf 106507) (lf 106507)) (node (lf 10847144907794593103878) (lf 131948912312392) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14631403723) (lf 134703329247300) (lf 14631403723) (lf 14631403723)) (lf 901214)) (node (node (lf 14161191059) (lf 864785693569187884) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 1117018059967332448) (lf 7449468967) (lf 7449468967)) (node (lf 1777815) (lf 6272559594774731063308) (lf 1777815) (lf 1777815)) (lf 3244337)) (node (node (lf 119307280507017) (lf 8855355988668131672116) (lf 119307280507017) (lf 119307280507017)) (node (lf 1098979476296319124) (lf 138001058463756) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 57181383442468) (lf 1071953475719790618) (lf 57181383442468) (lf 57181383442468)) (lf 105559559241739)) (node (node (lf 53328528777233) (lf 918839882200711232) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115288670369) (lf 1130507970812559392) (lf 106115288670369) (lf 106115288670369)) (lf 16108085478) (lf 7084387477402337886232)))) (node (node (node (node (lf 286731) (lf 9150449835259330035736) (lf 286731) (lf 286731)) (node (lf 864779649611399312) (lf 9150539929242110165056) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 14161633475) (lf 1103500666968145956) (lf 14161633475) (lf 14161633475)) (lf 679987)) (node (node (lf 918828892453732493) (lf 1026906483658915868) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101166882259080) (lf 1117004865827766348) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449731147) (lf 1130514570298343492) (lf 7449731147) (lf 7449731147)) (lf 3227913)) (node (node (lf 117108525670547) (lf 8412697176895033917484) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124835161333678124) (lf 1103464381204840456) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 136903762026649) (lf 765688909446594572) (lf 136903762026649) (lf 136903762026649)) (lf 837753097467133963)) (node (node (lf 85231410240267290920763402) (lf 1080962874132480052) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622809) (lf 1130522263658627092) (lf 16711622809) (lf 16711622809)) (node (lf 16577781927) (lf 7231979450987862016036) (lf 16577781927) (lf 16577781927)) (lf 125351037239307))) (node (node (node (lf 4630585349) (lf 9150539907251877609496) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 1035933474525855808) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311429) (lf 1130525563401519142) (lf 125907840311429) (lf 125907840311429)) (lf 9224480056518695862450)) (node (node (lf 1187857) (lf 85769021292572) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 8486529211176512684116) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 138003608305758) (lf 14295916691) (lf 14295916691)) (lf 3227925)) (node (node (lf 7822230220957683957892) (lf 9150666019036560490540) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174817457) (lf 1130507969201946632) (lf 16174817457) (lf 16174817457)) (node (lf 6510338139) (lf 7969714097152671875092) (lf 6510338139) (lf 6510338139)) (lf 1116978477548142603)) (node (node (lf 10738704532) (lf 1035930175722291258) (lf 10738704532) (lf 10738704532)) (node (lf 4362592315) (lf 1103500666028621846) (lf 4362592315) (lf 4362592315)) (node (lf 58830516477995) (lf 1071957877793341482) (lf 58830516477995) (lf 58830516477995)) (lf 136347495776267))) (node (node (node (lf 73735) (lf 1116976278525526040) (lf 73735) (lf 73735)) (node (lf 11611185285) (lf 116555346772040) (lf 11611185285) (lf 11611185285)) (node (lf 58829174317131) (lf 1103489672657010736) (lf 58829174317131) (lf 58829174317131)) (lf 9445854497302812229816)) (node (node (lf 1450129) (lf 9150395803058917769260) (lf 1450129) (lf 1450129)) (node (lf 1062946280693907596) (lf 1026940568922259546) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307415701) (lf 720650714149552136) (lf 119311307415701) (lf 119311307415701)) (lf 3211559)) (node (node (lf 48930482233365) (lf 918833285130944564) (lf 48930482233365) (lf 48930482233365)) (node (lf 12550824083) (lf 134699569856524) (lf 12550824083) (lf 12550824083)) (node (lf 7181492323) (lf 828753600967917590) (lf 7181492323) (lf 7181492323)) (lf 864793387331960843)) (node (node (lf 12819112095) (lf 102261695709242) (lf 12819112095) (lf 12819112095)) (node (lf 105015844126878) (lf 138001863180314) (lf 105015844126878) (lf 105015844126878)) (node (lf 62129856929839) (lf 7969876249829001691198) (lf 62129856929839) (lf 62129856929839)) (lf 774702705234247704))) (node (node (node (lf 1155085) (lf 8043618171436002656284) (lf 1155085) (lf 1155085)) (node (lf 126455515504802) (lf 1080989262411497544) (lf 126455515504802) (lf 126455515504802)) (node (lf 42336231399437) (lf 138003206307928) (lf 42336231399437) (lf 42336231399437)) (lf 17249018097)) (node (node (lf 1220629) (lf 981879282807144492) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 131948912394336) (lf 12819243183) (lf 12819243183)) (node (lf 1826967) (lf 7231790286609372577804) (lf 1826967) (lf 1826967)) (lf 3178821)) (node (node (lf 101715094446217) (lf 8412670159695316156468) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228276263) (lf 1103503963892465676) (lf 4228276263) (lf 4228276263)) (node (lf 130307497435301) (lf 7010528447911373914144) (lf 130307497435301) (lf 130307497435301)) (lf 1116998268757737483)) (node (node (lf 53330676293649) (lf 1026926274868215872) (lf 53330676293649) (lf 53330676293649)) (node (lf 869299194036617376) (lf 1103500666699710496) (lf 869299194036617376) (lf 869299194036617376)) (lf 131957436235950) (lf 8043618169236979400728)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83569326751768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422855203) (lf 981890278997311552) (lf 3422855203) (lf 3422855203)) (node (lf 46734412161093) (lf 137999715991588) (lf 46734412161093) (lf 46734412161093)) (lf 2007267)) (node (node (lf 253969) (lf 918820092333621276) (lf 253969) (lf 253969)) (node (lf 90067113590792198824411146) (lf 9150621000632472748108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1671312) (lf 134703328591940) (lf 1671312) (lf 1671312)) (lf 3195149)) (node (node (lf 117108525703317) (lf 1026915279752134700) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702701) (lf 1130491476527284232) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 7231979437793722482700) (lf 52232909840411) (lf 52232909840411)) (lf 1116976278524854279)) (node (node (lf 1286173) (lf 7822284280641524072506) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 1130534358286712852) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731273498697) (lf 855785095410728998) (lf 57731273498697) (lf 57731273498697)) (lf 136347495694343))) (node (node (node (lf 4630683653) (lf 8855419023669752184856) (lf 4630683653) (lf 4630683653)) (node (lf 29140078338083) (lf 1116998268758081600) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026932878448541828) (lf 1103478677137915946) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2007221)) (node (node (lf 2214731785) (lf 9150611967044938924060) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 1035944469642133588) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 5460866824533992112136) (lf 14698569923) (lf 14698569923)) (lf 3277079)) (node (node (lf 10268893331) (lf 837768493851426868) (lf 10268893331) (lf 10268893331)) (node (lf 1466419) (lf 1103500665089097736) (lf 1466419) (lf 1466419)) (node (lf 6376087583) (lf 7010528441314304147476) (lf 6376087583) (lf 6376087583)) (lf 94564442800139)) (node (node (lf 1302559) (lf 8043699252721969889338) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 134700241584150) (lf 4362592303) (lf 4362592303)) (node (lf 58830449360938) (lf 8781505956480817807402) (lf 58830449360938) (lf 58830449360938)) (lf 7084252369413516525592))) (node (node (node (lf 40133852274697) (lf 774704904257503260) (lf 40133852274697) (lf 40133852274697)) (node (lf 15369281669) (lf 1026940568519524424) (lf 15369281669) (lf 15369281669)) (node (lf 58829979607107) (lf 1130522265537675312) (lf 58829979607107) (lf 58829979607107)) (lf 2056379)) (node (node (lf 3422724115) (lf 837764095133827116) (lf 3422724115) (lf 3422724115)) (node (lf 3288719403) (lf 8855473103149164445786) (lf 3288719403) (lf 3288719403)) (node (lf 1098995421161226388) (lf 972878683709308936) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326247)) (node (node (lf 88520954929301) (lf 1026919677798449204) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557179428) (lf 1103472078054785036) (lf 3557179428) (lf 3557179428)) (node (lf 15369789635) (lf 101165136936982) (lf 15369789635) (lf 15369789635)) (lf 102261695397899)) (node (node (lf 14966841503) (lf 8855464078357723643962) (lf 14966841503) (lf 14966841503)) (node (lf 4362584112) (lf 16845176858) (lf 4362584112) (lf 4362584112)) (node (lf 7449960551) (lf 972881980096708670) (lf 7449960551) (lf 7449960551)) (lf 7822230218754297856024))) (node (node (node (lf 81000833945388945089052676) (lf 9150422815860589019164) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589991) (lf 1117019159478976584) (lf 12416589991) (lf 12416589991)) (node (lf 5167939596) (lf 16845832296) (lf 5167939596) (lf 5167939596)) (lf 3162371)) (node (node (lf 46731190542357) (lf 94565114118188) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452267) (lf 8855473108646722584676) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 666609717644263436) (lf 66526963769429) (lf 66526963769429)) (lf 3211615)) (node (node (lf 119307817394313) (lf 981883681256456244) (lf 119307817394313) (lf 119307817394313)) (node (lf 4161159190) (lf 1130485979774369812) (lf 4161159190) (lf 4161159190)) (node (lf 9003074083391570215076) (lf 909828290536620064) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1080976068271767563)) (node (node (lf 88521357631641) (lf 1116998268757803072) (lf 88521357631641) (lf 88521357631641)) (node (lf 1153027619828400288) (lf 134700912672800) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 7584202856) (lf 837753100688637976)))) (node (node (node (node (lf 1335443) (lf 1080947480969412632) (lf 1335443) (lf 1335443)) (node (lf 6644129827) (lf 1035933474257371200) (lf 6644129827) (lf 6644129827)) (node (lf 97926090784102505085681668) (lf 134702523793446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2023651)) (node (node (lf 647175) (lf 8855392004271011168284) (lf 647175) (lf 647175)) (node (lf 102816082665643) (lf 981901274113589332) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 134703731245130) (lf 1728595) (lf 1728595)) (lf 3162383)) (node (node (lf 99516339626117) (lf 1026915280154820652) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686383) (lf 1130494775062216712) (lf 16174686383) (lf 16174686383)) (node (lf 51683154018330) (lf 828744804740546580) (lf 51683154018330) (lf 51683154018330)) (lf 864776894657298443)) (node (node (lf 18143888187405) (lf 8486367067296275890234) (lf 18143888187405) (lf 18143888187405)) (node (lf 34088820228122) (lf 1130494776001740822) (lf 34088820228122) (lf 34088820228122)) (node (lf 66528037642341) (lf 999900283486847014) (lf 66528037642341) (lf 66528037642341)) (lf 1080989262411497483))) (node (node (node (lf 11074084997) (lf 1080947480969609240) (lf 11074084997) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 1035940071326974024) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1884354) (lf 1130514568553513002) (lf 1884354) (lf 1884354)) (lf 2039929)) (node (node (lf 10805715085) (lf 1116978477548781596) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292645) (lf 1117009263874359380) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 666607518621007880) (lf 48933972254741) (lf 48933972254741)) (lf 3244315)) (node (node (lf 1253401) (lf 7822284277342989189172) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 134699302060040) (lf 3557187603) (lf 3557187603)) (node (lf 53332690018337) (lf 972878684514615316) (lf 53332690018337) (lf 53332690018337)) (lf 918833285130780683)) (node (node (lf 6375612447) (lf 954865382027067450) (lf 6375612447) (lf 6375612447)) (node (lf 516127) (lf 137999446966298) (lf 516127) (lf 516127)) (node (lf 15906676941) (lf 882809992917844030) (lf 15906676941) (lf 15906676941)) (lf 702645111867277336))) (node (node (node (lf 9740205143287027277830) (lf 810733699665920028) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 125906229436549) (lf 1117012562409111624) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385788735498) (lf 138000521297968) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2105581)) (node (node (lf 3422773267) (lf 7822284272944942678060) (lf 3422773267) (lf 3422773267)) (node (lf 3154468903) (lf 9150666044325327929434) (lf 3154468903) (lf 3154468903)) (node (lf 1827033) (lf 666609712409772044) (lf 1827033) (lf 1827033)) (lf 3260715)) (node (node (lf 88520954929289) (lf 1116991671688036404) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973740181) (lf 1130496974353940492) (lf 101716973740181) (lf 101716973740181)) (node (lf 1035953273856082082) (lf 972865486348091418) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 105557948628999)) (node (node (lf 35736342749209) (lf 9150620990736868098106) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691389105) (lf 1130496975696117792) (lf 106115691389105) (lf 106115691389105)) (lf 7449927759) (lf 8486313005409049673752))) (node (node (node (lf 112711552868493) (lf 864776896805077020) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879620745) (lf 954875277631717452) (lf 11879620745) (lf 11879620745)) (node (lf 112713566560397) (lf 1130511271360757822) (lf 112713566560397) (lf 112713566560397)) (lf 3227907)) (node (node (lf 46732801122309) (lf 918828888426643500) (lf 46732801122309) (lf 46732801122309)) (node (lf 8781505959783715651750) (lf 9150666049822886068324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426865689) (lf 855760899175301132) (lf 66526426865689) (lf 66526426865689)) (lf 3228009)) (node (node (lf 7969714099905612644488) (lf 1026919677798645812) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115288703129) (lf 1103478675661520916) (lf 106115288703129) (lf 106115288703129)) (node (lf 61029942616103) (lf 855771897110446112) (lf 61029942616103) (lf 61029942616103)) (lf 1117009263874179083)) (node (node (lf 106113677893785) (lf 8855355995265201438784) (lf 106113677893785) (lf 106113677893785)) (node (lf 6644392003) (lf 1103475378200330276) (lf 6644392003) (lf 6644392003)) (lf 17248952559) (lf 7527136356769936703512))))))
set_option maxRecDepth 524288 in
private def p34561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a26028802d016e051c732c059014a39943454095830a0be414a8ea9042a0b8c03581cf03a6075c0db865b059a195c32a82b1012a0f1c1e8830d0dc6389433c86d9053216b45d680511cd9025632a809501763a247468bec9d53073c0e981d7036e30e45e28ba118862f7c16e806900a2124405d80a50d3e19e437182dd0cae0f1c1e883150bea3112753c7050d813a26171806b0caa123c2d6891105321b6c33e86a1014a02ec5df851717e939b6171806b18a630345f68c9d056202ec2488e6a852b195c75341858cb6195c14a81851cda0be474482cd1d4f08a41564ea3842a01ac242847b1936328c01c83fb002d3a6632b8e989cdb061414a865b0cae3a8c0db8e6d17f60f8c1668ea585ea0f3a751cea318c23a2632b8e89078d3a8e0c28c35052a0abc32d8301059a0bd45ec80691d463a7405d8bfb1d2e31ea751c2f51cb2397405681d719613a7616c80530cae39d67398e6a830b06140db8e9d052a0b0c623806b058e318416b81d7196239740e98bbb00a2073c5fd80bb014a1a7c33c86e3055e0c3432b8e7387a20f1a0c2c657030a0be41e741859d3a0a541638c611d462d1405c82c3188e30d410c80531ce6065c5ec80451cb2022c16b806b055e195c1e383d1061a1b8c33c848508f619dc36c8c9b19460a5c01783fb030a005a731ce630d9939ce7398e751d462d1273ace9d052a0b0c6238e8705f230d410c82c718c20b5c32b83c707a239d2751c28118f53a8638586cc9d3b2dd414a8e9b07c62fec05980670cb63a7462382d11d42075c0e98cb117762f6475281471d453a960288e5d1cda3a4405282df04e230d2750c2951d360bbc32b8ea09d4709fc5a24ea19d120f2a74fc70d0d793a765ba82951d360f8c5fd80b31cda0bbc03382af0cae195415f82ad1832008c0198bd9033601d434a86790d763a741e581d703a611ac6588bbb1946036c28b81909d3b0a547448e9b8cb6195c16782d305ea088c15646f5814a1af4342c70d0d41002e0c886bd0d8219f434286a10dea0294005845887c7073c32b82ef07c60f2a14ac29518f53a4606d80511d213a2e05d81f1014a399436142958cae3a2c74b829518c23a661ef83c69d2f195c0e783e107950a5673c8c47052a0ac460c8e8b17f60a045a2804f017639b416b806b1d0e075c0e98cb117762f6472e81471d2b036c749c0a51d231a8c747c6810d6a04d2745c2951cf2311c32b80a901560b5417c82ef186a318410c82b1056630645ba80450112065c1e383d107c22fec73a8281168939d673a813f029a051c5cb8bbb1d03038c09e4e75817639b402981f10d861b1433c86810d9a1a3c13380590af600bc6fe8c9a9cc71c2c34548558e1a1ab214ac65710aa0a541e348558caa39d405381d703a6073c6588bbb17b2036c42a8e5a8e6b11b422c42958cae0f3c1e88e79188e195432b8e8111aa244414a87351cea01ac1778c611cc62fec1f08c7a9d0339e47408c469d130f7c63d4e819cf60f447408e750caa01ac7458cb11d0e0b5417c82ef186a31840298e889d1701ac73d83d11d0239d432b83cf1cba195416a82f905de30d46308bd900a639ac28b80b51d16328a746c47b08cd3a2e233847b16e93a267318dfb17f53a1e32b83ce9d0b1a2436a4e838a9a16c2740c65503ae32c45ec85171cb539fe36a8e7d814a1a243534e7b8cae0f1a73cc6571cef0bd41544e759cda39ce5fd8c7b1ce3195c737c3e1078d39b60dc8bd89cd70c34734c0a51ccf1b8c732c70b0d3d398e32a80bb061a1b8c33c869f014a397429e8cb090ab2f645fd8e611cba01a432a851710aa06440d881af0d82010c046868508da1bd422c83fb090a326a730c1970332066c5cb8b751cbf010c0444e5d8caa123472dce251945396632b80a71caf02a41e74e5584aa388a1e4c6230c3a16421e3c3c901560f1a729c5010b4a1902116c6350a12193a115c22b045a18ba728c203065a0fda727c1e50a85082e066820a9c9b18c4337864c8c9718c4337864a9c9708940124e478c6212a42848e46870f04541c34e4983da0f62723c12309a50e1e3188347070e0d9a722c6350952142c08b84d29c8707a41ec4e41870618d41a3811d06cd38fe33886310716193a71ec6310c950cce32b83a707520d34153432186660c84056455f803e00842af4e3b846238e617b82a69c6f080403e81b09c6b188c30b86629c670bcc1534e318c661342717c3b506e938b600c8021086938ae1d383ab044638a617a82a69c4f13bc27580ec88c710242314e25881211aa711c63706fa0d92710c3111c3f1b3470ec70b0dc50eae32b83aa9c3718f421f416b818a05ac0324e198e0a1ada113c34706c9089611282270c5d385e31d864a9c2b05e42884205818a07340af82049c27187c31484f08ca719c43294e118c721942707c0c5039a057c1034e0d818a05dc0324e0b8a2637ec7014e0982da1442107c0e30251082610780a70411381e31886529c0b1274053853c9c072cd428b8b3c9c0318dc12a85789bff13c431e8dfd880210fa6fdc1d10a7937e606480649bef097c12580249beb14143224df38c4a37c630c86629bdf114c28d4ded85ee0aa26f5c4530b6937a62e186629bcf114c2904de58b1a37722e7c4ad095e00922e6c5cd0b9e02926f1c3070bf937861a08ddf875e0e6a6eec22905e609ba6edc3070571) (ReplayFast.packedGroup 6 0x6ec0e08bbe9cb339bc0c2848f00da1c0c04980950cae39645d082f505521ea41578b9b01762e640dc8e9c9cb316b472c4eb78db63adc1884e598cb61964311861d0c1216445dc8b678bea15fc580467d8e062e9c75e81cf0cfa072432a853d18e519f63818ebd0f520bd432b861d078e0f4472c8e6f030a123c036809305ba19543128c3b00122d9c5e580db1bf631cc28b867d01722cac77dc03b1df33834278467d80a63a7405282af05621a84604867d008a1af4044819703212d661588b5882d700f40b54e6f812a39bc6104ef380560162752c53d185d39be04a86571d4a39bc5ee4ea5830a02540498703173e0144247806d05ba195c05d81bb014a1a7c33c86e3186617d477947a98cae39b2381cea5012a1ea43818ef79dea30a234bc70d0d2d39a673483109deb19547124703830a1c0c3d486550afe38946504ef39ce60c523d4c703012a06143d48bc31de315fc5eb4eef8caa02ec6fd8bdc8f530eb43358703030a1ea42d6865b0cb2195428b85d10c122b6a3d4ceb30e06061404982dd012a195c32a8c1b178a014c71284ef0f5230fc621848f038a029434f86790dc63ba61e383d10ba20c52756c0c31ceb01140444703830a024c16e80950caa389427787031d4a306c6218bc5187e124403687a900a613bc6218657038a3ab473a47a9815e02ec05c80b517be2c8c3d48b5e9d5b13bc6218517038a01b402982af1d5a029405780b9016a2c8c5af8ecf1dad3ab6157806d00a61a84351867d0d021af437986d104ce004400a8e59032211640cb846d00e6023c5af470389de061404982dd012a1c0c75685ad1dda2f0c7748c2e9ddb01ac029821907f20a64367870d0db53ba60c2809501261c0c75685ad0caa188c30e85171dcf164456a4ead80d613bc32a8e2517a230a464e81c509223a7405780bb017202d45f68b3516d61ea60af878780760192381c06b09de195471282dd055e0ac415987030bea0c243c38bd1185232740e2805307f2124473f47878caa123c2d687a91d5a014c77487869d5b123c2d687a900d63ab434086d107f230ca756c6550d4602942998537158d1ea60358b71182630bc0228053018602341fc846d090a1b3c64a867d07f63ab2381c4ef05ba3b9c24785ad0bc61c0c34086d10f5230bc775c05307f11ea632d86590c1219543d48adb07f23ba628b8bc29dcf0acc15882af00d613bc32a8e2505ba2dac6148c0d193a014c1fc804509221b3c368867d0d021af435187030bc60a4c32a8e2517a20b74061808909de065c64e8491038a02940c780bb01aa2fb47578b8a9dcb195c7688b009dc730a459a83f901723882492c9250b96027a770c1b90336029403b8edf8d3e1c2c34a4edd8186121476dc04701193b6605a82b706213b5e01d80889dab195c2e589da9da7195c32a8ad713ba062445c4ecf9d9e01940af8159035d3b3e01d803d03653b3635180a49d4b074c7524ec983a63a1a763c21105590fe610c8266812702540c28c1d1d923b3404980af07f2074c7528c391d8e3b3a765c15f00c93b1e01d8219178e0b9c76586cf0cfa3b1c2778c5a9d970b9c0298eca9d9f2c9c05b8be11ce20a32763cec50db61bcc62f8c530b5a145c14c845d055e11b40464c5f8caa3a321fccecd07f22c9c05b8ec717c10fe604a81851d920fe47528ecd015e312c01d8c1d1872196c311861d0c2a0a042c88c5f180a15cc166857f1d9e0232768c29313b93b3e242847b18a2314c2b185ad15e90fe65d18ecd015e024c7648185012a307417386230c3a02ac0e78bc717c2036c05b8b271d7a0a042c88c5f0afe0fe275ec6590cae3af21fcc03b00a6196c32b8c050426099c367867d0cf610fc01183f9055a005c1668039011a12146284ecd830a3b1404a8c1d05ce014c32b8ecd015606dc5e38069014a1a8c34086d118be15fc133821104320ab461c4ecd812a30740c28ecd1d4a30e410c82e700a63b2c5e38ec505ce014c32a86d10d021a8c0528ecf038a3b445f04ea58cae3a92766c069178d3b1e32b8ec7078d3b260c28ec5012a307417380531d362d8c73c806718723b2476680a51d9e2f8432a8bc7038a3b466fd8c5a9d9f06e45e34ecd84320b9c02986a30d021b44765c2670afe317a764c657078e2d8c0598be11d8f0f846254ec58caa123c761ce2518a5025632b82f9012a3aa60db83ce813f249c2eb892a812b0614754809505f2195c04f8e6d839e0f3a04fc6590cae3af4171806b1d3639e417c865704e609ec1e383cf07a2075c0e9809f1cda00245aa8b4d16b23a245854e6d97c230145938e891745002603582b3016a002204fc655013e123c7128e6c9d53025474d8e7905f2061432b8ea9079d3b067128bd086270c4c0524ebf8d2e3ade38686e4812b025413986590cae3adc0e78ebd87ee0f1a75dc7090d693ae651a85d714613ade17c8e8686271a9c18986898d121baa004c2dd0caa0c3473586e30012014433c8ba10db2389414c8eb58b5a2eb2759c06900d62f1204ac2f90cae02541e74eb1978a07045d04eaf8356397a756c6f308b53aae38586b0812b0be414a8185036e075c0e981cf1d5201ac1718095180a2e745e08bdb182602ec2488e95028e302413d8b1a812b061417c82951d520b8c03581cf03a6075c0db809517c22e8c62d84911d123aac5934e9580a23a52755c27b1895)) (q (ReplayFast.packedGroup 6 0x2f7a79fc4911cb93cf67128bec9e770eec3a74f399c3a2eea79bcf2b16993cd632a848d1c4a2eb2799cc4d06e62e8a798cebb0d7d1a1600b80a50d0a19ea797c6a7052e1b8637c86e09e5b3cb45ec4e5984463962796c397188d3bde0718ef69e57195c16082a89dbf3b7c0524f2998720e5c6264e598cae0afc1554bf19cb207c25d8cbf117613c9e60b86989e4b01ac14b4f1d87660f5a77fc6571d393b2606082c71ce93a7611482f305593a5e37080170df21a1a5f8cbf11736054c5884bf18296052458b4bb197622fc40a38b389c3b180c2f64a2f894213fc26149378d4e029248fc14106b11b6619d83588bd332342fa8c8a85ff0ab461e4295923e2f341da82ff123e2f3474b85e9178e0b6c32c865b12560fc414a8bc51d663a741668bc305020864589829901721b6470e830c852b19642f4891f179a24ac1fa829505ee24da4edc33b074124ae32b892a926f2f6432a86651bf62f5214ac91f179a17a417f8659052a2f0c4ed8937145e0fd214ac2951d3b2f3432d8e97059a09cc5e54e978cae0eec46c49378bd2247c32c89db07e20e2c1c48936945f07344f0c373173127565ec866517a924de49b85e9178e247c5e682db05fe196c32b88d913c60dcc5cc813d003e0ab45e282cd1dda09445eb859513a9276e48f8bcd0cae3c7c49bc91f07762f32495c3bb1341247e32b83c70bd20bfc5e3891f1e1a196432b83d11cda2f0c16c80531e1a19547438e97036e075c5df8bd5017638945e8806d091a39aa48fcea91e1a196c14a8eff04e60b322f4c2ff0bd2195c1e383df179517a62f483bb13b60c0464583d70c46185413e865b0ae6247c13b861d11ce28a41928317146a164c49b8a2e923f0c8c1c5832f1256247c2cf892c93b717a41dd8c648bd3195c46c832506460c5c4d08e9d0bd2195c4f086150c46187432d827704fa15cc4ea83b51916164c4ed89378bda164217fc93705fe3c2c74ecbcb07c62efc78686571d3a0a0c7648f1d0fed24de17f8f0b0c2a189c311865b0cae2f345e5827d178215cc4ea823d126e388c78f4f23876a0f5a78fc3b5134117a61da8c6485ff2f2c5e38f0b1e3e2f3432a85e901560bfc5e082b1178a0bdc5ec86650a7a2f5217fcf0b1e3e2f345e385e90cae0abc1398281162602e478a8bc3179a2f1c16d86570eae1d545e282ff04323c8614e86dd0db61c2438686d10dca0fe41da857b1e1f0c542f985e68bd30b6c32b8f0b0eae1d5415782a9178a0ac47878bc1162609cc05c8bc317ae086414e86dd0db61c2438686d10dca0fe41da857b0afe0c545ec85f30bd13c7e15786571cf23c345e28bcb1d3a3a5c7648f0f0fee2efc78ecb99028e2c4a78dcc6504e609dc60582b118993c6677a8c809e2f32042478c8c9e2b088c1554f13888a00bc02e4f118b2a190a787c28305022f1c1588bc09e1b0bf417780929e170d041dd839c9d5f02fc75746ad8d5a1c343464f0986760e72783cbc50b5a2f42782c4a10c21380e7018b129e0719546fd4ea99d523bfa780c2d705b2306a77fc30101260bf432c86571cf639b673683f69d5339e41808ea901260bf474b8ec91d0e06dc0eb85f10bda3acc2f9858d0caa2e7c60d8bdd185e014416b80bb1c4a39a42468c289dfb12343404ef3817a3b5a72fc0a71cbd3aa674e8efd1d523bc417e8e971cf23a1c77980a7016a02ec3c38b549dfb3aa477882fd1d2e39e433e8ef385fa0b640298e8703ae17b42f98eb31de639a4774848d18853bde0e9813c9de70bf416c80530be217b42bd85f31c420fe2754cef105fa195c7544ef18602024a738c70b0db12d667388b5916bd3ba632a8e25187d3b9601480769dc71c243684e71856e0acc6004e598d8a305e384868e8e07014c77946798b5a30a204fc0db1785024e04980950cf23bda049c6551c4a024c33c8c6a8127014c33c8703030a024c16e80950cb61964311861d1d3a027c14086090b223bd45d68b35194217d42bf8849028e2fb474b82f5187e3b94771492586760d5a04fc679012602540c2865b0cb2188c30e86090b22027c6068c171cb217d42bf82cd18023b94492409f85123a7404f4e598cae195472c409f8caa38946508e710bea027c74d8ed3817a1e1a738c2af056239e461f4e6f819a083272cc2f5055a008c2354bf99dea31aa340ce25185119f605d80b9162d19e60498095030a39bc33e8e710b5a19e405d8e7b07c22fe233cc1851ce216b472c867d1cde123c036809305ba025434081bb038219e45fc83e10cb61964311861d0c12164475883071de22c02758ca2f0ba23ae233cc2190cae0a6436c86790dc639cc1864e9d8cae0e241e34bf98cb61964311861d0c1216445b38bf88d03014c16e8657014a1a7c35186790d021b8c3688ee907f139c672c867d1cde014c0c2848f00da024c16e8e9d1cf23ac47388bdf0376029435186810da23b4c5918281188a30042bf821304cd3b4e02981bb014a1a8c34086d10d3e19e4345814700b20014622857f04cd39c6738867c9d6339e405780bb017202d45ef8b2316be05d43c34e9d8cfa39bc0298185091e01b4381809305ba196c1578e9d059a0a046228b230bea02e47588e689d3b3a6c1578e591cde0614247806d0126025432d86590caa188c30e82f50f523bf474e80bb177e18242c88bf90bea15fc56b8ed31602114c0438a949dfb) (q (ReplayFast.packedGroup 6 0x17c42f6857b04ce1b5437c86a7014a2ee605c860317451ea60048b9f05be0f545da8f35173201a40db80ab009e195432b8ef5175a145c2d689c50cca0e645d487a9173602dc05286a10e1a1bcc22f85d987fa0ffc30843d5801207540eb8ba9076a0f522e6c57f17710f5600481d5173e1a745cc806903ae2ea417281d1173602dc0db80ab009e19542e682670af617642f88ba3177638945d6848f014a1a7c350870b0e1a1a5436d83d517420e5c2d6829c8bb31a745cc8069173602dc5d481b7009e196418083f51256387c5dd85d91ce91a760558657042208641568ba08b9b013c00481d503ae2ea45cc8b9f03a22e6c05b806905ca06dc05586590daa1b3437c870b0d4e1b8c34e8f3307ea0c5449585f30b9a17b45dd469d83aa00240e88b9b016e2e640348b9f03ae2ea417281b7009e1b5437c86a7014a1b4438486dd0d3a02ac1ea8ba104320e5c14e85db1e710f560ea8b9900d207445cd80b70156195c1548f2b055e3d645a6409f8caa123c79e4009813e0dcc004405f81563872004cbd3179a017c5f3809f05fe04cc0558c5117f20f540278c65001239ec6468e911e6602e470f4e91815617b432a86571c4a320428b8999142e0c9415488e1052630f273dcbcd00d20bfc09981b70156013c32a82e7092239d47998e9104ce1b5437c86a7014a3bd40588c8116d2145c7958a170b5a30f273ac2e7009e02e4052869f0d461c2c38486e30da20c5413385f30b9215ec7584009979a01a417f81b7014e02ac027865703f20f9c79980b905b2387c64684911cd60abc1548c3d00120ac45b48e751815387e16c80ab0be217b42bd85f304ce387c18a4bd38156017c1ea809f0f5239ec5e982d905be0b9c5f08bdf17f639e419485ec97a702ac027865717ca0f7c5f080b917a62fec2f885ed0af617cc18a86e70e121b4413383f91d8d3b961568bde97a7171c04943d580be02ac5e98c5107aa2f343d48bbe98a307440eb8be687ab02ac099805f17a62fe41e8809f0cae39ec1ea82d905be0b9c6288f3287ab0bfc0278ee504ce1b5437c8ef5190212341ea4ee5815615ec2f88c8d1d2315fc64543d580d206dc02786a7014a02e41ea4c51987a323415483250bd92fe664387a917e92f4e1b9809e8d1f0abc14b45d397aa07445df409f80be02ac5ee87a918460ed402f8bdd03a230bc77e80ab0f52308c5e18069036e013c32a86570ba630d42f685f3013e306c15682a900460abc2358c290a2e1a041948c1d01720b6c18946818caa195c1dd8998813f017c5ee81d1185e02ac3d48c231786195432b83970d02027c4cc46818156017c5ee87a918460b842e98c350bda17cc0e88c2f1dfa07e43408c1d07ce3082340cbc300d206dc053804f01720c4c15782b305622d6c73a8bfc8ba7017c5ee81d1185e02ac3d483b98cca308a04fc5170d01017e1dc8f5f0ba6027c0a380b7036e013c6198f6900be01647a58447004e00a40158c27185a2d6c5be84850802133c21a45d3828e02dc02785d30d8a1c2434786b500b2051c0db804f000604d22e9cbf9028e02dc0db804f03e2065c5e986b10d6e1c2c382868b0dc61a943698059004e00040028029005e31440db80a701560b641868315014a099c15785f30ba602242f68b7498a3029c5b18f6718a12f4e0db80b7028e07c40cb81f51dca196432b83c703b62fe41fb81d7009e3a445e08bd50a7e2f4c09a80d101a62de4024836302e6049a772c65717f2051c05b80ab009e1a6c345868f0e161c2435886e71d222f1c16c830d055e0ac41548bc49d2306dc747c0db02692fe60eb8147016e06dc0278e99179631cc06d8bf918123da434d4bf9979601a40a380b7036e013c72c8c3b1d220b7c052848d17f11a6e0278f5a8773076c7af8147016e06dc055804f1dca2f0c611806901b60dc434d8b5b0772065c0cc8b7d1cbe0abc7b18c1b05c20e5c7b28ec917fa085414b8e8f0db93d965e18c2318360e5c5be8c210cb2196c32b83f5059a0d8c1ac89309ec70abc0278f2b058630745fe82db005a0c3402c86e9982e1b9a1dcc69b16b62f0c7af8147016e06dc055804f0cae07c47ae86c707720e5c3828c1b0dd20aa479582af061a307234dcbc300d23d7c0a380b7036e02ac0278657033607c47ae86c7072e1c1460d869b05520abc01480749ebb036c0348f5c9dcb051c05b81b7009e0dcc5e680db1dca065c7b281f09dcb0dcc7724f5f8cae0f441e38f5f06e63d8c772cc85179a036c0a380b7036e013c772805b1ed31a2c38586b102693b960538027005200bc5b48f6718fd0bfe05586570422086417f4c8583b604cc0ec8ee518fe110c6424ee5979a036c0348147016e06dc053804f026a1ac438586951ed2125c23684851dca2da27b4c0a70332066c5c38b6900863d9e242808a9ecb3a3c3624f6383b606c432b83c706e62f3406d813303b2051c0db804f026a1ac4385868b1ec63d94642c4df19093d960538443092e121463f4f63828e02dc7b0c04f00bd3d7e1e88657078e0ed46114f5d831e3a3c35f4f5b805a01627acc029033601d27abcc471cb230627aac04f1cc93d4e17082d718993d46055848f19623d3e2c685f09e9b16b464e4f4b809e00bc222805a9dfb195477e4f4985d2311a7a3c3d306293d1632a8e2518193d0e7128c8098033a246004f41983209cc63d4ec79d8e) (ReplayFast.packedGroup 6 0x3cd477e4e73828e39cc0f84f399e6a2e9a79bc2af00123bfc75982970536085460c85ad1e892e76052869f0e161a2c02e468f97422d345ce8e5f042a1a3a79ac04f028e04d2796c0091dfe3c1e14a8f0717b1117e2d6845e9e37199465145e980123bfc5e281b7009e17a272ec0091dfe2f7c5e281b7009e2d7c0cd8665188617a60ea8ba1028e3d741d781f088af0b847a443fd828e3d7202fc05f043f002405583fd043e31347a78094843f00241fe80ab043e3b147a78c60843f002477f83fd18720b845e383971d6606dc055804f0caa195c05286a10e1a1b6c7128c531e9e31842d689c5043b0a7428c821f043a18421ffc2e1072e004c00a819508ae0a721fec00901563d3c2f480091dfe3acc0db804f012a0f541fe83ff00123bfc04a83d50bd2196432b8e5d013e3cb45df8bdf07ea0e5c4d085ad1e35027e247809e9e5b07442f48009012a3bfc1ea83ff1cba3acc0db804f014a1a7c38586e30cca310c63982731e5a304a72ec0091dfe3acc0db804f17f6311c0e88cb11cba029434f870b0dc63d04796c2b106190ffe02780090bd2025477f83d5076a0ffa78dc6550cca1b240e88f3c8d9319545fc409f8caa027c24886c886e30dc43084f1983a2199462146c983a22fe21ffceff1d6606dc1fecc5117ce2f346468c3d190e07345dc8ba9014a036c350870d0d7a1bcc78c85ad0a2e117c1fe819507fe0e6430845e9801202ac36485ed012a3c6c79683d30bd13cb63648009015617b404a865903b60fd478d8f351dfe0f5475981b7009e195432d86571e723cdc5ec8c471e5a23444cc89a1059e39ac22a8c5f19453cde0048eff1d6606dc0278f369e73002477f8eb3036e013c6468f378baa39aa79ac0ab0bda17a4183892b015617b40048eff0b96311c1588f409e3719640ed800901561b242f6809507ea3bfc32b8f351e36268c51a8293077630f278dceff07a63c6c61e4f3580123bfc05586c90bda02541ea865903b60fd40db804f1e6a3acc32b8313134628d42ed8f2d19193cd61e98c8d1e6a123c78c4f3580123bfc75981b7009e39a277ecc8703aa2ea2772c69f0149399e62f8c8091a30f4c1cb88d08d93196432d82ff0c110f567a982db18790ee60528e690d3e1c2c3718f47187a0ac460542ff801202ac7a74009836e02ac02783d50012074c0e683b90bda17cc36482ff17862f746118c2f1dfa01a405b80a50d3e1c2c3718e671e8e3072733c0ab1c3a0ee217fc0ab077200240e683d5009e195c17f8e6717ea02dc02f8c5b07a6387c1088219055a310a733c6c901560ee42f8857b001207340db804f0caa195c7338bbf016e39fc77082ad004608442358bd300da2f42770ceb3178a08645e94e7f8caa12347604e678d9202ac1dc85f10af617b400481cd036e013c32a80691cce39fc7638bd3091a3cf2763c0b90c062f8273fc0ab0cae084410c8ee49ccf01a417f86c901560ee42f8857b0bda06dc02786550cae02dc7128e670422004410c82ad1dd2123428b80a50d421c3435e83bb0329399e2f98bd304ce1234366870b0c061b8c7a38c52996b02941e98e6706290bfe36480ab077217c42bd8009039a074c1ea81b7009e2f345f382ff190e01a405b8bd3177319542468f428d9302ac1dc85ed0012074c32b8bb905ca0b6416f8c3d0d9231325dcc0ab077217b400481d30cae308c17082db18363074364c32505510ee600481d307721a7634e82e705d2308a34ecc3505ca32321dcc69d001207340e983d5036e02ac0278657077230d45ec8bfb191a32c472e8069014a1a7c385868b0d922ee462382ad0552084411182af183200b45e9805d047e165c65a4bb997b201a40db804f1cba0294350870d0db61af40538655072e086414b82af1cc2063c0c980030a2e328c233846d1dc2317c5ba43b98d3a00240e983d50caa0ee46178c8717aa2ee462183971cfe3ac62478bf89cff2ee4621821917aa01a40db804f0caa0294350870d0db60a7473ac5ad17f3389464e4bb997aa01a40db80ab009e195432b82ad004608442358c9d091e39fa1dcc69d0012074c5fc8bb91cea0ee475881d30cca0bfa758c491036e013c03480a50d3e1c2c37181d317a619940558657187a313415482af0ba20c42748c51718a539d600481d30cca2f325dcc6590012074c0e68bf907ea12440db806b17722f0c5e68bbf178e08641e98e7497f3124434e865517f20a545e18e911c4a3c1a748c1b70156013c32b82ad1e56008c1088b5100ce39fe5e98e7b8af610fa5fcc009039a074c5fc866517cd2fe6248869d036e013c03480a517721a7c38586950012074c33280690156195c61e82a91e560abc7ac8b689773124434e81b7009e01a405286a10e1a1bcc00481d30caa389403484910caa195c3328c810a2e2e8e2d689c508be0e642ec436f86de18422e6c6550cae17345f347a98b5a271234ec009039a074c1ea80ab0caa195c05b80b901622efc5f38bf517f62f845aa8f2b18be2f7c2e6cbed072e16b428b89c480130f5400481b70156013c5cc8b9f176a01a434e8f350f522e845dc8bbb05ce17345e980b901623cdc5d14bb980122e641ea8bb50cae02ac3d48ba1173e0aa479a869d00d206dc02785f10bda15ec5dc8bd305b20c945d14bd39cfe099a3d4c00907aa2ed479a8b9f0d3a2e6403481b70156013c16f87a91776)))) (q (q (ReplayFast.packedGroup 6 0x87e06182d2813f1954235405f8af62f4a02bc2f705590026055805f017202c40048bc716a2317c70e8f2c8013002405586550cae027c0e781d11dea087c7a7844d00ae321c64e8cb1072e1ea202bc44d043e3bd404f81cf0caa195c22d89c500ae19947a1405788b606dc0048eff1d66087c04f81cd039e1134055805f1e9e0bfc35f87090d6a2eec06d804f0caa195c09a80571351116e04f81cf0156002402f8f4f089a0e5c64680b11dea32042d68b69043e029c32a8a5b092e121463f84451915113605580091e9e3bfc623809f039e3c6461e421f813e0744055805f017202c410f818d039e3d2477a868f013e0744055800900be02e4058821f031a3bfc7a281cf1e920e5c28b85ad00be07440588b71014e195c4d88497090a32542228cae843f087c2f643fd990e2da428b8e668733310c5af851718be30fa10fc60316c6316c62f8e90813f017c05c80b717c2027c74c8be4813f017c05b80b116aa317c5f680091dfe2f7c04f8bfb0b5a195432b8be7043e0e5c1fd89c517d6114424289ba843f017c05b80b116aa317c5f680091dfe2f7c04f8bfb0b5a02e45f080991d662f9c2e6839717ea07545cd80db043e09c45ed421f809e00b410a8e970539027e02f80b701563b1c2f6405f801202ac32a805f1c4a3d3c796405f843e002477f8eb3036e02ac027809f00be07340e781d1089a2fe405286a10e1a1af436d86f31e9e19547128b4d05fe303406d8195072e0e6464085d908bd0bfe5dd8c8d01b60e5c0ca405f813e002477f8eb3036e02ac02786550cae2e1c0eb81d5089a017c4db8e2505fe116c35e870d0d4202942f48f17072e27141fe85db17f5116e0c8819301b60e5c5d442ff815600240eb844d1dfe3acc0db804f08b60bfc05249b780be2e1c0ea81d7013e002477f8eb3036e013c32a8657032e30045bb8e250bd23c5c06d8397138a06542ed86bf17f6396c384819b089e19fc5ba89b71d463d025bbc1971802017c0558009170e075c22681d5013e3bfc75981b7014e013c32a80a50d3e1a84385870d0d161af436d86f316ee389460680db032a0e5c5f38c81190a051c22f800700b530365d48bad07fe117a600c05f015600245c381d7089a075477f845b18012e1e0048eff170e017c055844d030a0b8c10f8e9918752e1e02f8009043e2fe404f8eff1d6606dc02780a5170e3a640e9818500123bfc75981b7009e0294350870d0de6027c32a8c0d1c4a314400980db08be2eb2628cbe500123bfc75981b7009e029435187090d6a3ce2606c0091dfe30ea5c3c6a10e1a1bcc36d86bd1d6606dc32a8b87032606440098b4d072e3234712845f19012e1e0db80a70caa065c5a68b77181a2f9c7128199033632045c38b690b5a010c22e846d0115303632a8657072e27147128b8b8cca3d325bbcbfb191a39841cb82af032a004414b4b4d987a1b0e6218665188d1aa635480a4813f087c0048eff1d6606dc055804f0caa027c0e781d11e9211347a28bf9014a1a8438686db00be38940c684570d1f199464e4457872e08762d6821c85372ed428b8bac831b32c428b8e5a813f00240db80ab0caa39cc0eb81d5053611340c684571c4a3d3c78b83970bd20ff404f45e99776123c5d643fd809e0ff222bceff1e9e116a226c44d05c20b8c7a78c8c889b3bfc61e8f4f08ad063614d8e7303aa002477f8eb3036e02ac0278655014a1a8438686bd0db638947a782ff031a063c00880db053a3ad45dd418d9ce60a6c17f86a30e121ad40eb852b036e06341cb8efd17cd0bfe34f870b0d86075c0048eff187a17a45ef429b9ce6075417f805f0536027e04f8bfa8537002477f845b0146061c0c48197043e3acc0db80a7009e06640cd829b091e3bd45d68b8b16d63b2472f8c0d055e085414b86dd0e121ad479a429b8336028c0c381890cae396c7308b7508aa113415782c713760a6c60c8ea30dba1c2433f445b9dd2123c62342ff9ce6075c0048eff05fe116c22b8f3c88b739cc0eb81d505fe06240cb80091dfe3acc0db80a7009e195405286a10d461c3438486bd0db61bcc35a8c011c4a1a3c5fd8c5117da0ffc2d6845b053611b403982af011e2d52347c1870312065c0ea821f00123bfc75981b70332066c79a8b77169a3b243474c0180123bfc75981b7009e029434f870b0d86087c61e8bdf1742311c72e8ec9180139ce10f80091dfe3acc0db804f0cae3d145fc8e7503b20bfc0c282e3014a1a7c38586c31e6e3d445da8e7317e93d460048eff1e8a39d40ec82ff030a0b8c10f8bf91d6606dc32a85171c4a2fb45d681471d293cde0048eff1d66087c5fc81b7009e3d1473a81d905fe061417180a50d421c3436d8655032e06247ae8189032e002477f8eb3043e2fe40db804f1e8a39d40ec82ff030a0b8c05286a10e1a1b6c32a85171c4a2fb40cc819b17162dac7648f371cbd39d6004821f17f23bfc7a28eb3036e013c32a81d31e920e5c17080a51eb61a8438686bd0db6017c0c78011053a3d6473a8cb097f302ac32a8e1d1e7e3d445fc4f5b832e002477f8f4503a63d2417083971d6606dc0278655014a1a8438686db00be3d6c6588f5d97ea38940cc819b193a2e445b885ad1cbe0abc14d4f5b9e923d6628b86651cb7195472d4f498caa321c712851719013d16774851718853d0e2d68c809e7b30f41718c8c9dfb) (ReplayFast.packedGroup 6 0x4f417f4007969a01a4027805f0d3a0294350870d0de603840c380090caa001c61e8e25089a320405483c91bfa31fc1fd8459170f11b424b4007969a01a4027805f0d3a029435187090d6a001c61a8bf90e69001e5a68069009e017c34e80a50d3e1c2c37180df030e2e1c72e857b000e2b5e32a86570bae174456b89c4800f037c034804f014a1a7c385868b1cb6001c6fe805d1936110c6554b8780be061c6238b8717c93976052869f0e161b8c32b8bd304220ed415582af06192d6e06180888e6b1994617405f969a0384034804f0e6a3d4c052869f0e161a2c5ad8c230432017c6fe8c7f1e26322a5adc069009e0294350870d0db61af406f8187072e06540c98011032e0a5c15782b305622d6c5fec04f014a1a7c38586e300be0ed4787473581c2002439a845718791cd65a680df01c201a402782db014a1a7c38586e31ce63ba460d8e5d00d2013c05286a10e1a1bcc0c385ed0bce02a402f8499002a1cd25a6c1c3037232845a64b5b96b63ab45fe40df81c2037c049851501bf038406f83fd1c39037e62880e1189a070c0c380690012013c32a865714b60294350870d0d7a3a8c22b8c391e52037a751c6551d8532ae65584e706e62eea003c069009e0294350870d0de61af40c38027000e000c014845903223a8c5ba846d032e0abc0484eb1855230f2751c069009e0ed47354e738012115a72ec5f3076a0c5270ecc4d180331843328c5a95af0ebc18a49bb8caa2b6c2eb8ad681c326ec0704be58cca1ea25d1c0a51d2e1a825c5c04f18011ea632a8657188632c471283970f5232725a6c1c3038a321a070c0090cae387407043e380120bbc32b83cb07be0f8c5f240e18caa03845a6818b1c4a3c5a5a6c0e100d2013c5a68c87194206e40c5869d014a1a8c277870917521ad472e4b4d81c2033c0c380690012013c32a8657038a062c34e89b1014a1a8438686f31c4a320405682eb174630f2070c0090caa038429e865503163cfc7588cb081c30ff40c58e7303161a740c386550cae389407085af072e2e2c4e245af8012199462183ff819e3a42070c1c300d2013c05286a10e1a1bcc36d86bd030e2d3472d80cf072e08641ff845903260a5c2368073032e0abc0478b7481bf27140ca85af01c2037c3084e978e1a1bca748c2eb015939d602780a50d3e1c2c345805d000a2f4a739cc2f0cca30d2733c047011539865b4836f1879397606d8f348a2b0bf428a4e1d85de0f3a650c6551bf62f9a64ac6571daa2772647c6551bf62f82646c6551bf62f7c1b78b54990b311c1b78b74843b1b6c10e4c5185f63d3a620c3d31341017e027805e843b0e5c1708069043930062778ba101b6137c09a814b18812fe602784ef173e036c26f8135029630b25f5c13f02792f6e1088bd2970f306c2778580830f0ff40c34b778caa14f25a6c69f0e161a2c6238eff186a002432b8f5705d61a6c156813f003e0dcc09e8bba94b70b6c1728c1c8b030dcc5d0445785ee11321fec655001214f20c5c2f11c39061e32a8e2503160ff46588069001232740c380af016e02e40588bf518b62dc41f18c8706de310c2d6839708ae15f617680ac88af02e462d80b116e20dbc6218099196230bc10c829d0dba1c2436884570afe32ba22bc099009e0fe21b7c2eb1e55061e1fe8c9d030e321c0c583fd0126002432b82ef0afa0f2a0c3c18b07fa32c42478069009e070c17480a50d421c3436d81871dfe115c621418783160ff4658848f00d2070c02782e9014a1a8438686db185e061c62185ad072e086414e418787fa30bc0c58cb1091e01a40e1804f05d2029428c818718b60dbc2fa8cae88a316ac308436f85d2195c73482af055608445e9858106dd061e350870d0cf61a7c385869507fa01a4027865705d63cac15482ad16e20abc108802908b601d42288187002d26ee00482ed136f033c05649b1830a32321fec6551c4a0ff22f4c0af0159116e014807887fb145c22d83fd0a2e062c78d445b8316145c00486571e3617a21fecf0d1901062e32a8e2508b6062c034804f193a0ff416a82f105f60bf417b8c5b185e321c62180b90432070c4d884551e4126c602780a517a61a7c2bd870b1bfa1a2c64a8f13195d0ff622d8c9d031601a400486570bda180c62d844d18860ff416b80b90be215ec0278f4f185e08641fc8bd30da2115438486dd05390ff60e183fc8afb0f7c639451580123a1a22dc45b05fa3d2422d85150a2e071403486551c4a0bdc17d82f105aa013c61f8c53185202e44d885e5194237f4647802f088a0174345870b0d9a0fe42be836e936308642f3857b0a6a2f4a22dc5170012013c32b89b10bda17c42f986030af6113422d8c81187e314c1e580b905ae0f4418a86e70e121b441fc8f4f185126c628b80090bda116c00485ed0c0611340568c53187e0eb432c865b0cae03340618bed07ea2dac167868f8566234222dc6551361113632d865705520ab40568223043d062e0c5845b05fa1134643445b8012195c22683fd879e321a0c5c189031601a4027845b0d1e0b5417882fd05ee0ff461e8bb9189a02c401482b31dbe01d2347c0090caa17b434789b18b9a119a347c45b0a2e002432b85e9879e32022ecc2b11d511136004865b0cae0e5c2268c428b9b124c056445b8012196c32b83971e8a113617b82a9055a088c2f680ad0c06)) (q (ReplayFast.packedGroup 6 0x195c16781b108be0e5c2e986b10a2e2fd43478b708d63195432b899911aa0f4c1598b548ba7195432b8be116c6316c0cd851710dd117e32a8c3916be2f7c621819b07a6145c43e43e3800e195432b8b23164e2c5c701839708bd0dbe0c6817500c9087632d82cf0caa195c5b18b710a2e23545ac8281031b19641f882fe80bf001c30e86570c4a017c05580a7036e06345e68bd116262f0c036805305ca062c7838bd91cb20dbc15482ad091e2f045a882af003600cc1f1821d0166174c5df852b039a3be21f1c46d064a12620c6c6b1031a001c59a828318d5063632b805f0156063415680230c3a062c31186c8831b017c38181d1031a062c1f146b78b5a3c7a1f1c6f30cb2195c0c3839707c616b41da86b713411c0e30e818d0316017c05586230cae076445282ad00461b262c8843e831b062c02f80a70156195c0e681d50a2a3b3c364801b00760ab40c646c9814e1b0e09c8064831b195432b86c3072e06343d4866510de27845fd418d8cae145c0c68bf516e216b40cd88728d6f0a0c1f946b1800e1ac202fc3ff00bd14560038b450cca2cf210ecedf00f1017e02f8b4d0e062f3202fc00700be1adc78386c90d6214541cb86550cae08744e280e10b5a0f2210ec3970de6195c14d84df138630d45cf8c2d0b5a087402880db076a1c3461089a10d660f9c09a814917b9270e1b98283174d229614d87a905fe19941f38c7a8537145c14d8373185d1ac63588b2e8eab0ed443546f3800e2c7c1b98b108d93017c0c38c3c872b0e5428c84508d6f017c17886f304091ac61418c64840b001c58f8b1106e62cba02fc6b703163c1c4e180c7040a1adc0c58f0709de270c063805f0caa1b246408be71e9226c42d680ad1d9e1ac4452819b16d11b262778f071d662b5c3aa86650d911d561cb84ef018e195432b848f0b5a1d544e28517043a02b45fa870d0d42029405986b116e12b5e1cb84ef018e195432b8bfb031a02b476786b110de27860cd8b74840b0814063831d0159275618f80ac938f3c6c64e49c3800e195432b8b2f166a2d141cb85ad138a13bc70142059d9e0812379c0c701591ade0038b23050630ea358c0c71d9e0c5c76b405f80be0b8416f8c2280bf017c61e469d8a2e31ca2d7cc2f0b03145c17f4009852e004410c81951852145c6174007800e3c3432b8009079e001e0038bcd0caa389435886b70d6216bc34e800717b216045e38bd1178601b424786f30e07071c00a84ef17311bce05c8007009e029434f870b0d161b8c4f080b9000e002432b86f3003e038c15582ad16f20abc0548703061a04fc0a683d1041a2efa379c007009e1bcc34d80591782009c0178223004a10045e746f380122faa35bceff0b0107c61e981f081c303845dd46b598a630e42d68c608d6331442d78a5b000e2f445e186b109de2782358c0070012115c5e2821900da2f1c05c801517aa39fc5fe4681818606d21eacf5307aa30e22d7c007179a1954004853d0316001c4ea4581800e3c1a28acc2907fb0dcc5d643e397760f261b98c34830f160460d40e18b5a2e8202fc2e5183500560e58bd4800f002400380af002a017c04980df85fa02b202fc015000e02dc1f14015800e02e405b801501be0024003805f015e15f202fc05f0012061c00380b1002a02bc32a86230c3a03845b489b118be32042d680ad063e2b6c2e88ee681c3017c1488187000e005405b86550cae0e5c4e28e2501c219942d687a91bf62fb2070c6550012001c0578657030e017c1cb80b9015a0c7c2fd89c680bf001c05c8015016e017c06fcc8f1c39017e00380b11cc2001c05880b7191a00542d78c84802b001c05c80af030e002432a86590cae062c00a8c4d072e02b417d8c1d05fe0fc479983890fde04f427380e318ae05445c0400781c2001c0498515000f001c07081870caa196432b805f07923cfc06f83fd072e27142ed8cb11bf60fd45fd845f87a626621fec00707923cfc1fe8c868793314402f80070142028c02780550caa117c5dc8c23190e32846fd84ef09be2ea45d880db1e6a1ac435b870b0e0a1a2c369805907f200bc2bd83c888bf03840c386550cb2117c34086570caa061c02f839701c2002432c8c2f05fe0dcc1f88bb507121fbc09e84e701c6329c0a88b908d03017c1cb8657030e19540038531138519e615988d488bf37ec22ec3f505ff0ed4340405f800e03840c3805f1e7e037c17f848f07fa1b2217fc6550cb226c46588dfb07ea2fec0c9c3d30d01037e7628c6080bf001c070800908ae3ba424683fd1885005622b8c38800f038400380930a2a001e06f80e1030e01a40278655169a001c77f83d5014a1a8438686bd0db61bcc02f82ff032626c47128c810b5a117c22e8013002a11b40c88299032e0abc1598b690186023a0c9c3d5169a01a41cb81950326004406a80db032e0a5c15782b305623bd433c8c0d0cca13bc3d44679972e2dd460c804916b50bfe02f8b4d00d2013c06f80e1000e3bfc1ea80a50d461c2435a8c3d188e061c5c58be480bf3144003cb4d01be061c034804f0caa017c34e80a50d3e1a84351870b0e1a1c2434586e30d7a1bcc368800705fe308c4d88e2519020fe422f857b07f60f266fe8c7e85ff061c34e86550cae0e5c4e28ef505fe19e461a42ff969a01a40c38397032a000c0688009009e0fe402c8ad7027e) (q (ReplayFast.packedGroup 6 0x158c0708193016a099a0c9c21300a62f4c734857b0562064c2f840e1978e196c2f980e10bda0c2c18482f7059a239214dcbc3178e2f5473f8bcd002a001c58980c500a6296c32c83d107e205d41408bc10536099e3c38b5083270bdc5e240a580122f0c0298bd100da017c5e68a5b178e0a5432c865707ea2efc0de83d30176064c7838bd9091e029434f870b0dc639ac7a382af0b922f6c1554193979a2f0c14a826708aa064a133c0bb037a01b413385f301c1099e05d81bd00a632d2070c0530bda179c17b857b1dc1002602f8655001232040708dfb05fe076c6508c870a2e31940038b2f018a1854311865b0cae05d4140821b18fe15dc13382f7055a006c03242679816313432a865b187a0b34158890f0ac6322a10dc0411bf10386004805f19022f9c0708f171362313405d81b918460b6402980690c46187432c865b0c12164464582670afe2d9c28c8bd30b56086c30842ff990e145c133c9b1189a188c30e86590cb618242c88c8b0bea26ea070cc65189a2f9c05d8c2305b2014c0038b2f0cae03841408c0b04260bfc2f98b77015617c42bd82670d9a1c2c3718311055e0ac4758430f85ee17c217fc6551c0903865f381b9000e2cbc0348657190e123406480e105ee0ab4226801b07c60762070c007165e313405d805305b2029435187090da230f407082810771038616c80530be6179c2bd83f8801319540708dfb00110a7632b83970d6d0a5e28c8610801300244e382970012017c14e8c010cca30bc311861d0cb2196c3048591195e17d42bf8eb90766325214ec58119610a5e32c805f07e2038400482970e6a0a5c311861d0cb2196c30485910cca32bc2bf83bb19290a6e15b80b51cd50a5e60083d114b6070c0348007168a32c40ba82811e7e0a5c5ba803b000e0dbc5a24297983202d415b8394840b0ac446a40e180120a6c0708c291e3632740ea83fc81c30a6c055865900be0fd40048657040a075407082a9053a0abc17f851914b6070c034829707a602ec4958455072a16ac1878371173d0e5661a830f80a639aa070c65907ea061c070829d88ba2f72070c3d3125603841e485ad06e6306a102c65900be0fd410285d28537002432a829b1e3614f464e429b80be195414d853d040b196402f83f50012081428a830f053a16ba187cbfb0cca2fd214ec0bd0cb20fd414e81c300d202ec0298a5b091e029434f870b0dc63d1c2f9849c853b32c428b8192840b19641fa81b1040a19641fa858117e9081632a865707a60a742c0820516e10a7632a8cb116ea145c0cd887c853719641fa86550b0214f462d421d80a6099a102c19b10fa21ac1ca8884831b001c32b8b4516462c5c2d683971881061e32b86b51e523c7a004c05f0cb6195c00482f705520ab411182d3030e02fc056800905ee195c15681870036187431281cd03a23be40e686f2830f002432b82f7055a084402f81871852314c5f6805307a602ec70f8456830f196402f83f50cb6002417b865705520ab411182d30422006c1578a5b08ae029c2f885ed0af617cc0c381d5052e063403284df027e0a1c24b816f090a021c1028bdd186630b45be8c2707a606642208878840b070c02982670daa1b3437c870b0d721b8c18783d31d1e2e6a0c6c007163e2c5c33e805307a6387a0c3c0a70cb20fd400d8a5b038601a40ec85d30d86001c59e848d000e2c7c58b867d00a60f4c735400980be06340048c29030e07341fe4187987e08640298c5317da0f4c05d8e1e8013063430e8625001207340e881871df608120c3c05f030e087434a4009831a02ac2f685f30be215ec02f8a5b038601a432c865707ea00240ea82ff05360e5c14b829d17ba3bbc5cf83d31e8e01444d086eb08aa39f214ec397038601a4029821907f21b5436886f90e121a9c36e829d08aa029405d845d86e62e6a14dc1d5030d0a5e7998c1c8013017c0048c2f0a2e11720c6c05f14b6070c034818d185230fc0298219072e0a6c14b8007166a00ec1b7817518d50dbe0628064852f30fc62986550cb6195c1678b6b056602d446a82970db61c3435080a50a6a37ec64e429b987e0e5c62986550cb20fd45f683d30a7a195432b8999193a14bc4cd418d80be195422f8dfb019a1a3c34a821d031a00ec1b7803b019a19546fd8ecb0535063606686551bf6017c52d8007163e08147018219031a058417f8397038601a400386150c46196c09e801f003203440ca86c10e0a1b7c14b82af0562023458d848506fa15c4130421d872e017c52d81c300d2195432d8657059e19e410e82b3016a235439888d90a2e115461780a504323cba33cc0070caa195c701867916151a561cb80cd0caa37ec003865b0cae2c9c62d8517031a05d414082cd180a235415a878716c51a3e06686551bf6296c0e18007164630e460d8c4300a6123428b818d02ea1e1c0038b2302ea03340348b5f016a029434f86a10e161c3434a86bd040e02d4034819703220a040018b5900e9117e02f86550cb2195c1fa845f183630745ee839707a6266428b8ea488bf195429e800887c7059403243998d4a0292004c0530cb2017c1fa8a5b038601a432b83e308be0e641cb85d308ba145c5fa83d30176268422a80a50d421c3435e86db00120ac4609828118e5117632c845c8ba7160462d439980de19641fa8c3917be0e640c9445f8cb6) (ReplayFast.packedGroup 6 0x2f0e32a8662978319bc3314bbf89ea13225ddc06700d62ee611e82bc887718342b444338866007421d4bb58b4217f25d8c0c301192eb6023847f1753100c21a4ba786720d5a5d0c62b0aed2e7e2978542973712ac2694b998956135a5cbc3b3073d2e4612d836a971710ac26b4b818a0219125bec673065e18225bcc25506d92dde27f864496eb14ac333477186720ed41bb47158ee21c54322477d8c5215cc2b8804d080a10d238ac71509e613ec3be8b718952134a5b5c52b0cd52da621585768e2b1c543c84b678b3e190a2dac5cb0b691c5638a877d0e5313dc322471581de01a40338715034e1ca238ac1171bea1c525b1c33706b12d7e2ac802496b301a4036851f8a5e147a290c06900da14825aac673065e0fda1e5c2f507952d460f68546969b048426b46db8ab21b6a5a2c4ab0a512d062588522967b13cc3224b3982460daa59ac11709a52cbe18382ba965703f40d34b278c6a198a591c223054d2c7e036806708e52c6e036806b16252c5e19183f0834b01a403381e903491e6e036806b0b721e6c3d18b138a9a16da588c12309a5148625085209617074456dc0cd01592b5e01780b9088a017201dc03b01152b562e1848a94b702a42f649e182b604f236ec62f044a1b724e3c3d3037a0dc214cc2b1042a0a62163c2c703560822206c08703610f9e2c185890c5d0b1e1f38eaf0356010c16482c711aa18d41f6440b881a102c31749c59cc608724e1c6f108690fb61f68662937712a426849b183a602b24d1c04901c60d8c0ad81268c0b181c3028662934302c401480589257144c0ca48e5878602b246cc1d701bd2356094813101ca0d92468c1d301bd178e16c857f0bea178a452c6af0d3121ce09a8e190d0521be19d839a90d7100421a47a9804610da3c3c2d90afe17d4710821c8ed7043412280248e6b12fc0814731826a3cc40c8470d844a0982385c6370c620e4201fc03f00c91c260e080db02690a6616b8eb705311c1e70c81348e0b070409a470387260f441e24701880210da37fc40108711bee02c86f98d163aac35b46f39d7604d2378c407080a18ba376c68b1d5604d2375c66f1c0d1b7e06684968dbb098436dc55700491b5625086d1882e1302005c06d00151b360298bd28d97014c70f46c9807a0192363c1bb1d111b0e16d8f468d83073c06f46bd8c62385a35dc6571c551ade0dd8f3488b7019c22d46b585be3bb2003c0071c050176027805c80b3013c02c405b809e016a0c7c069031d01e60338078853301ac14c419180d206420cac069032901d60338074826b014409a445980da116203bc06700ed19fe384867e8d631c2437f46af8e121aba353c70b1dc919de38586768d4b1bb438346a38dda1c02350c6ed0df51a7e38286c68cf71c3433d469d8e1a1bc2343c70d0d95005e34380168d071a0c00b467f8cfe005a33dc67b002d19de33b801686e302dc027837085ff06e417f46959e1a3a1a116c63b04591a3e3188e108ca718c43294679819212722b9c6330ae50da631b836886d718dc1b543a78cae0e9a269c63509a5148e32a85228a4b195429245278caa149a2b8c6330ae115e631985788aeb18cc2ba45778c6615da26cc63509b1135631a84d489a318d426844d78c6a135a1b3c63706cd0db631b836c86cb18dc1b2464d8c621932328c6310ca1193e318864e8753195c1d443a58cae0e92294c6550a51061622581848c2b056c77b45d38c72192a113c637044d16be0208e0c8b03001c5a24519800e2cf228ac0071671117e0038b3488bb001c5934455800e2c8a226c007163d0ff60038b1a87f3001c58b43e3800e2c2a1eac00716250f260038b2e8773001c5a0439582a607ca1b8cbf100b1055e0e681571d010bfe03480d50332063a14ec5310ccd0a6e0e6815f02790a562e182cc84cf0b6c05d83d30619081609f8ed28327033424e418d8a7a12c4293418580120bbc32b83c70caa188c30e818d040a0cbc2f68adb0b22064c0c24205831a081414a418d80123a645e5800905de195c1e386230c3a081419785ed0319081600482ef0cae0f3c0eb8e990d39064e2e88ad4831b16440c285cb1375061e38586ba814b019c05a82b7006601d202fc007165500560288053173d00260038009002a2c4c13d8bca802b0024003805f002a002477f865b014a061c0c6827b04ea0b346358f03072e195432b8c4b18e6145c46a82b1181106360c38397014a00540048eff000e06340c982731655064e0038b270caa196c32b8b1b059a08120c6c0071c15061e0048eff000e2c8c13d8c3a814b002413c80a481c3073405640a5800e09dc5954015802a0024003805f965e09ec63240158cb200541fa80091dfe196c32b805f18a62fb461f83d3072e26846288ca30b9618244d1405f8cb200541fa80091dfe196c32b805f014a038413a82cd030e0a745fd8c1905622342070c1c30cb20fd477f83d51d66196c61c8c4717be123c05d83d304ea182462285f50ed60ee2052cc510011017e77f8007164e31440c640158012001c02f8009000e00540c5800904f2001c5a280071dfe2c8c32c827707e60a7202fc279165d005613c8b34801319540528dfb014a00245e8806d00be2f345ea80150cca2f6200acbcd05362f2c5e18bc717aa39fc00a80071626031452d86150c46196c0ba828104362f045eb8573179e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e7e2e585d714e93e762e585d715713e6e012834f1f3312d43174f9781fa03e43db4f9595e214bc56e4f938a5e39ca7c8c1e90a853e3e2508cb4978318c45e04c35894230d27c6c32705a53e2e2e586669f130c8c1694f339e6629e27c3c0fd09853e1630683589f07230407e8ac09f0317443344f7f81fa315a7bec23506b93dee2ce8ae09ef315242db4f7781fa0d727bac1e91ee70ecc1ec4f7184a215e27b7c8950b3e224a7b6c4f509ee29c27b5c4f509ee29ea7b4c41b17f53d9e12882d29ecb07944034f6381fa13227afc5a11c213d762ce86428f6707b43d94f5b85ee18227acc1e914713d5e2618f538c1e0d627a8c2f70bd93d3e27a84f712bd3d360f485468ed7094c3b54ef58832349a60cc05318310e5605b83949c3f0324364407981aa3bd2019c03300f138162e58e04981b071470f4c098b2a3022379c2ef1819036e06d86f28d8702ec3614f49819a1b0277cc0311df13b062c98bcc97cf0bec5f34b7986fa2de222dc0b108b5193e034865500da3b021c6c38d0c9d2eee23384650956100c26b479d803a11923bbc5230c5a0eaa3bac06900d6276a39fc54f0b6d1ce639f8b1f00da01ac39c85b90b7e1d1e3ba85b50eed1ce639c87730b761e7c3ce874580da01ac2da473997761ce42e187448e732c6c39c474596361dd239fcb1f0e7e16fc3a38b1b0e893d1e31c8e029e8b038c00c80211e872dc421c4f41868e0e9a79fc2b104cd3cf60eb853c9e7310745fd4f37883a2f5a79ac5a10b36169457c4f338ba2172c5394f319042166440d4f2f92ae292c07e888e9e5b164c2d0859f14ed30165388c0514d501d60148074807702f401d4917922e10744824f2b8956148a794c62f0de23c862ae80249c6708a47194075816201d402c49e181c6278278fc1d307993c6e110826e832b3cc40ca4f198672184278bc6350c621442789c1bb01762f6a787c485092d3c360dd8f0781a604d2781c1c902693bf618383dc9df709f42b946f981a61be277cc19f016601da77ac031033a040a777c6af0d7d229601880b311493bb631484d69dd73b142884ee98d16016203cc2b700f12fc61f08bf08d5316e46ae43e987d2198a350c6a90d4214e2773c2931bc13b962e88ee1876a19a276fceb309393b5e05c82d91dab1a9c5ed868b00060162767c2190d993b2e11e835c9d8f0b7c77545d98bb211520c2c18508bd3b1625484d69d871be434d4eb98aaa15ca75bc6731c2d3ad60148e649d67181414648a5833e229237dc02b01a61bea5c5c4a917153ac61098e629d5f05cc26785109d5b0ecc3354e9583823a52752c4a109813a8e11e856a914b01dc45281029d3316e42b84e938b82198a747c63b1c053a2607c84c899af1ba41884cc399ae05246614e878282330a68fce87028e053468f4e879a56050c6a44e7f8b76125a73ec66f093939ce1da866a9cd70c041444ba197420d92731c2d90d993986314862d0465397607281ae9cb7084c173821c9cb313440964e2b815217c2710c0d5033a064270fc51703291cc60e080db033205043984e1d83b60f6244ec1e307b121964328e1d0f7a03e444e4e1d81ea03f441548658fba219407b896e9c2f195c33144c58836131430585689c23106c706c54d0ac9382e0e78be09c0b32d430585b0897b182c25e85689c070e2c6424df9836206bc021808c9abb15542b84d278b2e34962a58564975315cc2b8804d175134362e58e829a0f0d2c088836a996b14bc28d4cb18b86021c1674caf876a0f62655c0470121329e31c8c84994709341b649c5938a0172650cdad1a2a0acc6dc4c9d8a9e184264dc341192b0eec6134c8f856e3432646c671191718ec3264c878c721932642c6710c99320620e856498ff10742604c7b8b72198a639cd2b1a4a066c6754c6b81f20d62630c0fd06b1317e19c8c5b81ea0d6262bc33906b1314e07781b2989b15342b34c4b89f22fe2623c4a109f203e42614c458956149a621c38f1c0d31062aa862e987f153c61ec2930b6530be1a08c26873b0d041ce4c2d985a30ba61dc4a10a5e37ba616cc2d1a5a06746834c2f985e357261cc6370cc50e760c4839c986b14bc28e4c338962149a327c63b0a1a19c43274c2f9a4e067c67f4c2d8332066c6764c298bae19a2613c293073508be11782310c5d308e3178231075530765a0846a983701b424686a698330b940e58ecc982704641b64c0d81962f7215fc1d101590a9617582bf04460a92605c5a30c8530262d1859f14e930162cc859d0b2a29ba600c4fb0c892c462548b1097fb141c3224bfb8a9a15a25fcc4a109852fd618383d697e3073c1064bed99e6052c66e44598a2e11625f5c04902592f9e2c6826e97cb02a410640759e4e01d239ac0370e692f8617a80ac8d5b110c25f86ad00b52f7e06980db19bd1ab6356810297bb073c0564bdb80a23a4a379c1c10de61afc0c74bd9842a0ad47924bd780e611da5eac5b3075a0a441d242c9859203040464bd38526172c6db45358a6a176c3334bd1810e06d25e7c1db0a852f362a5856697970e141b34bc78716194a3d3c11506cd1e461268364826304741bf8366825704c400c812a8f0b172c33447158f2201b403487150a3e1e123d2c6290ae11e8e17a83cc8f3712ac26847158caa01b403587a30e2a16d43d247158e2a1e9c318866f0f36198a5e2c409087d) (ReplayFast.packedGroup 6 0x10ac870c40308c943462298cb4a14718cc32b834d0ab218ba84bc4531c091e96851842b0f4a434484b84950c66195c2dc8a651d6e438452f8a1b16a2391441c4b518a062d42870c52f196a114c7398a00a12f434485187a521c2425c56e50e1882614bc87084770a8a01bc0ed81b0a1c310ac84b8a98a1a3428c21587a521a2438432285050a02391440a4bd58a9e175c5ea8668a1c332d42298645102314142808e451021434632290c38a0a1404722881ca14712a426b80ef02422b147be8574a09341041d34fef88a6409a532c5b917811e963d28a6515923fbc52a8fc1212e2b2a7f7d0a31eba2b2a562c6290ab22a262ab8fef09ad2996562842b14ca2a243d290491bd62a3c84bc431085218cc32b84a90a122dc408790870c7600941a6862ea10f155421f504988562a348708af308a6409c7a38aea958b299454487a520862b146f58f5d151d37ae2e58deb20f21e12821c5bf0ae241242bc4ac59eba2bca544c7a51512104c2159087158a114c82185b50c860cdc2d2835708ea0ad4478505ba0b60d5a843ca8d2097114c238504388a616d4574c291074a0eb43c24ac59f8228f2532c7a515de24645628af11eba104c215842908622a2c53284772086288419c8357056e17f4701859b0c722ba2821c6330cae0c1c6f185fb0b36171c57485550c72164413580250b9e0d3c3174f5d89524342562caef14ca169487386409513191484b84f30c5213642ba80ef1ef91e9632b85b917821e945658a551eba412c56247a5a08643a432b85b917821e942298a8f147a3d748258a888f4b195c2dc8bc10f4a2e9c81490868f4b16e43d2841321d63ae411a90c30c8943ae813847115111e962dc87a4a1d3195c2dc8bc115e2191453290e78a0e391441e50438b7210ac82190e68f4b1e9484b50e78b7210ac35d8578a1cb02ac0eb8332a1c718cc2df8e16996b14bc65a860b0b6e19ac83cc29120f143863ca8ac914460ce41da83771dc214d41eb835907b2034c48f85dd1e25437e306835698a70d6c15e806f18a54376286868ea1b703bc0ed81aea1b313cc2a04f1f874e0eac17a8f1ea1af408448c50d58aaa15d2869c3070bf5434628484d0a19f100c23450cda19a167c2d28a6ca19b2bec2d18a78a19710ac8648629212d432621590c78b7e15c2862c4a92105430e1ae84f301de2dc2860c5bd1c2d42fe31e8f28a17b15642b850bb8a12174a85cc23d17f542de11e909ca16b0ed450d50b39f2623aa858d021122942be032828ea15b0eac71483a6a15718d4854c5bb1d6d429e3078cb4a14b0ea414885b6a1471914850c4f31375427e19c909d86b6422c2b4509b81de315a84cc559048e15ca84bcb3d09a13ece2dc8fb2a12b15641248572834703d40d1509389ae104c5fd50918c7a18ba847c04b086d42362798546a117104c07784d6a113142c4235087a04e2bb25b1c0ef16c54216322833909e60d640778b9aa107315c32280ef09e6134a840c4ab20ff013402484d6920f4084483507d87160cbc143507b8a5e19ac83cc3ad075140f6180903ca0ef16ec5e05075883a3a92839c1ff0369290620e841b148110ee21d8356a0e313d420d84c0a0df40ac4b4506d809a10e2835d027130141a62eb8666a0cf105c832c4f51d49418e2508f18a0c312f43084355897e0d545fd505f89ee295282ec3cd0665416e19b83a4a0b313ec5305057847a313282ac6331d6d131627e84c4a0a7112c2394b5f8af215cc2178b5ea0a30cbc1f8504f8a022542826c4f71119412e80e8eb8a09318ac35d5047846a15ca35ec50d0d79411631d864aa08718ac2b85041875a19aa7e4c07d03623f240d9503f847a3dda7dbcfb706b540f60ed83dca07718c475b50398b8e18241808f22a06f165c70849d58662275281ac1e903c61f6a819d021121540c619c8e2ea05f171c770502d8c42380a815c41d162611d415a8f38a05308d475c50138c860d741ac856320253ece7d98464988318f462050278a9e175c2d850258b8e2df2811c07308e537c66f88522a04308f45d34f5b9eb60a9a80fc07308e9407619c900ea03707a46575019864a0b3280bc23506020b3280ac41d2009404e30784c6a0233de42bb500f846a0d5a806c4b90a45402e03782d2a01310742385007883211c2802c0fd1ea73d4c26350038c8a2bf2800c40908c93ffe31683a69ffb09441664ffb8c360eaa7fcc06900ce2caa7fbc6751c2d3fd60f481e310753fce191828705120e240324fc59f8a12727f8c5cf09a2134c2018fef821e00927f6c59f0b4625727f5c1e50a8d3fa6297866a9ecb3d944404fe78a02141440c4fe583d21efa7f1c64515cd3f862cf85a114f53f7e2d0856a969b10b45a64fdd8c6a2f0a7edc9911fb3260c5c0895a9faf2d047124fd581de1b627e9c021003a04b27e8c33906b53f3e25980249f9b14045254fcb864a0b4a7d8c9931f62261a0fbc1f701593f260fe812c9f8f104c2604fc5819a06c27e1c0fd0db13ece2088fb29eb70bac7ad4fc18b4a190a7dfc5990c853ef627b84fb14c93eee27b84fb14cd3ee61d686689f6f183c2614fb589e6130a7d9c4030ae13ec6702897c9f5f07a40d44fad8a96164c2b24fab8942131a7d4c337074d3d9e1918f66957b05dc1034ab7956e2af27d3c1e90a893e966ee82869f4718ec3174ab78ba22ada7d0c3b51275)) (q (ReplayFast.packedGroup 6 0x195c1a3838506ca0d9c205876a91cf24442978e7311cd24464738083153e449c488513581f23d5a54fca9f11ce020c8938979a04225e27efc50922962dc254fc8e71c8e020c1c38f93153e24442e5914711dd2a7e54f8efd03da20d47af8814953f2a7c2e59147148d239e31d915501063f7c470915f11cd3f7e89a808322b214bc7ef91611292311c4055161810645642a685cb20f314bc33690790b65457e2978f8a9fbf3e2c4a48a0b047a3d744f984131fbd456e07c835ca26b391c04191590a5e456c89a880b22bb13e42a051358106456429785cb226a19b28adca0b0b96451c4f45159942e172c8a389eaa2af0a448a250d38a1a18ec8a94ddb9bb616b4869514b8c7618c42548f5d0242452c61151558a1a454e1c78650a08708d48215151882615a261ac5cb22892f960d790ef0156073c1994083810612c461a40838c6218ec5a084b10a76149c2308c2321e2020c82e914f17ca06c2611c657184642b28a7c113010606ca8a6c38b0459452e21290f0a2932d444194bcb868e048c5e551478b4217da8a2c54d0b65450e2298e82a28308f41ab513f81f23b2a891c5971799419620c847117f6112c11e88df188a2382520d123148241944f95123a246279c89ec4f508363a9289dc803226703e462b5123a0ce114c81588dca2070d1c35d9043870a089a7dac0ef1f69379e29e84f09877104c74c495b835e06c4125c043025901c6821895b00e22d04872824b18761e8a125c24b1bce440c31986570c760e34258862f0a4e0d3c899495ba246256a89cc50314a544de27e8954945f03bc517506b87061e9a49ec2550ae901c649e8071224641aa89ac3ad1e81448e2df83472229447e35d8364a0d7092c49e8071068e447a49ed0431279259e1a383aa927b259c891893d12b6259249ec967224624f44ad8962927b259c747912312b63e4c49e49679d1e448c125846d0aa2256e1a3824b223d097e08f825f06d523261c2864c8aa315444aa898312da25dc20b84531d4a41ac2798deb0ba626122a8c46d0aa225e44648941226a19bc3c489668aa311b44ad855112e1256e83390d112b544d64a9894116a21af43ec513388ca0074096911ca2630e2c5aa512386a6448a897d11d225b011c0d9512b948e2d444135129871e1932891d12320861252893c5cb1dc1448e8918de6a24b3ae4026886aa247195c53247a387561e8c1d35121860e17e2889c52b1ce5414e2d58f18a09f0b241fb4e5392e6394c4a850478cbe0fda6f3d04300e22d042958de6a05301bc82985269bcf19ac1d683a7187718b461ad0010a4d258619c854521b60d623c4c3070b9617ea377cfb30a4d1b5629585248cff14ac7c545538a5615022a8d0d112c1108633b86ef084114ce2dc8eb8831f2e9c01a83391e32154c0c744758b7215e214bc3890305063e6f786111bce07142a880d5031d01c6821807104963d3c14b896912be25d436a897c852f01c41258f4f0c8901c6821807081ff16e482340718496444c23a8729052e297c56e87890f16245454284f5082e0ce426084c908ee1504238860b0946129407f8071091a14cc1ab8237056a19fc2d985dd1d990a5e61a829720ce30ec53d4297953232d42978339052e16ac33347978a5e150223ac24b2226065c1c99029151e29a43cc879721f22b2c57891210672105c6f7861108a611d482781c50aa6154401880f3031f063c7538682a053191427d8fbd147a29542298deb0672409c533835714c616e48145113a246444c5238b811545444e8898abf21a22a02891ca7f155a292454e8aa908a61914321844108e1448654790f91596379c578511fa2061aec856801b004610d42ba511d835e06cc05f808ca237172c2fb51198036008c21a511780820a2288ad1030d7615ca889c6450a0228ec52390d1149d444612b8578a20f441c562510f89ee13ec886c4ff102d442e2808aa6a21316fc00e8083085e43b2883c4f909fa29a2821c5bf2086440c2b986bb0c5a1884217842721fd440e315855921593ec67d88a04a1ff18cc32b90f10c5d43e656584a11559413e2638aac9e9f3d3c4af898709ea25d27a7d0f31e9e413a879c95509f625b27d8c50113d12b16420882109ea20ba4c7d0f107491e9611982a30159092e562824b085210c4254863b214643ca125cac5086210a43d2834702460dac12590f28f4b2b143d284ab21ce149a408c5050a021f4a3d2c7a5158a10ac4c78fb11c8a43fc87c88110a02440a87fd10521fd263e3d28ac5086210a421584a91c8a263c88491071022440c28085030fc920464088968a21316e431986571d7218f411290f2a20f441c322899112fa3fbc4c651078c8a25a24c7c987131e44163ed850712a9440e4ad90d112a544062a785c90b652b1656284ab1e56137c26850ff930e43dc3204ac59eba1e942548e4509a2135c279812321fe2b147d890f98c8243e487b91010b4a253c84b8952a20337d43f14ac58b7e2b142b850ff9d322b1625484d702422b124c7c645130d259e4b3897b21a2263a87ec1cf035d43ee2d28958a1f3263c2d2895aa1ef25542d289849f6326444be896908a63ec287ad0f1074d43ce85690f1869a0d3c01250ef835e06cc05f820ca1db11ac24550eb891643a6061849c96c724645fa8a208f4b1e9425585271e56439c26b84d109c2428c5b190aca1cf) (q (ReplayFast.packedGroup 6 0x63c254863501060eac3d18c230522439431e8f2b15b22b74489c5d7228923f629d87a28463113c0c787290461239e59e84d291c7048c26386448a6b08d42549092898f13cc5b8444f82461aec1b54305848a094c012423192ca08c40c786450a0a131c1da8fe9089d08c61d586bb215a38cc1188a7e831f020c038818f15ce2ad457e83050c5a0cdc30d85350f4a2b4c2508cb508a241e23d2cafd0a46149c2958f8b11c62bfa29ac0710106063c5738305068e28b41a2837a860b01c4041818f156a2bf4573830515a612844fd8989196a414c83c4305831e020c0388ae7060a1b54516430595fa2f5457c830506f73e4c569430593f20e9c1d590ad0036008c5a084b10c7a43942938c2317c2119431b8fc8831f020c0c7891d060a40844c3418f860a020c0c7837b0a6a233c496854d0f4a18b430d88e720c62452473c083125a148c293852b1f1624bc471d0a920011e9604186d50a6e245236ac3ab0d7642b47198231875608c401183a7078612c429387a51c6e119229ac37b031e0c1429a861b066e18b48a080831322153436a8f0512f91b5604189910a46149c295844b070e41ba2a8c38916a914d60c78305010614d42a8853715b915462a68551047a0ce4830835a8aa3020c4be85378a5e412229ac3a7075a14d44c8823d13f914d61d58291074e0eb4589844b0daa19aa1c3d0a91f16264a1bdc08306f61544041830511c6020c0c7830506f6153447384a10a5e23f21bdc30514fe0d16316834f0a46149c29d905d0152244c1a1c97920010c161a3896501060e1c578854d123a0d1c0c78a2515062b2c87c8bd50f320ed47398ee10c2214d41eb83d90a6e17741a18345060a398c1bd8bdb028205242614a83868e29fe3d190e516810e1e51e8386948312cc2ad9090947b0d1c4b24551a16624521c3c083031e3d041c38347075a1aec1a3836b01de04542a883d90cd607b44ffc52f107115464078c4b14350e1e1a38f4107561e8c1d6829121ca14942258b130aa1063e041890b031e0e1a4fec33918a619ac148852b0eed27ee29790411e81063e1a3818f12cb1aec711418f81062ab40c7903312e9063e1a38f41075a063a48bc37507ae098c73548ff921a153483147818b3e1e02473d0b112f9238e81089908f1b08d45fd4781989a17e415891448aa328dc1ec81ed20d6213a263d06b1001113e322850520d6209a1c3d02112e90e062e39156831f283c1ec81ed20d620ba0c6cbfb097e0d72041c3870aa201c4041818d12222a920c6c18d070e1544038808315c62b0c250818f12fe0ce464e8f4715c1063e1c08083870e15440388083154a2f2c4bf8339121e0d62041c3870aa201c42278a8715c61e3c3c681970726020c56184a1220625fc19c818f06b1113e1c3855100e2287432b907715ca449c57143878aa2113c48c83872042260a1c3c381089e15441c3883d14421e045458083158e131c7238aa8898f128420e8ea5098e053c6574781889e154432b907715de28841da8b62889f113c471818d0aa201c43c088e7121a23fc2298e8312c6172c337891a91cf3d7420989630cde2fec11e897712ca37ac4c247818c761e0448688ff122e24146f58ea5123613cc32547818f02239c79c9159047a25da473d02112c91e063c4896c889f238c0c68551070e391c1c0844f121a23fc3e7890520ea13f4478444f889e1e048ac8823147a106c27e8ea48f03113c5028a7f08a60ed458983d714920ac4473444f94221e0c3c08a83076a20c454e902b0cd6113c65783d70176077c18186a091c7154432b907713fa238c48889ff13f640844b68f5f12a9131607c84c491c7195c83b855111c627f42a8865720ee29048108984948327f40c685511fbe27ac2a69127140a418c4a149ff923624147af88f093f72614555823d13f527f632b9077031a15441c089fd11c7238c893891a93fb391c1a3865720ee18ec4fe89ff155612841c283671f6a19424ffd043189a16844f68ddb1a1927f632b90771422449c56449fb97f6106c53349f9803e42b24f5d02112ed1e268108904831b195c5a0853b031a020c338878892f311848a790f0922708344ad49118ce24532487c0ef11d123f63358611075a3ea22a8ce8f0aa123a62848b708f13400471b80ad07820ea4748838b07e10e0631d838119091dae1a790ac8aa301c404188e90aa21dac7c9890f159e1e245688a57229214342e98acd076a30a23b5ca2913fa434450945518aa23e4c3b548e788322fea3b5c8e911ce1544297876b21a227cc5208a0b0a823914281880a8ed727fc3378963148227e22a8c76b11ce23a4041863b13d61544489866f11de2d4489487cc8aa3020c3b58979010623a4473876b13d623f4488866f12c61af42a849638c76142471e4551a2563ce411e855091fb23f4810896293d725044fd8a1711c208f44f58f3920c94566229902aa2ab048c1b3514b83da32ba474c08300e2195c83b88e9229628ac7c98ad0a29723a4038808322963e4c8938acea29728a48af8a12a0f314bc3334a9f8a5e4572474c65720ee18ec04188e71222440c54f850d1f26195c83b894b146a23a411e854d20f232d42d6844b1c7a0af45fd865f00de104c2454a9f8106195c83b88e71222440c7c9880d129628d4474823d17f6104c7ae8c4714192446489876b204225ea3b5c63b0c62) (ReplayFast.packedGroup 6 0x6bc0e680ec967b2cf44754b6789722d8e2328526950f0ed45434b5188022b3259ec9a5193628da577c3b3134f0cec61344e18a02269a26dc4db09c20892571c5730c560d92570c5730c56155c2ac836b15a304340124acf91e213dc4764acd86920d2c0124a9d88522a72562c8fb123a13d448540db872e036a558cab1102614145244ab189fe13dc40b4aa180a63b5a54ec12313f92a1e1dd89a49507441c5629139155927f6683836b069200924fdc9e30bae277a4fcc5cf004a043c2694909921228924bbc9c1137a105c4da4115822a0db24b8c97113ee283c27a8a2492e33ec427d84f713d925ae1dd899692cb286c2978a2492c30394073862e83ef07f40fb49099402286c507906713ed241e03d81b092070eec49848ff83ae0f32472c3c111c91f2e3e584fb09fe1f223e5c8ed0a0e1f2a421c63d0b211e9605480a707991e06494823d13191b564a6823d11d514d64fd8992889f0a3401f8286870f165c582435586fa2d521a1c30506c9020e20e8082846324bc11e8992831f0ed45fa408388362912038c343046201c40c7808315ce0d54550837ba18a25fa1aac343046201c40c7808315ce41645524343846201c40c780831fc5063e118808300e2063c57e834309ee14145588e4510850d0e03880830462400c0c7c18f046201c41a18e451fce19140c743458a9e16ca1a1c18f046201c432284f71f99063e03882310106063c1a183550c5a0d1411880710106063c31a87a486ab0d0c118808300e2063c36a834595a614bc8688a9321563e2c57f43438462020c0388a2d06860ed42278fe915a50d0e118808300e228b40c78a8306f508c61aa8231068e0d0c86b898286870d54118862d06860d141c384f309a6134408b84130a6a42e43e7850711e114d61a182310c5a0e1c27984d3022e0d141aa834722090e1e322834581060d541188347130e18b41a1891d066e27e21a1c34506aa0d0c81088ff12090d0e1a29021046218b42938535031e0d541a18ae0868b15341aa8231068e0cdc4b683451e0a25da1a2c35504620d1c0c7853512da13fc3ed854d0c5a0d1429381ff089615442d885cb13090d56118862d01060d541c3878109e6134c08b90c3109e140c53d47818c8a1e041aa8083125a0e1c118862d12f11e061aa8231068e020c320c64513210e1e1aa8231068e063c29a84f7120e25c21aac2310c5a0e1c3c083551c8a191427985010a0a134420990b90f910d563c0835512d60e1c320850509ee40843e5890303fe14bc4844781870e08c41a3878113fa19023c0c96b070e08c41a386410a0a13dc46387d70f0207fc4b246418c8a0e1a1aac38704620d3431685270c820d54090864509e63fc2320cb410a562584118896b070e0d1c320850509ee1f5c0ff85511ca51906118834f068e0e1c5a0852b0c3625ac54381ff035e044c0d8864107123fb48548673209e3ada543cbcf12b525ae1c382310c5a25ac7228a8712f2191428085050f912a1e1a389fd0c8929fe2d1893a93fb3914408496b8462113c1c3896b14fe2a74297864509ee27f253fc96b04620cdc8a0496b8462113c1a3838712d6191427b8f93127d113e1a3844f068924660ff8550870f29fc1c38919031e08c419b862d010627e448a852f150e43444804a87a1563e2c4974a7f84620d1c041838712fa24640c7862d14fe25a42299027131a2a1c26b841308e12a1e1a7834d024210f40124a7fa156457c4c949fb8b42257a1c3c919031e08c41a3834f069a186c19b862d01063cac293852b06aa04841c3844b13f2009423088fb200e24024fcc54d216d0e1e225838712d2401c4af4919831e391411883370c5a020c48c89f9047a23ac3e881ed06b203bc8468b7093f3153484e49198462063c2278e45068e020c4fd897c889f39141a7834d0c5a3cac293853b17ca417409080a9004a0834230808d03610d5626b81b308fe2eea118c355089e08c44fc8a87123127e61aa84a913f2113c1188a7f067223c42d18e0d21160d6253fc355095225e422749f9889e08c4041891d150e0d524f5c63d0c5e1e262ad8f2086ab113c11890d70a6a0d540c7844f04621e240c68ae103fe15445b3891a831b08f40c643558462113c0c78a7f0a6a15344fc89eb094218441aa901293d70d4c4f5890c93f308c43c4844e8a6b19140c7444f8462113c56886350a6a27e432b8acf09e612a45b884d1024242fc566444f889e2b461188ad10a6a43cc5674ae1920a13fc3e74ad1a0d614d41188acf0c86168c8868a48959f191429a4acd9e222602550c4f3162114de21284d68a6b08c404189870462020c0c78af1024614d41b542318a6e08c2484cf8b121127f673988de9213154448449658aa225ca3c0c5cb0f0108c64b289fd0daa2a8472284a904622b34279850509a21f3441a8413217108c611889fd0daa2a8472287d91bea2592550c9fd0daa2594566850509ee209c0ff855116ce2a82566c64512c925ae394896a951719cc82849fd92ca27f447e8a9d1c8a2a2a54ed0210e52240a4fec965046223f4394896b1c8a27f247ec8fd16812a2e5438df50f992a1e2548978950723f479549fd9bea1f624b2c53712c925e611e897893f714bc4a687e503da150c281895e92f30d741ab80ef0c1a454426b4965831e020c11889650daa25f448a8add047a1534254909e92cb)))) (q (q (ReplayFast.packedGroup 6 0x413e24885409d3f16e45be4c858cbe0b325e6c5bd05992af675d8f068bab0e24545429d8baa0a72456c5270806239487a464d870a09541b286210c56193432f8572880f0e0c2034897959a00940848366880f16e412a90991c0215cc1b484070096042401244118c52149c208846490ff0dd41bc81c70269215e32a8bc08def18b431084f08ca7242c48e84f90fa114e629c81911d3e1bda1f9c87f10ae2f3482790511166194c1f988b08ca70e2c19791311516194c14781cf018a2af21f9c8ad0cbe1744829830107e6225c2df88ab0b2617e21f9c46d0cbe22b482983230ba217cc1c585c5190a194c310861f0aea19a41d683bb07e621c42d783a51bba0a2a829c38b07e20eb47c05051a09e22b442b90511f7e22c2828c5b91e2222aa827c85710fe3d1c459904f0b7222ac44690630c85413e827887e9fc73f8c3c2504f91623d1c4598fc111192f3643f823520ba22ac5e6905111592f368278bcd191a22ca827c38b1e2222ca5e6c59517993f8e1d68fe29c470a44437485790fe413c42b905320c222c471188b30c863efc2cf88ad1d7222aa711cf470716321445686210c3e388c2b98863115608f42c98d8ca0c3414c82c88ab065e413c830888d20c7165c2d188ad1e8e22ca830c8570c8622cc1c59043051e3bcc68f5059865e19cc29986090af217c471582fb050e0a241c4804100c9414e11a9053115a3a3c4598f1120b222aa82ec23520b309545d38862a0a73d1c459864320a622c42d2888ca0a7413c339832f0c12171c2f290511156091c1538669075a0ea41dd8870a0a33d1c828504f8646413c455905320a3414445950539e8e0e2c33888ad07e20fdc1d681cf1f0222c430482fd15b5414632185a31119413e1918251059a410c45986430ae61554456859d1119410e7a3838b1f49400e2a690030acd410619490338ce60fd2815c5bd1d6d39f61fd80390d052e760278b9c9c0f39f47035027805603540cc80b703223b6c02d501383923c1a68ec0d5037206421cac53f037e0e52356c02b0d590f961f28662898705340a38d1c81bb037406984c2999f050c0a08ccea00f0d041d78374a007451411a829105993fc62de8673065218227f1c30107e13c360a08f0c9fbf021c56a4fcd8b823dc25b4c5bf16d100ce05a80329f7b170484a4f8d8da61a4402c800504393a560348e94864f0c94126828e86330c9c18c80ac9daf012c71681289c6b094475c4dab809610d21edc30707b5293e7de8a4f0a022aa26b5c07b1f192a2605585ec81b716e406d82550ae618062ab908681b716e430080db010e09447e540db8c023ed42dc909901b610ac54440db8b72036c3548571026f155c21f40db826e180471a8fb50b72426406d85550ada0e446b580a9063e42ba6b5c39104de3b5c198828681b7036c30085b921323ed42138025097211e42934c6f9ce625c206dc5b90ae608d409b80711f9a01c42dc9099055615cc3008fb51c6a04dc21380250a22065c3198fdf096a18f406d80e9072231ba06dc4b51c4a13c46f38f3d014e0744004803f12c232d41c88d6b1b56355406d8dc09fbf1804213843e9f9b3d3c5418fc9924a1382637cc6f0c5d04de2dc8fc90ae2155c3158629213218047da8025020e04da7e4c6011f6a16e484c8427004a041c24281b29f6b16e421791109c6b16e4319867316fa38d43318571090a11e40d88f49001118062dc860104a20c941698d6580f6125a660c557085215c23bec5790ae6155c21a46018b7218043be86a908523ed484c89f90c023f2435446dd829a050466046018b72426431985b90efa18046b286591f6a173c7e685790ae2135c315861f021e1b727e6c77d1f6a10a44fc8fc98efa3ed4267911c9f6b16e44bbc431222118062dc89771d7209fc13e805f04e2155431986630c02210a4bbc977048e095c3be85b91f6a2a262b8862915113ed63be8fb1885210fa4bbc31f06620cbc3be85b90af215cc218855904de25dc76bc39100ca0a2a4bbce450efb01c42dc877d217a444435485790ae2155c76b8f99046a25da7ccc6731ac93b6e74f868c9daf16e43be91110af20cbc2b88557046a01c485e89779f323b5c4bb4ba98b1618ba4e1c17302e20a323bec77d1386095c43549c38c6616e45d485730c4618ac30f89c3008e0104025828f036a0e440fe84969753125c10080c303611df62dc877d00e20cbc76d82350ada3e645d4852712ed3b6e1988edb0b7218cc2b986230c56187c4e1804b036525de32289769f5303241464f99974e3d3a54ec43115390f2e1e581cf03613c8607381b29daf2d9c0124ea9839e06b2743c0a9092d04de09b80ec9cf30b44169831b055939de0e787a29a3f363468a82b51b5932ee68f8ccb1d0e32ea697c45d1a5e0f8a735c42918a712b426b4c4b8c7a3e624bbc90912ee312c62983b31fd136162dc8572991f369c6478d849ca7075c1d345d988ba00242ec83fc9bd70bac1544ddb814e125a6b2c4971abf38ac3044977938225dc75289c89a9701342b84d2f9cf23aa415984549a430d1c1b34ccd8526276a65ec4030049138627089ab09f626fa270c4f709c132d665a8d2f197a051c6904cc586520b4a65accb5198a05346a54cb58282050c66645d99cee1762629c987124a274a04fc09f0011312e4be892513912f9617e85f0979f35941e98d5e9797) (ReplayFast.packedGroup 6 0x15fc67b46d38da638648cdcbdf026946668c28ce2a32f004410e519580d60b84766519382c233aa1ffc2d905be33a41ff8ce6a32305d4675518f99d246361418ceaa3170ac41884ecf80d63b3a8c4c47921c138a62fa857f1c5239d60348cde9c530b6402986cd1cd2084410c82af1c52339a000c57f000239d28c3c57f17c2339c10c8ec70f0e3a84158868b19c6400423c8cef15ae32dc8c2c28119d5271666e800f89de33d2000c001001e27128c1c37319b9443e1398cea9bf316ec6fc4a8395062ac6558910f0a0e14044144c73909e30bc3fd48138b7a0c944094bbd977a31ca4cec3b5077626724cfc3b5133d460627284dd0c5d35e678d828e9a9335e4665814b1a9145fe1dd899aa2fb283c44480fd1299194e3e58652a2f7303c0308b7aa2f3139c0a18ba4825f012c0974e7585ce39d28bbc061161945d6023910ca2e719bc4b1517183da3dca1b4c30506d145be2549090a2db0ebc613516b88a62c4a7b3c5c11ecd45a61499144a2cf0c9430451658cde322a8b1cd73028e354a69ec1431a7945862dc8608a2bb0ac4674515999c6158c67751578c7619425afc5bf16bd453e1268114a20f16f45e04eed88563bb45b44f27896e149a124c55904922da2409c24d0599116e19f80f106b104e6793845a80ef031401f40618272018403b84bf102603e432186310c66211c706884e9027204c88351059a4a2632409c6370aa313ec27f87d28273154431886350272140c2828a52827301dc2a886310c6a04e441745518c6a01dc3188aad1052141c55841398a02204a03bc077027219e203bc55100ee018488291398886325a882c55100ee01843188635192e12fc3218a5298df084c16c821c80ef04e463781930c6a18cc219848501de13cc0bf846d027e13bc24e80af169e016434686910d2e1a7c03b8b53072a2dba879ca4901fa2232637c06118dd399e2428e6698df00ac59f49178c6618c431b898901fa22da2a8c061167d04e6030813883fb22cc07e8aac827318d431881fd09e603bc637855117ee25c448b86130cba198430c80ad229e04e462e860909e20f4c46c8c88922f1974330831f18ba18241e9891698df197433090ef063e31bc304815f05f60bf45db8c3106e63222877d105015931f67838bb698df1974330831f0c120bec17e8c31051a32241b98161176d245e17e8c888d0318dc31886351e9e18cc562823d04072ad47b68ae683fb18c431a81fd040625c214bc4fb21dd080e3d283b5191107f6101855080c729847b68a4a80c30a5c340806100c603342a886310c6a25c431b89171e9d018614b81fd227203bc319861b0cba18d4330849700c21214879843d18de02b418f860905ee0bf41d284e1077631f425f8a4b0b2a2932637c4f3052e18c431a86130c3231ba879c4f30c2618c431a861922b231be09c910509e215442958c6e80c313cc8ab910d080201848799158a2af125c27986130cc21864245915708c2456409c853b09e1456632e8661015a0c7c30485e5087d455e33084970916102433090eca29f04e487991050506060289cc6330c6a13ec2d190ef8a022a92340c1fd0c6a2ac4319863509f644e20fec2970c6218d40fe844708822a0c34090eea257010437f50ef89e603bc309865d0cc218648778061221a453c89584f103022eac13d8283184a18241b988d918f9453e0ba8c66a2570594633510d8c6618d437f50ef8cba19848798b311bfa02b42f2831f0c111a06319863500c62cc4249843283fb03bc31886350c6e294c4af80fd01f2225441090ef03fa1a02877c6310c6a186c32e866122ae0c7c24b860905ee0bf453d83a5196226d464d8ac4852f03bc3188637221a44ac88e84bf229e29f44af80fd112a127427986330c6218d405480a700c607f48778297036a25c403d807d158a10cc1838c4ea2af07dc0d75151877619aa8a7d12b223a18cc31884f515ce18c48a4c5a115e5447631986310c6a4472895c6330c6a452489585a30b4a2aca8a4c63309f613dc530859f14cd4436319910d229213ec8a6c4ff103e167c40c51498c6618d489591398a0e168c415512b8c6618d4888ca4b0b3e2942886c6330c6218d48869111223b2ad456085a114a5444607c9106a21b18cc318884710a2168441051078c6218dc3f284fd12bd4416309861903a2073427851038fca08f442350f9914203e4434491786720ed45d38235122d0a5e0ff8296a1e7184c30c813909e207440bf50ef83ee02b406081b4a1cb179456d50d78bca1822868c3bb0cd12c5e1c58b16a187153478c50038602400a85fc2a107551ea600d87a8a17b08f449250b98b82096c75c50b384a242be2e08572a13f0314103509588561342849c33d06b11ba6374869aa11b027c20180089c6b012c268439b87760d041cd4d5b8b9616ca67ec5c11c692ef65de8d5b19f9422e2df8578a10f039c291507585ee2b6a5dec19f19f9267e1dd899e969f41d45de819f169d41d60ce819916a533f6682819919f9356e0ce8d5a9aab0bf42f64cc39986054c0a38d54a0df007c093506b85f20a22831c961024d0c3615982d706191ba6374830c997301cc3e846dd8032418a261c4c30dba32e2832c06b00d233ea831c021086d1bc6011802106a21bc2830c2d7062941762e08570a0a743bc0e681aea0a3031410645a98afe396c36b86a30b51)) (q (ReplayFast.packedGroup 6 0x33d424881c3196e46741338eb12331070e00781c319ee139c1f3c44719e5070e5ce8cf6801f337c0e2800e81d7001405691a101d633e42f78cdf03720ffc672805319be01a411f8005015a02bc1cc8ea707ce33c40e18ced01a2008437183ce87cf03ac67c848f000a02b405781c319da0ffc672805319be01a4074823f01a2389c1e78cf50726071437a8c0c81d7070c67680eb01d22d245a383e717c9070e0e180eb01d22d245a383e70be2070a2f4c0050bd1070e00285e9038617ae010843e838715ec67c8cdf03860eb41ff8ce501d208fc00f85eb19ce3b3c2f7c0e90922389c67a45eb874e0ab21ffc0eb01d2007c5a48b4704de0b8e2c3858f0c5d0b7e06480ac847f08fc16f8cf905ba46b216fc23f05aa007c00280ad05be0ab467382d719d2163419885ea85bf0b5411f80210032007c5a48b4721e212d413782a58b0a2ea211fcce5045300141ff41d585e202b20b1c0b702a6016a04cc1631cdd001604c8ce9000a463465b4099800a32dc67b81d5047e08a42fa8cf9054a026467282d919d6026467280ab0502338c109821d0af617ba152c13f036e33ac0b286d319b908fe053809919ca0b6467b8005196e02ac10d8065007e456400d801d004e338c1098e7b043a1b3c343823f055e0ac41538ce683ab001465b80e10132339416c8cf7014e17cc8c28ce303aa084c114821b00ca456423a801d10320a943738ee31cf60872152cce10176026467282d9062a078c0d6888e845302646728005196e4614671821306020a1c0708ce101760b6402981b7027e059466e82290dce1b0c67681d719be33d40348ecd0da6123410e8cf10af62f12114cebb0e0907562f98301000a32dc04c828703aa08a42998dfc83ab33dc8ac81d48453086c020817b08023d0a0eac09919ca338c1098301050e001465b80e119c202ec16c8cf7014e33bc01c844119e605ec032801d087e15ec10e86cf0dae3b8c34386a30dce09042d3831506a618fc1e8839080bb386435b400599ee02646728005016e33840e681cf0451001604c8ce505c624ac678806d013233940ea8cf500ba06dc5a48b470d4a33e47058cf31dd23d2c34d805919de338c0138005080237f431e84dd0af6160c31786cd1cc643c416f8ce9054a339a774c09919ca014c0db80a70d16306c16c8ce90c061272705c09919ca075467a84471ec21a2c60b8eab1832466c676470599be2f7c3824b9d85ce0002495c40903aa3072051c22f055901760ea8cf5091a33c402e84451255017604d81d519ea028c345848d19e20174017892b99de11e46ed41d5813233940ea81d70453469466e40a39d42061c75580a301323394114857b1d8e08746738211002224ac66e837319da073c35b8ce0925706dc05581d519be33d42468cf108120ab4371c46b072624aa114ceab013233943718ced045233d40ea91828dc7073c0e98ce119ba2f7c35b4229891a2f146784099836e08a43718ce101c207440e78cb719be33d4676809900d233e4675827704e633dc6748ce301720b6c0168e0b173a1234678858d1789382e2228cef0b1a37f2371d1b30452051c37184e719b908a611491ac84cf02ec05c8ce101c232da114c0ab19d609ec1398cb719c6382c3498689236a33b47748cdd039a338479f826719ce0abc1144ee999d609ec7748cf523223aac5ef8f02a36b4644755919b836e074c8cd8cdca3231a2c70591b29cb70b7472d4e0b99ee46b405580b91ec21a6c2238ce319e63c6c2c68cf909ce382c66e4ee983ae07448c88ce08dc733cc5f68153039a338204cc6e3013233da371c4911d2a33d40ea8bec8133026467282e385c633740a38ce1039e4692171c1cd19c2054c2738cf28133013c02a81b71c1602641718cdd19da073466f8ce100d202dc3538ceb0dc63ba274ac49109be33d2705ce0b039e338474a814723670dbc65b4e0b86de39d465b8ced1c16051c67081d12363199467a4e0b996e33b4174919119c2074466f8cf5092246c40168ce304e2382c05c8ce8a363074467a849105d201440db8e65017246b68ae8ce89d2b0dbc0eb8cf50922337c65b80b701323a528c8d15d015633a48c3ccb719da0f4c16d80b7221e338c37482af0562339c114c229054d457613b8cea9dd309dc67483d31cb717d418a4e0b80d206dc2d4c5a91ea90b8e0e781d319c2337466f80b7028e3a5204cc0a7196e026417182e905ba339c6768ce91c16074c6708cdd17be051c1388ec319c51a9602782e70afe1b3435380051dd1178e0568be105aa0be41778ce719ca33a410c91ad043a02e436b86a50bc616b48c38cf08b5300b48cf40e181c20dbe13d8cea81c333942d480e119ce086467b836f018a464401f806519c6456400e8027087e15ec76386cf0d0e33ac11f828322b916a62d4836fa32201041b745a999ee339467c8cef2362396c6798441230a16a272dccf9236233dc672857f02ee46cc67191591cb61b5c35185a70c7e3baa8d9c17700ed46c667b85f5231d16a667191590b5146be21f840119dd03860628e0b05ee33b40709182a35b15fc06fc0df19f146ae03582191cc546a617682ef234f33948d2c37319d9468e67c80a9092233d426f8cf309be2dc424e85d30bb6293c53d8af109ea2afa792c13f028e04f466e470385ae0ac437487031e4946860668ce0a33f33ac1398ce2a33b) (q (ReplayFast.packedGroup 6 0xfc2133c5930bed0966067849c8453330c6a4419d867608f46668293177206741ad42218952425210ec50b16e107d62e481d58b3617da0e5c5c10aed071e3398c388387104c2258fde832b0b4c209878c82c30964092836a826b170c03840eb8cbe03865ad848a81bf195c59340a18176087204dc3b507761f9a02ec05d1b520ad46c4405d856e0acc6c3402785e2180c19a400f88f61e745d8400d980a30247968a7c800b011c65e4003950634fa000c00119ca45740018ce8800308a4000400380020b5c67382dd19f20b646f28ce480030004066800d01c2003c6788ce101be337465b800519ca000c3458eab1d422f142bd91970d6d003e06f8cdd01c2123c246800e800733840028ce501be33740708cb7028e00040578059026a000c6778dfd0af601747c64005a33e037c66e80e1196e051c04d8ce9000202bc05480050d361a2c3498e710d1202846738f3f004e33b2050c6930d12026c6748001015e379467c8cf70bea396c36183d10141026e0678000801f33e404d8cf4801b003406f8cdd0002038465b800f028e33ac67083e10f49032e1a3836a801f032c0074027842a1c0a007c00f19ca39d400080af01c216a465b400f81be337400080e1196e003c0a391a0801f037c66e80011cea009c00740cb8002037c66e802783764682007c00f19d2037c66e80e1154232da007ce7501be337400080cb19c206ec05780e1196e013c76a400d81be337467681c301be337467681c701c232dc0278001015e0034353868b026a33bc0758027005a338c110800f08020092075c0df19ba33b40e380e1196e013c00080af001a003c00280eb1cc904d60708cb7005e04d2006cced01be33740068ce306e6443c6724135800202bc0708cb7001e001402c80eb819a04d2006c0012342038465b800d01be337400080af028e3b0a06fc001019e139c67980e1196e037c2238cf681bf139c0708cb719d20f1436284ef19ea139c6798ce901c232dc00080af019a33840a981bf0a7e07d41e883d301431e946764001814203ac0ea8ce505b2038465b8267009e00140008cf7015a0bdc673806b01be3b347678c170af62b5c8d740df8002001405682fd19da071c0e589c4800307540758cf901be33b40508ce505b2038465b826706e6337427384ef19e633d40e58cf7088e000206fc0a101c232dc00285e319ed028607581d519ca038465b8267000a02840b0918317da33b45f08ce701be065467c8dfd19de00bc02c868b19ee3a842bf8ec6832b001406f91a30159037e06f8cf503aa3394050918311b233b206fc1d519ca02848c18ced000a124406f4161800a3a5467c84df19ea123467880ad178a179424e40a1801e001409e80a101c232dc0758267027e139c2778cf319ea124467c8cf7088e23441e28ced0d8a33ac0b0819519c1075616f82f319ce0bec67c80eb04ce038465b8cf70bea443c671829903aa16b43738cf1182e462456b8cee85bf001405641d585ae462a075cce901d633da09acf2519c103ae0758135000a15fc0ea8cf8826b04d467c80e1196e00141b78ce51d2202b467382df05de01ac7638ced1dc63a8434583e71ec204fc176918287cf038465b844719e6137c74a8c1919e90dbe002857c826b001409a421d85ba3b32070d18f230a0f9c67c80c9000a02b4671836f19ee17d416a826701c233842bf8213043a1e1c77182b10dce339c36182f519d90f9e0648005015a0c0400782fb05fa33946769185050e0dcc66e816502790f16133800f000a305c7b0813f027a2fb216fccb7016e338416f919305db003c002813c85bf337413391a919d108fe0df8c1a832b14fc1e981f48137001404d813585e226da04dcce1196e33a411f8ce5032a32dc09a809a832b338465b8005026a065211fc135000a0dcc6768195879e0e4c5ef8cdf01423cf428981950d6d04d617d82fd234d0346176826e8137051c8c3400f801e3374028823f0bd6026c0688ce50b1a33e467b8cdf00d2070409a89370d120b7c676915d19d20ed472d42df968e2d242f580d119ca09b42c785870042006400f80051f360f3a09ac5eb01a2339413685e881a3003c66e80d10382337a068c00f19ba0dcc676823f0bd615ec04d83c5000a03444db8ce881a3003c66e8ceb06e633b416f8cb70bd615ec11f80d104ce04d41f08ce1028e1c1c7c641358bd60f9c2c18589047e026c2bd800f19ba0dcc67683c50042006400f800516922d1c09a43e784ce026c0078cdd06e633b467c8e2919ed0f1617782f519d2339c1338ece85bf003c66e83e7000a17ac04d800f19ba038467081bb05be15ec177826d05ea33a46728ce704ce46aa04dc09b196e003c66e83c507cf33b41b9836f86de33921e2c09b196e17ac00280c9015a0bf48d1409b8bd6003c66e80210032007c0028b49168e026c5f681471d2a33ac6708cf917ce16242c18ce506e633b417e83e1026b3e6c1e2409b87fe026c05085eb0af6003c66e823f01a23d8409a8e191f1a33942c68cf919ee3a541f343ff8142003c66e80d10dd9070e1b98ce481d74574672400f847e03440108cdf00d203ac00781c319f20bc417e82f705f633a46768ce719ca099c1cb805309de33d460e8cf1181a123437a41c381d6070c67482ef19da03a471391b08387070c67280eb004209b421f41c384ce003c66f806909de) (ReplayFast.packedGroup 6 0x45368a69110a33f19ac295837506ee19a4131813319af171c66b519d876a0eec4ca519b92b2408447a5199871231ea8cbc3ad0ba9464e8b78644a32324944da518f996e01c28c6d02112bd462e0928111230f12a44f54e21935a223c7108a56a30b173c2695183912a1ee4282888ca2df29c47f38a6081db03b41b78024a2cf02a417d8065051143e64f783af21f1456626984d9095a456259cc3471671458e3788436a2bb167c40f850514cd456678184369cc309ac730514985164524143514f85160a1c0209149818e0192832d06513691a6e34d836aa26f1ca453040c18182023a896c3251e7d443e1a383830f2143e6447889d103140f65d38c57046a03bc79f903d17a128be1268cf1019628bc40c50df810e06ca7b6cf6d0c89437648c8a82a19b13844da4f6d9eda298284ac23d0dc53ff61be8323049a3ff2832c9ad0b3e26ca82cc6371bd140ce2e1808705a1400e80185f8a04f27d42cf89f68d4b16f43524ffd99460a3c0b583f69fdb0e3440c4cab812232ac02184d69fcb3ffc2934fe181820cd2041ca53010629c27edc1e9102d3c862858b9a95ab0c041c483ee881f0a840438f21080a103c56a4f219e4200923bbc7770a460a847504ae3884a1342568c11f15a1096e12d85c115c53f662dd8b269f9f05041bb41c78b76071a7e5c12309ad3d862e08b269eb3247c1bb4b39849a2ce27a1c0f91ea505fe285817e9e7f021c17b4f358246135c31683669e4f16e47004f258b9217da483c201120d3c0e025912c8263142c0984eefa29229a2728c3891ca13ba64b98dd882630474098862d09a537560f18d308b5b37646ea85ad1b69133631a8961099a3382771ce9d05993b6e4f285a113693b668668afd1fc22c1a76ac65d07ed17a6569852f15cd09d60398000812b100421f821b04f2010413a84011d9e163c2c6910d0952142c76a810b0bd202548464ed596e23b3e21c84351d8716fc75c4d0180ce01b46804ebf8b9e135a702c41d08ed2bfe5738aff15fa38145694eb59a221352750c4b9096e009274dcced1db639c269ecd3d19a9384e25c80ec99af384c4214ad78172335c56b4e95814e1272749c4fb09ee23c2748c4b109e139ee17687c101fa1f8a73cc3c71ceb43c43d14e71805602dc0a680589cdf18b425684af060a2ce2732ce6f1cca44dc4b64e6f8fa61f6c27a87d69ccf106c6924e658a0613e44a84e6381de087272dc0331d7e3b62725c1891e1538a6128832508ea389e67382d28beb17d41eb4e21875e0e723aac3bb0ea90b8e121824f004908ae115835105c5068e0c481a29c17382c87c80f701ea25d2705c82f0f8603f43f24da58c56210a35acda50d6a36d229acfed0a6937e62e585b09bcb105c27a84c90a8e067c23b4c6b867631aa6a6cd31199e35326d4caed20d22bc26c4c66b145714ac5a04a21945645c44eb48af8dba135a442c96901ea226241ec885144222bc0f1883c9b0f20fc40681e90f8135e65798f59118135260cc8f729a7f094423a4d2f87663c2268ec6210c36189c31680a280af18ac31086270c5a08bc74e80570b213446085811b00491b0e0dc86c29a1f18d48b7430d88c23c9a05ac0b5061934260e8820c99f316e482c45e38ce6178a67bc38f21b933d60b886c8804f033c0134099839a0262679ce9b1a5d33c61c1914e99df0ca45e64ced83323472662c5bd198902fe0d580be99d7019c8324ce98caa38946aa800899cf030c7334ce58b7a39e22ecc6570bb1314e2008c5299c735e414640799c423bbc03c4ce18092392a66fc1fb07dd33760b78e1e999b04840878788910b33340f281ed110933367f2880a9987047410e4b498b2a29ca320c6411fb5260e284870492930f1c6e147e18b362ec2320c9830c761f844a48b490c8132de2de8b2699032ea403846418ca21f843208948865b0cb410083f68fc33f643f04c7b913e3fc2621c63318f5264611180568fc33a3c4c8464193060ed473986411c921f82320c98307b214fc1c78640983719bc35e4c198b862c9a604cbf9180b03bc0d74b698aaa2da25f6c5a11bc52f7e31c8e3c976317442fb4ba98b86385a5cec6331d252d26279850d0a8e07b43f04b4788262f5a57bc42b0d512a862e083231ff90a663398298938b1e1c6ee83a492e725cc58285d7160d25ce2e585d1160524de8b18cd49257019c02780b11d69227e5458f4916a9099e2e8826690cf1434328478d9ada353c0a38cd08f0f0be413747078a963202382c4a916e21344381c04b0e011bd61dd88da8ddb14fc1ec46e3a1be159a36bc6bd0fd11b4e20d84c88d9f175c1a246cd864240ca362ca4b09fe2062361c14d204d1a9e07a80f910f51a9633791668d47012c7e984388d37006c00f81288d27047c08687888be30dfc1b24459891a11622f7c2932201039e0738fce8bd70e0c08e836989a618b425684af06d10c3e1878be5074908b6337822c8bd308ac01245e38b7a3f7205fc0bf0086022a1c3c637159a027c317400d801a3cd41c385a30b3a2bda1c3cf3515fe158479a83868b53008c155458982e2387a2bec66f18850ffe2de8df8822b0e0c08a43e78b7a093c7e543c58aea18ac1b5436f885a135a17bc5c305a50bce010801d024d0bbe07b80f910c50bb617680f701f2219a176c89f01ea25ca02ec05d1a2234241588d0e85bf197c1f842998652)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19140c6863f10563d3c80e90d51d7216fc2098f5301de44ba415c645031a18fc7a7901d09f613dc86a841321e63d4a3c4c18d0a660954322878909e618fc4b88f4f067227723c4c18d0b7218cc75b818d0a660954322818d0c7e14cc11a8fc91e9d06360c687890c8a18fc4b780630b4a20ac27d87cb156525be31f8a830c7e168c29a87cb8c6e093488783831026015c1b247898f12063431f86450f9625bc29a85a509f62aca4b7c7cb09e646644eb83b522160ed4279896e93af281c27d89ee8f971f2c31f8a2f1e9d1f2e31f85a30a6a46644b8418d831a1e2655886448aa30c14065418d8c7e06342a881170b460a5c32246c59936275a2a8c3830c6e195c1a382271a42091412981090f12039a0c6c18d0c8a154441586c48aa31f2c8108550831b43ec1d6864509e60634888910ba216255a888c4f3075a25be27d896f22170ce48cf418d8c7e168c0c68535022e39463398e5111c943ee87d910b0c8a15443e590210d89442e87d85a30c8a20ae28384fb105543ee31f864521f614d42ea818d12ae27bc517c339076a46820c6c63f1e9e13cc19c89dd145e23740c689f2a1f713cc2d185a509f625bc55983390baa277451750dd8f1216424eec3b5233d26ce4ee859d1365435e49d85a512953c46319856d1e2123e62ce859911f13cc6798881ea123109c863508592c204a282fc045209b01240da4b5f8b7e2d7a4c5c98b0b3243ea4c5c95d0b3a262a1e2c255078915d62ba84d1095a12bc813c257048e0092803ceb92132095c01245758aea18a426843c58aea0f142ab85591029253e462894f17ae217a4c7ccc10c6615c431486230c3e263a0c2c18500113f9e27881d71bcd3efe5318f7b8e5229327b7c4fb22153c46265862e9e17376c1054e99998215c431485591d69398e2bc857308621b6a71ac6731885335e01286db084e3a625afc579084e2d7a59ac50b044129fe2d18f7a94df27541444a679d4214a252ec67305be1822190c6730642435c0564a55808e06d20c2c18519e5291e15082cc947b18a42ad84d3102b049440a48ef91de134c26884251a2123be25685cf1a2210b426c45518aa223ba479ce3509a5204640888f2945f27a42d18a069353086c144498f99c2135a4a9c04d222d23f653f894491e725542d1897e91df25442d1896e902b044401245eb87b2053c1ac459f9c8627ba29ac643102a0ddc2f586250a6a0ce42cf91a714a223bc4498c5b06b2398c40f48ef8b3e469c7f38a508c4b189451e40e781ce4242471c4b313d5234e040843690db0e242884815902a17aa429c8e5131d2056322806322de04c486289568c4b0d1c1be87908bd717ac321800d102a409c3128534902b27bc4ab8625876a0ce48d145eb8bd627bc81386428bd70ddc2f583b50c4a190c7b7859f1c86299a3f4c1e3195d18961da8a6f0c8618945fa88f28c4b00341a386370cae443c12686450196462c8a645eb8bd61894321859f204e0ed43f48fbf14b91fa61da859f1fd2299a312c5eb0c86469c88845eb93de17ac4ab8339076a190c8d1800c8bd7238c1bb834713de0ed452585eb11fa295a2f5ca6f17ea28bc479450587763fa21bbc11714d226d41dd8fe90cd628ac52f4375a0be291a099cb7d0b761b7a08bc5eb0c4a04cc322811706ea0ddc7fe8e4b14aa141440a813112a640841c48c7b11dd0dde1dd8a611fd23ff452b4375935a26ac28287e9026224cc81088d30bc626a48cb8fe8822f17ac08b86250266191444791830262217c1c48c7b2042214a099c645219a018c1a083bb09e62cd41bb83751e2219ac334813304c621b45264b3586820eec27984f706ee0dd4788866b0cd204cc1318a6310db14ac66b4625822e4674803864509e621b41a08b350c4a27ba59acb3516d60f640f48f0b03123cac52a4b35911a0f6429f866a90db26544368e431355205e826888a8c4b190c2ca919f13e1045e40b85eb0ce6421432284f321ba14148b8915d2356045c59a91590c4a3f628d5c3bb0a0a13cc5b881230fa640847f487c90bc620528b8ce450fd143764d58a6106820eec7888b7114c60dd43348ccd04c6171c42150858bd6205c86e8644902f401c842881713da39146fa87fc902f191472284f316e203bc0919171102e3ab429f8f72a2e345c436c8954a2bb391440c5085a00e26ac72290659bea1fa2803d19d20ca421480389710c89401e8038a490cd614ac2978b41148d43e62de9018a00f19ac32284f709e614ac1a0900706ee3c4433482630266335c53150859eda292a832d0cd0c893ff61dd8fbf8cd638862958f2a9a1b0eec71045eb8bd626d453e8a710776388452f8c330896343453d4e219fd229a22f5cffd0bd6388432190651f7e14d47b7859f1c96421452e4e219ffa190c7108fe79c8a43e2710ca611c8a3f9c32245eb9ffa190c2f581311c4243e68ae86449c433ff42f58131232517ae8d58643077646b47fe8e211ede167c813864509e60f640f185eb103d38868d591ad1ffa27bc32284f31c422e6c08e90f8a35b238c7fecffd14fa26d486885cb14f53efe8d58a6f1f7e29ac1dd8341234546ae8328642a3530eec6c44ffd8c8641948888ffd234f167c801cfbb0c893ff61dd8a6f0f0a3b626b5c5cb200533c61be8cf1194609341918ffd023e0a3c32f8d6b00c946962a68a7aa34719148d0c4f3233d) (ReplayFast.packedGroup 6 0xdaa203cddb15b5097e0c681170b3e101a08bc18d04be18fc08b834702c225445ea8a631bea206c7208f7a84bf06342ca84f70b7209545708d850c56097a312c5bd102609341928ddd05a60a2414383831da516562ca818d09ee09542dc8d071cc5167e2dd842b171611d4088898e8b2b05842ca859f031a101e12a8d850c5618fc203459f8b3a168c55788b51522379453f45958b7613dc0c6863f1f6a426466b834b080f101c3c4418d831a16540b090c5131516562cf862502c225642ca8957031a16e484c8cc112aa37d441587d28b3f18940c6863502c218fc2cf872901b6045c4a8902b06721df43764729831a20440c6862502c2254440b888a8b3f1ca44a787290c4a058431f88910b2a464c8cc859e91230ce444886ed18b6466440d495182c22d2453646ed94c627c437686449023420c31480ff81fe2e9a394c72902c22042394c7290b2a18940c68a6d102f0ce43becc9d093e420a394c625031a058453988f511220ce444585b90e5228fc32284f306b203bc07a8b9b1036296474c84530826407a394c1610c4a1ca4445462582c21df42ce86248efb43140c64729a196063227bc161170229fa0c6c1610c7e13dc0c687290a6a262c1d082511efe15d43be83010646205c2cc8a7913ea3e7c770481782c23c8c4f8477d8b821df2394c18d02c218fc40b8729149a165406d8a4a8e5318fc06d81610c7e1ca42ca8f6c8e531ca4531481789ee06340b08817149a1654525894f8b7a38a240bc4f70b7a06340b08fbf0b2a0c9440b91368efb3cfc16980810ef9205e7b882511c4d13de27b8071102d224e53a88f5031e27c2445d19b14d5205e322863f1e9e063432281610c7e2b3c40b8fbf20420ce42cc806318c22944408cba7046a04dc6c24625970226022bac8910b32224a283c9b30b3226ba27bc1610c7e063408b8645159e3d3c8668a83149e141c577897112320e847dd84f70b32298a283c2930c7e3d3c19c88171f7e309c63085990a9e0ebc52885b3043225c21d0ca4d0b32294210cc5c71d3d06360b0859d1ede19120b0c5070742063410c863f2172045c1a381610cae093468387ca8a0f0e8467e850688ab115424b4507831a08641d0863f0a6a045c4458219074218fc29a818d022e3fc485585c70dbe3ee482043a18432063431f86250a6a141c1d0825510210e8610c86250742141c038818d0952391451790830c82231477390d68a0f15d432284f3043218fc3128535031a141c32b85550c7a12a46878e3121460d3c21884290049204654e90d48743063410c863f0c4a14d4476818d0742086431284a91c8a420c3e98df521ed0e860c682190c7e189429a88ed0ae906260c483a08aeb0864312818d0c7e14d432284f30aea0864312818d0c7e14d41bd8413129e43140c646258c4a14cc12a86250432063429982350d5210c42dc8cc10aaa2e9c32088c5193618f425490ff1265189610c863f022e195c0c680710c8a13cc312859f102223f61a38d0f0aba28f22cfc9ef076a167a408c219102223f4376ce73076a1bb247ec8f120422552408c8dd204223f22cfc88f0b3e2982312c645043218fc08b807112a245bc8c186251022408462f87c892a3086431f8117104739442ea45078aaa09541e28431085227f4566881504d608cc6f6884286f71554864421986f633f41bd818d0aaa432410c85a50c8a11042838501104620fa48dc255153a0f1208ac255022923b61e28b791caa10a41a488149047246c5468e4517ae22c210cc82319fa086222ac0c3059d08664118219049a208c10c818d1a0e115432b834702c21f2e31a918688ab208c10c85bd064a204c3e582d31d3a3b4c144421988aa208c10c818d111718f4445824f0486195c19286350c7e10f48788f9b10560e444768ddb0f4523b62498587089d222e19285bd0c7e0b3416982a11116142c41d870491170e44769828e88ab168c4118219064a16f40c6863f08aa08d4322850112fe24944e5483b8a1623ba415cd11043911561668e9d050e0a241c8837582f605bc5b84219904619cc0c686352182208c0c6882b0bc610f4235821906ea191210cc82318f63fc42f28273065219cc0c683d10b7a090c140824f055a0b3c061808b06423f6422a80091e92113422e82190cfa1b2a415ccef198a030c24b90ab010a3a747f9482386f6063432284f310461aa421885b919821554299863d095243fc87383c700121334269482386f61aa4209818d0aaa432431f80db07a220ac32285070a021f3c4118bd707e520ae1bd818d0a6612a428584d30b723304085902686f70dec2d1883b1056191241dccc3031920ae283850110750dee0c685a30c8a14041bd43758a02141c2d18e45107506360c68cfd031a20ac12a863f06ea04543c4ca830c890dd641583750f1206342aa893d04aa3ae42df8a3b0826222c476482b86ea1e244a8901d06ea1e244a88339031a435475c84130b7e20ac51d88ed0c8a2f5c4eb88169057104c4a8882b11d9222e5eb888a905728ec31f864506b22f5c23b8817150603bc03790728f131e241ba85a517022aaa1bac82b031a0954600882b031a435475c85bf223238b431f83750c8a0e0c5414a2fa0ca26aa1bac41306ca0db431680ef009632f429384c91f560dd24eec2551d85275e31f8a4f12e22b3c0388ee7219925be09580009057)) (q (ReplayFast.packedGroup 6 0x9bc1228253147e00842e7825501d6082457583db0a6e32ec04887bd173232f429343db81d609bc12a824504a62bac257863d07b512be137836101d60954122825315d6173c25783db8a1208241ed800d0d8912be31b8a43095d2bae51f80211d2a04f22ccc40109a10f6e04d85750fa21f0c4288841101e07a41ed426f86ca0d24683859906da04940638133069210f41374ae19fb61ff2137c0a904de4522567c50906ed031e12c828e814718dc0998ed3018e02a40514a73a2ca1442536c99f0b2e2672490c0ab014e0cd23e7cef7074d1ef604d83c704120d5461687b70f721f045f687bc81a303448a44787861a00922c3c587155d1b1666c8d7b028e355a257c05f0c5d0df64978b07193627921aac7c50f9e14143e64133807e019401e836c81d70df407540a381460b2a075c4af06aa03ac0b58a7302660db2257c67901d712bc67880ea895f03ac1be84af0d8a19cc1f883f704021b0473f86088d8b03ac038837d095e064c53644e59a7a354a205c40b124112be197825888171b1457d436f9246168449741c79db62762075c37d00be0df46468acf038e03aa1a1cc2915f10c7645b8ad31c962762075c31d159e09641a18bc506fa2b8412a824d048a094c37f80eb095d0d0e1be843d06860db41b3834b06090d0e12c837d0c6e0a3c0248361048a2abc2c3828c863b2b3c254813106fa18dc1a1836f09ca3bac0888aeb063a33841b0840a863b04c41be836506921e1c18e8aee95d710f45754acf959e1252577c36505160d241374aeb9486343c1a583490b312b861be828e959f0cbc339837d0dbe0fda562c1b907a92ae675785110b3a0daa559c4cf1dad2ac66a6814d028e348a557cc4b11c6009254ec021087129ce03b8a7281a303441474a9587ee3d241f84a918c0a0a3a53ccccf198d0b7e32f8e6d05bd1e1e1468ce30f0e29e2546c8bf13c6392c56e4a7f90a216844234a7994d60fba53acf9f1e6528fe5668a3e94e705ac1b6437f809610e2099c37f0ce609fc1fb83f11e9204ca536ca6d07dd0e7645f89e3073a2b72535c0a914d529b674a8e57093929ae055820694bb16fc2138ba092e3242c7088922805300ac0148000895f0a343c383f086df133c2128970868712bc26884d3084a04441b78342949f10ac24a4a478b7e2c9a521c62b0ab6157451fc81506cd249e7688926947b0a4c485420f86ca0d9c024820e947725cc8684a2f882e2f5a4fec41b0acb13043058564919318e4464495b8caa2e72124ceed085616fc73590ed008a3afc1248b5a880712ac4ad84030a4d27d66978d490db10cae195808b19c9275e20989b28bfb17dc2a385410bfa413c16e81bf1d150976776842b0492097475f49b38a1626ea36dc6db20b926be2158b98931f008c19282e30b7a291a4c5c5571bee2d7a4b8c36f06cd256e2558b6292a3104c762493d878e31921cdc291073523f62aa8d0e91f31e5447ac1a50e5923b60f1884891cf22444ad46a79f2e1a9c400432b8b7a02a41958d1d059922f667e82510b823e94166482d95f63b9457a42ed9cf60bb441648b19cde3f2a3d9d0350f65221e11a914e9093221c0f688b08c7f21247fa8f6514390dbe316836e8a6b18fc29a48b98cae463a45ac12321bd015e30d8056915719c458b4893819a3422448c02116cd155e2ab9090911701a46804537895a14da440c6571f3514e60e2853890eb105c23846e981721ba2431c0cd21dd21660368e7c8d5b05443564817902e2b12424c8810f7a07b445547b38f66218a40bcacf1d26140448247cb824a1f2a18bc5c3049a328c3c883491022235404282d3062e0b42408d0331e7e0c5e18b82ac8b3b18b41af859c8f13094c609477d9bd60a1a394c65711f91bb643a88bd1936216234dc24504a60d8c8c246938c6e2d444f5459f8c5a167629b836e8b332054182836c86df0d2440a836f159916562e58fe30bf112be1be862d095e12b41a14575822a190a119c26b054208ca27fc4ff0b9d141e0778b9889ff0a84730414b9aa6052c66a40e78d26039a1f3c08107cd0f1629385250c5a394a1d0cee305110bee010801921e9097e1a78e1284b70cbc147828d1e360bec17c8a5c823f047c129824504b5047e1b2836d023e2b3212dcad1159a0d9a113c0a9014e08041e786cc831b0d1c88f416186921a6a08bc62d0a51045631f8161031a045c006825f022a17047de825b216638041c1862b0aae104c7988b9101de20541d084ff099104560b0811704be063431f800d044e0454798891b16ee0e82113c11704be05842ba83c50b3223e408b825f02c206342ca8a4300e629e431f800d04aa16744fa8ee70a0e089c065838301de3cc40f181a88b3b097c0c681610c7e045c00688ed20060e822cac63f001a095427bc5bf026e15ca1e2c16104be045c2ba863f001a063453988f5078a28fc8118bd70896114c2098a59127a18a429343c584be045c0b0818d0c7e003412a8b5f06963954449425f82c2045c31f800d031a16942ce825f04b60e0c1e2425f82c2045c2d2859d031a18fc006825f022a0f1212fc5a5022e16740b089270c7e00340c688b904be2baa1e2cbfd1091097e2d2859d04be2a546f28bd71572104c1e2425f8b4a167412a908b0856300455c4117831a097c08b85b9213209546c286290aae380427b881511cd13de2ab862b1b56) (q (ReplayFast.packedGroup 6 0x29e465f4125814616942d18a2115c90426075837d031a015c1c2867509520494084835f04de03ac02b8385031a0df40928575150e19d4084835f09520ddc18e8ec506ca3bbc2d08fe915bd0cae2d08d78821303ac1e38057070a15d454383c906ee343c2a4855d0ab620541b58235049a17140848fdd0ace0cac2d086ec824b063402b8383070a0d9c075837d078e19d42ba8a8707922c9c09284831dd50d9e24a80eb06fa015c1c2818d0d360d9a1bec18d06fa2ce4038437d868e195c0c68057070a03ac1c1837d09e6343c2ae855b0aea20540658235073a3b1420982a8873b18fc2a38ae686fb1ca40c64297902a15420c6c057070a03ac33a83830c6e2a0c28884950a2a0da41e383771bd215d40c68a8706fa168414b436d849a1aea1b4c0eb068e3a543d143678b3a0dac092c4a9078e18dc1af8111024a15d454383c913d50d96209857521c2149c18e8e0d15190d5628786ea8407179c2ba83c704050c5e2718f2a826704cc35a40898eaa046404483168657168c76d85a11c962b7a182c9d90526248a14bc5111506375a101ca8706c9022607b809a80af015c1a380890f2201c208fc4b31f45015e044811f060a080c3c8881300ae1892101c0eb01120c1414b80db06ee080c2ba8a87078e0cac209843d031a0d544fd8d2706cd0d566ec859706ce277a14bce4d052e18848aa432b80460aac0758575078e3cd4793829706ee2a1c0c6832b087a27ec1aa841b06ce165c6e842978dd6393414b8a7286cf24a464d8b0286ab2afc2eb8aba8657374c6db841b06cd0c162008203092a02241b4843d01d60f1c2ab8023060a0cac20583551b890cae79a8023060a16a407583c706da29d4195841b1ba236c42cb85a1124e2c021b6c0eb078e37121b4c0891e6a12542ab843d01d646744ce8119133e106c5368d2486cf2afc51e89c086ab172c4168a2886573e7455b4305849a204214bc6210f4d080e07583c701120a5c004832b023e080c182432b8112047c21e8e2b092d0c1621e85e6852f102408f42038b7617fc61c418d93b20d5449141598b2e370a068c4c9097a1302031c063052e080a044c0d10112443c0c640d1811203443c8862110ce0562156c5cb158105660688ca3011209343c883490c4218b43c4832b060a0d9c19288131d3a0ab414280ab02e205646f3436781a21e44313832b01d619d482c4365801a3ba218bc99d02320c5c369432b81120344126879106921e24195849486870da41ea8ab4821326742ba8108864f15d44b98a870cd10c5e54384fb02310aa62b58bfb1db104661da896a81a303448ab80d10a1a0222084c9d915fa0d0419340d181a2094c12a8245046a03ac154808906ee15d4543810902320c16186889682330e7418e8f69155a2a8c28289c0821303ac15480d1046a09541bb8575150e04241298245011210f444b410982120d0c57e410986d2448c5fd8b0281a30c5c1b283490c560cdc044836d0232042407780eb05520f1c1828d8506ee15d454382ab01a20d9c3c3839d064e1b4c40b84f51936274a1b3c43301220f546c78d171b9e0d9c6d843d5882e106c54943698832106c5404367856a205a1aacc9b15f90c9e4ec8c2712450346068890a862f0d94044836d02e21664182c305092a277452e843e860b0224154836d021204641b283490aea03ac543833706ee12543c3837d151a0c742d089711c220342154ccc3011109be5dd85268297052c6e0422d909e1fec4288bd30fa1083e0f281e3144904ce6da8dbd0566346a094c84103d2203a051c0a314fd034655f8c271381031e2ba8a86814716942d188448113022412680c70f22189c31683470c42028c19383170929031e04487910c4e093431683470c42028c1a48ca3024a20541a4843d01a102260c6822d0112031c1b3862101d619442ba8128818f387c0758575018e1bac094ca83078e2a1c6e040c781d60f1c2ba82090c6e083c114809b018e0f24326868f0266094c094855f0c762582099c8d5003a10fa063cc730fa1022611680c706da0d9c0998253159a0d2c12280eb04de1e1c18280891d9202a4154430584120d541828cba86ab0f1c104809b06aa30b43df8c9b0f690c16539813d01562484154c43d19c5031e2c4822d018e094c5ad863701d629cc288864d092a04a401084390c7608241ea90850abe232432f90ed09be421a063ca73018d09be5398494841f03ac1078e8106c22484147422d831a08b41b4826f045a1bac07583c70aea08240888125060a3bcc0448e5f015204f4154822901361f443e187fb1082203c427829303d235ba182c125022209bc11686eb01d6082470f83d5095e091418285cf15c61b141f144af9c3e12ba362cddb027a08a21f1c5750ff60d041f1422d81d609bc10487bd048a094c51f8021045a0d9c29b83370c4239341f18ddb027a04cc65d43e38aea026c3e887fb184e213a116c7bd04a609bc116809109260222116c7bd06c209141298a3f04aa09bc07582090c6e387c1ea860507c62b3c01083c70aea08b447186c5126e1f443fd8847109e212c149891287c7008409e88e30156338a1eac3c707920f541fc83e303361d52362c09b14da1b123dec26f02660d942ccc627095f18dc548426f831a09ba1edc0a9093909be1378133819204ca137c26f048a094c51f83db048a094c2e7859887b7) (ReplayFast.packedGroup 6 0xa29cc0d50a2e14e2313c4c3119d08063668201015918863138621022a29f2313c6210c8629f2310c62121a6207a310c0570c422572312cfb11eb918868998c57121e294230ac38b18f517165e3913102ee096a217c38f085d16b61dd87fa8b4b21240f285a48b53172c6ec45a591da288a2cfd12f09b116760388f1487033ce411a8ff1070233ba2ccc6232165162e2548429086243fa276c3c7001113ae0778eca87431f4414987fa824b2dc40778057130e0e844598f7d02490e8627684a909a2104c1108ae706d2015c4c383a109d63bbc7068af0824b065c2548057130e1344209822115ce04941d0c91d047a2fec5784125895223cc02b84ed16e2049c1b4802509a2104c1108ae70b862bc47068eef024a0c9423e826b074205bc14344ed80ae261c5b8810b021e210462f88b289d70c941718f3e86c313b42758224823f25845f58df706c2047a2c3ce77074d161600c8a9c8acf3c543be455fa2061f4213ac01f00320982129c25315fd023e3e888250256382c04782750f85156e2dc90991f6a155c0124551928a07b43ee45378a5e295a088c1110f95145645f80fd157d13fe55d80fd1175130e48580fd10b512f62e59146838738340e185b08967216c07a87d0895f0bcc29b440b8ac2104c006840a895b048478184d689130da44fc842d0242136223ec98f004910be287868e8817102c6928928824b0494534440b9d4644121f1ca7708322a5a1eac04904c10f266268640873b181c147439ba0ea3fc21c2d05f04c10c761c4831c8707301436c437d8c2a06ba1b7c23d05710db681088dc86d709c4421411f8c62047a119c55d04650d561c7835486d312b457143678caa389479e80088457015c11540ed8a6e03b2178c2f122cd0d9602b870c84670d34119435f8712337a1a4c67311710d0e65e8a668227044c52a432b8952142c75a43278c02361218ec1ff07ed0c162eb8c3e854b0c8c45e40938646024a14bcea1115904e609c89a084bf18f444042559072114c412425395262b4c2298afc849326bc124424d95ce22dc0f48a2c848b033c24b422d94d60fd2107c5a113f9080e2df862b159a10bc2bb41c78602402a041c343010506361828afc82c312a445741258b2e2bb2086c3af0ff5032e2618d291992050c6a34043a1da010c5ad40898ba2448202bc12501d6015c1c280cb0aea2a1c044810d15e2274c617818d123904360928089021a05840c6c813052237820b0c12501d6015c1c280cb0aea2a1c7248057070a0e0c2ba810d109e326c3e8410d824a03ac02b8385019615d45438383021904960758057070a032c2ba8089146e269409288eb0736204a092ca87185e2692091c3b522fd043672487fa81cf083c07381ed1165032e086808901961892086c07101960d1c04480570246043412a85b921320492086c057070a03ac2ba812301960e0c1a38f1f02c208d41b1824504a608b40548497021a1a6c75f853709e6104c14b825f031a0d7c4fb418d8aea0cac101856b0b2e0d22086c209150614440c68cb5021a071a0b0c0570112048c06583470c6e058414486570c0905866ee83aa824b271418e8a6e82470a0409140e7901e083c44440cb868e195c0448637024a058412683e706ca039c065416180e2049604483470cae015c1c18637024a058412683250b7a0b4c0658ed300860a242c582a50b0a13fc8424161868e022409285e50756015c1c1865716460a9c71d8d0f02c10496044805707060d1c32b8637024a093419285bd06ca032c1698ed30086161c144431d81560a9c1d542038aea203c4448a2512ca083c2a14125868e080c1a386370c7a210c3148c22821b0494410408980ae0e1407580890aea04345838a3906d20d9c4f28cfd193624ba086c0eb021a015c1c28327011203ac02b83850aea04345438cfd063a19a42e58bf5125908361489100821b04342ba8057070a08341b3c9731dc10d96150896686bf20843f4889486930d24425420d81120d1c075855519fa080c1068842821b03ac2ba8057070a28dc0868a330a9e172c1a38669075a0e941488d5a821b022412a80cb068e18dc86a804b06be246c086865711c63b3a1afc0eb0aea015c1c2808919fa23ac12a90d513ba15d45008b4711110d263f488ba865718fc6578a2c863b15d459e422d96460eaa106ca890f45080e71983aa838f0344423418d9142283c3f4882e826709ac1444129909e172c4284125908e106c417408980ae0e140758089024a0a040918202824b015c1c2808901d6080c02b83850c6e03ac33a812519021252092c057070a0224075820301d6015c1c1838501120d1c092836d019504961a3800d0f9e15d410485e712e6360466d8d59028e042609487c28113015c1c180eb02120a0413d80891da633741b58da5036a2a24828408981d6015c1c2838302120a0409180891a0e33741b5862d069210f4012804109ad02261048377078e2a0c28880891afa375c31f81250655048e66e80ca8213015c1c280eb0cea0e0c31b818d06fa0f1c1bb8109024622c47378b1120a615d454383c90cc604cc36e85c50366020434941338c6e0e1407586750792198c1c1863d1cde22c4091857b169a2ae42cf905908fa1224794827d04e63c540da8bcb041a296c11681331db2071c1b782931a6e35440a18cd2826716b4099426f9562)))) (q (q (ReplayFast.packedGroup 6 0x22e0ed8d9f0f02016c0458d9909de016c69a8d9d097e076c03c8d9b0016353c0c080d31da6035468541519b3a016c3c48cd1011604bc6cc41458f0e3c3a06ac46f1149022e102821a80f301e43c0808b1ada01e43c381430d661a5c0b884968117022c685847b0dbd022e0a2807900b6022c0bb8193012f3b14539408b828a366403c800b19a202c426f8d9f02863864348815080f301e4685847b0f3a07c46cc805b1a6a358406a80791a16367400587870116065c39a86ab030e05b46b684671122144c0c8809703821ab46a7829b19a105b602d8d351b3a358406a800b0e6a1abc0b641f180f207c468540799c4a016c69a8d9d0f0e125c23c8d99097e102470d8bc500f23a4424e8d9f00b634d46ce8d99097e2dc42e98a830aea294c55684430a7e33440af8d6c80f3144c02d8d35001613bc6a78d61038201e2102c4ef0301050e02d8d350016139c0a141f188fe43820a2c479028907363378c86838b016c69a87871e1a1acc34b8b871df106e67868d4e8357016c7388d3482e3016c69a846d08f63be4685416d80b634d406a81b90d7e06442898e2482bb02ec0f84143a026353a097c4411b41041e6738d0a80b7050c097805b1ada05b43c38a730939016e3c3812f19ea33440838d990f2204bc005815d02e203ac0d5850d00b506ae57087b882e30574097805b02861434095415d83b6016c3c38c21093a0ffc5e041519e96368202dc12f020e36640a1800b0a2238240b8815d1ada33446a780b7005e054402d868b1d561c246b04151825e050c288817119a2041c3d1414f98ae257a097c0ef0286455c6ce805718ae3d3a083c04b0286307c61086ff020e04bc0728dfd0aaa312a097c057025d041e0a1804b0dfe100460f8c21029e041c2b68e1b12c1041e3c381070d920a2a0a7c14300961bfc20086ed0869050e0a181458f0e125a0a1cc21028605144dd8483164d052615b8138828b050c23684bb1842133c0a28fd9032505166cc858919a205146b6414388da050c0a7816d029235b20a7c14313660da40a1810b023602fc33c8dfd1c3617fc86e414388da1e1c60f8c21028635b40a489bb04363b7a0a4c4bb0b12133c6688d99028b1e4405b802f0016016c345868d1d561a7420f801309ce1adc6a741439c3e307c6108eb30325002e00580bf983e308475987870939002e00581491ada04fc3c3821b017e162401f81b3040e082474a907d1dd502fe09f80bf1c3e34d205fc0ef029235b46ce81451a9e383c0d9800b827e002c7698cd08017071423d8d9b090e11b40a48d6d017e35840d58d3501aa065c60f8c21028605446a78d9d0132053c27183e507da367c6cb8d95091a145c16d80b9001507160a486df1ad902fe0a48d6d027e1e1c103820519a2013c6738d99029235b409f8c21036e07440e781cd1ac2367c6cb8d4f00d2050c69a82c7017e3654236847b01720b6c6cd83fb091a2e8c22c414f838a138c6cf4149829e353c0a08d350f1a33443c3814919ea36720a7c7bd1a6a053c3d347bd827e1e3466887870d911e360ed805502a61e343d3c4e71b391e8e6cc8791888a36823c4c4471b411e1e0678fa88f03137c6cf477d972a2e4c33141c38a9a070a24dcf47154d0ebe1d7849a8e533cfc4c88cb08e1b155c376d02716bd16962d28d868dd70ecc3c246bb828604e2205cf8313250fe656283f887c710340c980db061f166488341c783d20f740e38fae80e72bb40398a33061e406c45d430f861e277c1f180731466102c5828929060e1bac57c8057131a1e041b783d705220eb482d43e380ae263435d8a9707c62c0c23b847100de1bb455d81b301de3d4a1f1c6eb07c62be2375c40b061e277c03885c10c6601cc7fb440b8816036c57c440b96061bac54b840b15760c3c4ef80711e721c341488b130896114c6198ad88e1b08d487c440b96061bac54b80db15f21bb45898291061e277c3868ad908163cac1d68b6a8e1b2bb4187907b13bd1bb62258453188a2b62375c30f13be01c435dc6bb00e640f451946c5924a08d41eb886f060217561488bcc89373f5470e8bd0861f1aec0398a33061e0e0e7b981db0705102e0398a33074e18b48898522861f22ec03989f5146501ce187807309362f947f8430f80e6126c7f8805709361754425898d0816277c1878c5f11750c3e187861b0d8917562ea849a89ff0a7c167449b892a01cc24d8057131a22ec582833918c22aec1ac897301de17dc12e800c893713fc039849b0816277c14f83a8893701cc37580a703f2103424d46eb80e61b4e48380ac89ff0eb4375440b8da62c1427f8073129e102a369c5f3147513fe20580db1475102e2058abb09fe2c1435d80732266466442544ff88162be455d8b031ebe29da205ca3b15da01cc1dd85e31fd22b62039caed09fe01cc2058a972156277c2828ffd15b1102e35d86d3117611b40398c5f10960e2424b80c904b501ce36984ff0816015c4c6892911762a5c039847708261c32205c4ff0da622ec3768af900ae2634205870d98be26cc42546ed89fe1b4c45d8057131a317c59a884a89ff1aec36984ff18ad1bae4b986688da724a458180711936277a366cf850b651b1681580708d77015c4c646b588f2125234dc5751c151a4e02b86408d1f25347d388688ca3251c3ef81ed1301193626584388c53006c83740038a22) (ReplayFast.packedGroup 6 0x272c02b893504d20a8c4e885a1042a27340918e6700b509a602b8935139626ac4dc82c113a609a410accf7042909a64e681230b2e1c1c02d421584d20852160c9ab1816272a091c9cd0a12048a0acc9cd13a2166c4d5412382b2015c5e381230b2e26aa091c3c70246266c3f88935067217ac6eb4159871e0e3409183c702b226aa151c29b00ae24d419c82a311ae1a94192872910e2317c63087f106aa016a151c057204224d214dc57513a509a63f885610c7218c425485092042317c46b88711eba134c3828425021e258c24485c3010e0b8c32c822f05a1098609183c70a12375a10accf70fe218e402d84fd04c2174c71e89d10ce208542d083c71bad098602d841b09e633dc3f880571d1224d212ac0571269088e1948454842b19c409142118fa2233c07c890a840b1a9c42e41f192fa317c45441d38ce62c9a0e2c04508d5039602b80bf83e208143ef81d30fc602fc0e289630fba197c32c88fd1982401c07288e8840b074c3f181f1017e15ec0e286250fb9080e2e5864083a7074c05f41f18aea1f920e9c57522e61f920e8c6f1211d0716254850909a21f4c20985a11c1a190201fc21b007e15e20c0c8bf1152114c44c417184aa213a092c05712bd046e6a5857281c3175c320408588ea086c147407f904a32e43e1404582360214337807f0ce601c409285bb0aea03840c083c50916181c2e68ef3008a0a2471982f904da05c41d24181810a038403f81d10236015c038855b1fae19bc339801b215a0cdc295844b0cd60eb41d482910aea07145898180838b28b41268cae8237015c0428125173219cc33780e1023600f4840839107390386092807f00e216ec0e280e0824b074c0428425085a015c8788f2b1ca601fc339807103a20094337865d0caa181c2e68269024a0a241438375135104962ba852b09b604920e9c0850cde01fc33980710cba19548c483c503a6006c30285cd12a609b42ba89c502e318b40b8852b0a45074e042807f03a2156c337867300e210e40118575068614ac21e817083a3007c3b541c5810a19cc7eb853b08c239d20d5c633188106461118f5a824b2dc409280ef18ae1a3a0b8c0731b5241a40b84085810a19542dd8ffb0cc5060645f864118c22afa0b8c8bf157e28dc7b58f90810b01fc2dd80851eb60a8c29d85cc810b19546f8407f835616ec32a80850cc60f140c08191064a186c2dd82cf074a01fc46c8608810b19740d58171010a07020e1c83b095d0706293862d217e3a820d5c1810b7619540e081ab0cc5070630d8e53074e0eac2498be083570c940d584610b760b8c0dcc2d3190a02141508024835706041a78e530756064614f85cc83033f5c80685290c3212dc0b8808508f905c61e285bb0caa181427f85cc82db172c0e14163869637dc101415f8b7241520a8ce0b12dd050e76981b0820f0a7c1e083a8817f399405f87d50fb6050c08387d8817f1f6c3eb8e65017e1f4a0a2c5d3178a1492083c7db0fae12843e98e6520e2041a0a1ca2b0a81041e3ee85410a56041c29787d8820f403438640bf882e1b4443a85411d4a127c225852b0a521f6205bc1ff0819025e011801d04c101e68928d5c80b7016c05b8107012e2a9c05f80790d7a016a04bc10700b618e403c838f2252393404b8aaa80f3226c1e8807900ae25b44148209025603d46ea4097812e241467e8aa500f2197c6b58aa8820f025c482805b020e2aac097d02f0d49041e04b89050be6034c06ac1930819034e2f98494817f016c3378ee5155501e603c8a05076a02fa03cc05b012e241403c849a817f19a402d8097120a171c35285f5155502762cc8e34812f016c554809d1556172c04b8a050cd2126c1d683bb220226fc148902d0749027604b8a05055e0274038805b07163d1c898825b151617140e7909e813b26fc04e8aa8816f3a3c502409d8776015c4d3896c812f016c0c78aab0cde015c4b683b5174e3c8c334823d0602171c8b08aa4811716f442b4079915618541d68f811555016e2ba8aac806f1b8c1e4402b950e35ca005c0bf001635b402d802b02ee16bc04b86788057002c6b6805b183e30840158dfd0082086c200863d02be2dc421a86ff090618042c89099155e1bdc0e890e5032500ae02d8d351b3a366425f87871b42381c22084d9022a294a005c0d50116366401580791b36016c69a800b1a1611bc77c86991d76050a005c0d5013a01e46cd808b1b320fec02d8d35006e00ac24681bf00da002c3c384e70286353c70c805101a60e643418f13016e36546688107063e127206ac08b1b32016c69a8d9d097e1364097802b1b3a14fc524409d813a353c06a8d9505aa062c6d182e91b2e074c4db40d58f0e0b6c16e8d9711a2368a04ec09d05aa01e46cd808b1b320fec02d8d35006e00ac0df806d0016034c786887301aa33440e28d0b020e365416b8d91050e0b0c2ce8ef2820f084413f8d83042a364416082a681ab386434881aa8117022c6a78787038a3c3c685408b81aa022c6688da1088e1e9a045c08b00f2366c015848d00b634d410d81671b3a14fc29c8d6081ab358406a8d9d005601e46cd805b1a6a145c3618ced19a21afc10d8ebb02ce06e206ac14503b6016c015808b0a7e06b4446408b80b634d40cb819f020d00ae0ed805b1a6a367c3c08d9d02a2022c668802b02c61a2c75584ef0371)) (q (ReplayFast.packedGroup 6 0x10040878e47095a18d4012842f19c208bc81981d10486189224fc5af00ca02f40da449b8b6a2142244c8e91ec2036c33a447d860a08246bd846b8aea039a015c3c70055115618282090aea05c40738d7688732b9c56984358a0a2762217c02521e242fa20fc673196d105e63b82810771066e46984d68303066c0c04109924a02fa073c0e70211101605180fe87ff382c1ae42f983f20fd2001c27b000600f613c867307ee03141f882f917b9000e01e827b00ae086c26c8bc707fe000c0a1869a8007136400143ff818a12721f7c2b70ca50fb65c18b850cc50f9625988ce807b15d402b80ef007a025662b8154807b05ac13c827b00ae0fbc1d680ef178e315c335803d0a5614bc4be80950962421c72c43c991ca0e9a17bc925011506261488188808f10cc21c804705ed0f1605f86d901150e760748c4a85c70b8c36e43918b26165c310437580ae0b021a5c6d902450d0e02b8154868323ec2cb8922863b01341b2431b80ae24ea185c657220d0b8e00f88ef0b09058e0df84910141022e0b187f30116015c05f82e30f8a415c3fb42e385de058c3f98057017e0b8c3fc83250d4a171c3fb8ba7228a08d42ea42e3863613cc177850901fe083c3f64163863a022c177855502c61fe47a390b30fce378c3e2416382c61fac171812282c70c742aa82ef063613cc045837b0b7e431c3f68eb9082608d40b187f90cde073414083b9098230e43078357017d058e0b183e30f8a0c2c18e4163863a0bbc1bd87ed063613cc091808b0c621ed40b18ca71e9a1f9a0b1c5bf1d72155486384130aae0a047b183b9017e262c0b18c4a863b0d0c091831d20f21fba18ec3410fd61fd418e87f90b76215c177434386861fd21a0c7f506820d0e2eb87f686832dd407f846d0fea0c743fc83411dea3ecc3f9434186360bbc28487ed024603fc83385250fdd0c763f080fe86370bbc18d87e71c7e18ec177431b9ce6048c295852f16821fba185c08b05de378c7a387e681170bbc04580ff06161fd42cd91730ff10c2e18587f301160dec3f5812306361fe4171c2e30fed0c6e177857b00ae02fc3878f4706350c2e18e830b0ff10c76045917305dd022e072808b0fe60c743fc8ba7046a0c9a18ec2ef0c76380c3fb91270fcd022e177870f01161fe42c987f500ae3d1c05f831b84c21f9a045c7f70fda0bbc337808b0fea165c36b408b80ae02fc177866f0ba613cc36b841b17f63a9411e87ef01161f12185c5a101fd0c1602b839085df15d43fd42e38aea1fec2dc82e310ae1fba171c5750ff619bc2298f8f12c61fb2021c045095e0924215804281ff03fc40e412f87ae249418082351c460b3207fc2ef0ffa0c2c07f812f05de1ff4171866f0b723b842e385d70c12206c13e853281ff04bc02b80bf05de1ff417191270c42393430f80fe825f0b8c0a28305025e19c41c58f470c2a206c31085930b2904be3fe812f0617449c310412f8ffa0c1409782e2860b051402b80bf20421f22177ce8f05c715d441042d78b32291a168c50309fa016a130c3b51e460f641858260838b0714232415d837a0572163c4050c99090e2aa90ae8467090c11942c18aea264a154c561055108ae2c7822a8547428454141c7846a071a14dc0fd1eee3d4c11a841321150516160814514960a8c4f780eb0ce6255c19c835922663cbc40c832f0639051653082c1028a26b4163804505a20a6c4f742c793060b1a168c0eb12ae05144d682c10692223c62f881906aa0b1e2ba8a70853714dc73941458536051416889ee828b0b1c0a2881907760cec7ac8f72828b0b04739852b14c214dc286814485a33a3c163c39306ed0b0616082d1058e388416042d18a6e2982163c2a313de03ac4ab8a4b0a6a29c41c6913310310b0616082a313de03ac4ab888f0a6a29c462f8fec85832984160915113590b0615189ef0a6a29c4338863119021504160898314950b0627c8fec85472984739852b168214da14dc05712ad098619c8ee11ce62e9c7178491037e3ac212ac1fb21c90556130825502a909a61918aa104a2410a0aac943076a05544c287850c8105560aa82618aea261a0aac943025e055212ac38b0aea32344c3415582aa26143208575130e09547a39127128509562ba8987130218ec8698e03128605544c286410b92153c4658c3d024601c43d98efc82ab19040aa898104aa048c2ba898711963d1c1a0916d128509560388155130215d44c386390cde3d1c89489430f6632ba0aac575130e19bc0aa897f12c6190402d903712a9055632088cb02aa0c14091415584aa15d44c3807112aa16e481d894300b619bc82286bd09e602fc09582090f660bbc0aa84c9088a34c212ac57522e6261a10ac31b09fd056651c8af31e9a2302091c15904c2048c60d815900b61fc402b91331269048e4e882690246095446b8cfd042a273212ace8f133609a412a80891399095602b89350246056402d863904a909a60ac805b024626ac2cd89cd0c72015c49a825584aa35742098f5301f233dc3f8425580ae24d40ac805b0cbe0952130c9d309c2191212ad12922661fc210acf25139d05660ac89d3042a19120acc057126a048c0ac842f0a1209a20acd173042a05642848bc704c108562ba89d309e6048c10a825504d31fc44b1865f18be4264660897713f221c210ac57521a6274a091c29b1356) (q (ReplayFast.packedGroup 6 0x157c2b48419104101b60378e0480930d8c31480490256173c4d182f3099e10ac036861d0caa11a47f3800880db0d8c095856d0092049c31a89610ade10ac31a863d060a0fa47cc8a4e80d7187431183b919d204542c889730b01019e03381150c86019a034c12b0c6a418a033c05700ce02d40d3806c80cf01b403c8067034a1cda033c06700d62cbc0348057014a020c60d874881070294034838f00da020c3ca83550afa3934810805b09e6187c7b18c3b0f1d020e0d2806c80d301b403481a50e2501a602b808500d205840aa406980da078c034806701ea0682036c08500ae1c6c041871f00f21c640668ba7060e1cb4036806b046a08f43938d851ef21caa066c08500f2033438c40b5810a020c03480670e3e02d439e4079830201e40c6820700b6069e052806900ce243c0d342078a421e0a0c6c181010a1c920c0c079010a01a403681810a3e1c8a0c0c1a500f2020c034806d0a3e1d9205acb2b0ec501e603c80b5010601a40358181034a063205ac085010601a4035871d172e1c7a03cc085016a081c03c822d0e8a1e4a116cb1f034a1c8203cc207016a02943278079220e1eaa03cc079014a08b432791070c9e01b40358b13173a1e7a116c66f0f2901e6052808500f219bc47a40798962029431d86310c9e01b40358b1b0e7e16dc38a85490c5e0d1c39c8fdd00f21dcc0a288750ef5081e05a8083163e1d8205ac0a50c9e020c036806b20ee02d43b485b50ed902d632780a520ee02d404288f8816b02143a2872b034a1e4a052c0850e5e020c3b781a50f31021604280b5010a029439d808500da01ac3d78b130f420f8c58f8778814b0214034806b014a0abc038408581060212100c0f900b50216042807104020214036806700d6052c1e3820704b61ccc1da8db31a3208b43ac83071b760bac7f0422d80da01ac3378c430ea62c4c3ab420180d20804889822c84b7096c034806b073d096e1da8f3a845b021411682ab00463072116c085001e33aa042c085045a3894445422d810a08b40e8888b00d201ac0338cfb05420a7c12d80570366222c0d8806900d6019c67d829f03ee3f4c232425b836206cc09a846103ee2b440e88b0b036206cc806852317d618b416986f3074d08b60428655220e01a4033806b19f63d441e58d0319fe199412d85cb045a1db212dc7571d5a1da2116c3b30eb1081e034820180d606363a789db00ae1cf20c0c76700d201ac5cb8122810b02143378087163e01b40358746810b18c432780850cc503de07b80be819b019c03582ba81070334041818116b21e2a0c0c05716b219c431887430e721dd470b8750819b020c3cc8783178e1424290805a81073a3c041408580ae1ce2041c0570e9a02143d780830e5e01c408389070e8a1ec48158b410c36394c0564083810602d602b874c810701a403380b50e762cac3bf81a70106141a05acff90efe01b403585e30f6216d43d740a593b61d72042c7750eb9020e209806d00ce01ac5dc87a1203e10ac3bc40778ce60be4100403d878208b2001c13f00062a2c1e183c116aa0334103834902be17345398433178e2a0c6e48575010500ce31a8511150631b2001c32f000604fc064844f007a000e001832f051a09b416f889f16f9000e12d9165027e08bc001807716a9000e09f8ed318f606048b2832f07a202141438003006604541a08c8f031a165c4da829314f500ce09f8db91a2a36b465080b50dca1a5c6c68575124600cc05288cf11f611b40cb80f5083235045598dca845f15d403941819c66159a0b0c1a50e35055e1a581548297195c276411d823a00ac785411d82ae03bc0a583050a1604740b0879b0aea02540c0852f18ae25f20c0ce7318ae25320a5c14b02c31c0c0ab414b82c2052c015846b0a161e6c11784630aea09340c08317913228040f48a8e830310646e38d13030235a2117c57514d222540f489f682c3052c0ab82af092e125406787a5019217cc2de8d7105a635cc66582db00921c046ba8ad71af5055e25481570a4e00ac5b8850b060a08242358d2b029634140ab8d7702c208bc6ba83050412376c10d813d19761152117cd0508de2ef40cdc5751131058623583050412007c00c80210dba28fc6ba846f0aea2214412415780562dc40ab84a9219e135a0abc50b08d60c1410484f3062e2e640b087a9197a01042ba8cbb0a8e21020a9ce7313ed052e0618496805700ac0d9807b010e391425484d7035e100c867814b02a62fc41f58009196e12520a9c02b095206cc043814b1c8a134c25684d7093e017c20f8494829712a401584d70366021c72284d3095a127c0e8830500be1224629819a805710bc11784bb1c8a12a4256836703a212cc1828575078e2a1c66a8dc1005603fc4278851088e446a015c3c7150e370466a814b02a6055c015442f895212ec268810f095a10ba117c4a90976134472284ad06ce08bc08781d1083e0c142ba84af097e10be200842e897f0f1c5438dc119aa111c6e144bb9c8a133c25b822f083e12ec25f8d65036112fe36f84bb881a3f7c4498fd6896f035424a44b3845e107c483849c895f03fc4fb914b14d10d9e0b58065017a06c2117c1d11c8a12a432b822f099e0d9c1828575150e24f21b3c9070caa38947ef8496845f195430e8e2500123bdc1b384f083a3074432c896283a33d7447484a90c76) (ReplayFast.packedGroup 6 0x23c04181bf033e39c434686971df211b403a803106e224ac18183d7010a004a008ce710d1a1a5c0df819f01661a4434f81f31df201d401883710022023c041846d10aa1a2c027848d0a5a21d474d8105014a004e1228d668023019c0df819f016639c4348869f03e61a3434b8ef9072a1a1c42a807500620dc460b80130202041400880d918fe090402a80a907ad01560df804f138e033415c4013837e067c0598e710d221a7c0f98055011e020c34686971df2215434e868b00ea00c41b88c17009e02941eb80850182004c066c5312329004e1b782b9046e004a060c471047e0b946b382771ac5004e060801301e6108a060c0670182040a052c0670166067c01882b7060602941ab823f01e60cf423880c1882a19da047c067037e067c0598e710d221a7c0f9807500620dc404780a9860614c47aa40a58206041406b8356811f00c40cf81bf06e201d41eb83d1055e009c04281bf033e39c4348869f072a1a2c755803106e2076c7868d4509ce2f3a042c067037e067c0598e710d221a7c0f9868b030e00c41b882ff19da0ec42968f548107019c0df819f1ce200c41b88c17009e12440b18085125501560df819f00ea00c41b880550606020c042c2e907ad020e157830301060f5c17282e1001638cc6d3408386060f44157802707ae0b94170800b1c6636ba02ac19f016639c4348869f0d1a1a5c77c846d072a1a2c02781db01de08fc02a90011b99015602a84e702fa03fa03fcc57131101b6021885100fe209442781290bf601b4225847108e616d474185b108260acc423854920ba1f42036c84f0086214403680830cfe2d12041c8410086214403f8825109e425c41c404380fe21044278083108e1534021883902e216dc148851f1fd20eb41cb83a905dd010e041884700da010c4078057017e12ac2f189790fa1020e0368043101e036c04185e31072015c05f884f00fe209442089ff1fde37bc039860f201e14ca041c7c30fa201fc412884f0106153c0398b470d51020e03f884f0b72010c407867300da3f740b882190b6101fe036884f0086203c03f86732156020c4238af700e6153c2eb82d7074216ca041c057017e01b4021880f00fe42ac045833b0b7619cc427854d010637cc85b909d0fa208d41948f3e8107213c02b80bf00da010c407807f2156022c19d87c3033a1f4449285e3065208d441c8189052901fe42881290bee1014428884f00ae02fc03f83e30fa201c4045833b0b5a309a03fc84f00da015c05f824901de03fc1ae81f5046a2da4039406d80da01fc02b80bf0106382c417835d046a157c2df8eb915062fe441c830d087d01b602b80bf0106382c7be807f0b86010c407884f00da211c19182cd052245142e38ff1025101b603f846d00ae020c70587c300da20bc42080bf0e2e15840338f5306ba31841fd80390c1e085c19f8f8709ea1082041c06d089620bc61988390106076c5418c088107015c05f884f010601c404583a11082276c036844b186620e428b8a830a85020e03f840d03b62104541854680ff01b42258c3302e101e62258c3280db01b41488079109e01fc4288083129e0212041c07900fe21440368291105e213c0428043101e19cc420895b07c620e44129067104101fe036829100f2213c5899101014a211a036c043101e01e4417807f046a020c4238323052a0b2c03688248107010c4078aa100f101fe03c807f00862a84407407f8086203c03c88470646213c4178057017e3ce4412835d1962382a03cc84f00ae02fc3e8807901060e8415a807e8107213c02b882f011e020c2af85b70c16153c03990d515063f1a041c057017e020c17b408f80ae02fc11a807f046a0422042cb13108d01e63e8884f00f208d404283a10579021611a808380ae02fc03fc07107fd01e6427807900e20e8424d8057017e213c3e8807107422ee406d884680f31f4402b8e0b0256054403f80790122030400e84651a660ac469d407980ae382c041847f00f2422c2af407f80ae05443e8807f0106120423f82bd109e015c808855e8107015c0958e0b0a222a0c6a1407f80ae04ac705808f012202a400d801d054e119469c407980ae0d7405f404380ae02fc1e8804300fe020c81e80788107015c05f807f010a1f0c06683d1108201e4073808308da0f7416d81a5021a03bc26389ff0a850436086835c834b0f4402b80bf00fe1f0c04180e707ba0b6c03c846d108203344178e0b1eee043672d8fae80ff033442880db008603344a7885080870214021882502e2043403f8472821b01c4042804302e2213c066885100ae02fc04583a1034a249439f8847046a14cc0394043909e1f4402b80bf008601c4045833b021a309a021c057017e033442881a7108e16ec3e1829b105e010c5c580ef0789069e42787d100ae02fc2a6823d034a01c43e1903f06ba15a441780ef12a106963e88057017e068685e808a831b0cdc306818195d2356a084c08b00ae04220b0c0ef21bd02160428851019b449c42740a599fa01ca042c08505de015c1e88045014a033403887c300fe039c0d48e0b09561bba066c0a5016b036c4a740a5810a0bbc0228057017e0f4403c408580ae02fc04289f50f85021602b8383017d020e40780e707b101e6412884700f220bc80a841d0f863d4c0778e0500de06ca03cc847109e20941a9854d023a))))) (q (q (q (ReplayFast.packedGroup 6 0x32cc60a82e70282325c2218ca909be139c0bc8cad176e2fdc24880a8828318cc31a843308f212142e68c9f16e606dc247892a826b02240a08dfd026905063188441088a2c745a1857f0c8a01ca09ac631193230942bf822e812f18cc31b828b012e10fa08cc04b0dfd03fe13c827701122ca463a84451bfa319a06fc3b3025d022606f81351e8e04d406f8cf70112046443c80ff18be0c6a08cc089026a037c31c814f00ae24ec0a0811903e605146ae8eb90aaa08d4492858b132907ce09a80890282046402b893b00560db20a0c08900ae24ec09a80df226633dc07f4089828202240828342828305048a580fe838f071c1ae4141826a33dc06f4135811204d44f88057020a256209ac1f501122934075895901be19c4531814f0c622f0c52c838d188e03fa044c089026a15ec06f8615115629d47dc41358af604d43108a751f020eb48ce814105220d1477289f2828302242bd8a750c42053c1d2862b216605141c88ec1202e17e209ac08901be18c433786a50b8e19a4860919c8113037c044819f0c423b9409a4089828a022409a80d98a963c647708c57076a1dc41ec8f2301b217842ef81410205022609a8057118a07cc3108391011107ce02b83d1029e037c3378fa1207219a209ac13503e507d648880de83e723740f9814500ae408449d41f38636037c0cf86210ba2053c3348ba7233a08d42b9862b17aa27ca0a7c05703ea053c0f9864112b23e8461441f580ae037c10c86210b7a07d403881f30c72053c32f893b10be44a47d0889d01fd086602b814f0c82053c0f98fa10f0907d60a781f30cb6037c0fa91070c42015c49d820da24e19020fac1f3029e015c49d8933118a0ecc02b814f185e19020a7c65f0cb607d40a28b9d03e6053c46e80df14ca18844f98339192a26545d382370476172c33483bf077a16fc4f3875f13da01c414e88790bf62f5c22d902306120fec084414f81be196c0fa814514ca053a0fac20d204207cc0fa88f711ba0ce41da866b2186315c71787711dc204141eb83d91c92124406c8265020508360fa902111e107d60f9865b01be441c31081f500ce27ca0fac1f501be196c883814e83eb037c32d910703e6197c4f681f5072227c431c91291c7a03fc2798feb10f200ac899815c83eb037c32d9107223618820f9c0df0716197c64580de826b3a3c06f412581ea0d7206fc575024a037c09a89f7029f1884033cee500cd04d609a889501d6257c0f98a5301fa03ac0a741f3826a2254075895f18ae03bc07a821d00d904d606f862114d207cc4da8a7b00e207d409a808706463e24658824f081e3e2c295852f0a46297a0fac1f3136a01c453d8a6901be1884522909714be07d45a041f381be1884075895f03e623ec1068a7b042f0cec1ac892501de08d42f780731d7243542df912e841b089447d41f394f60e4c06f862106ee054e67e8aa1041a01ca06fc12502a607cc52f833901be3c145294153843246940a240df82a619cc10b822d0b7a037a116c219028a23ec02b918c8433054c0f98a5f14d214bc10c866682a729a40f98a5f0a5e054a112d0bd0289085e4da81f31a1a297a0f9c125042e07cc038821711f608940a2823d2321089606d81f383e6225210bca7b026e085c4fb821fa2262d0210bc145042e29142f1838114a5085e022813706ed07d629d820703ea2252103c1070da507d6075895f03e7317c62b8f7f00da03bc7908a5283c722fc0eccc5f00d9058e27d816283472b2c0918155034622ca0eac9d9047a24e2023d06d008d069e2f08102833f067c0d381a98aae10fa0cfc19f09be174a0d3c66f0b72125c1228d5e833f16e40cf866f19163bec3118a64833f19bc2dc819f01921af401f419f8c6641142dc866f213218245f38289033e155c21f8555061e357476e8479030a460419b828d071617942738257046a13cc12f85cd078e07640ed835700ae06962a38154833f095c2dc866f0c12125c0cf86a91c55067e284886a830f18ac859413799fa04dc85941059dc239cc24883b506720f5c1ec8ba71c5e02ec0df810482bb061c5068119141217440ea89e88233061c50689e902323f04507411980b604645038a0b030e28342a68f8b0b96457c2d8852b1406112c292411980ae33f446f8a0b023227a4869880100e2057208cc93f0672265c08c8c26830f067c0c38a0920d2282a0cfc05b0a5614bc5a08a02831316f4192821f092d061e02b819f030e06220cfc189034e281c2998235033e01c40d2893e834f067c46f8071127e15d411e8a0f034b19bc31c835d22521a9a0cfc30b031315d45074187927e265c0c388df0d4a04642e38668830f249411a823d0a66281a0aec05b10f60b447f540d7837a0b6c0ae869f01ad05f62b884cd0ae505c65d3897c82c7140402d41518c6a089418e83d509a9053602b901d12e9019e03382608253019c2fe40a180ce0282086c0670d4104260338684820b019c758410380ce3c4a080c06717b5039e033867a81af019c1cc40cd80ce3b3200bc067002d03060338e688167019c18940a980ce1b1a018c03118d9029665d817d00d9023e48383e3082217045508f6704a20a8404082970aed02161c4806c810710d45734075990e197c75c405588363d4a027c04f056a0adc61b404f97fe0acc601403180c22e0a009c65d07ea1c2a008c14d0022) (ReplayFast.packedGroup 6 0x1984044802902f605bc0008b8d0efa11040088b88800300a4013800d00261984005800105a609ec05e816502f6184c30c8061175e30ac1b98c8311b213c2009c2810019000600d800d004e00a40b78001035e3bca000c00d004e00a40b7817b003615d40da802d0002004c0308c0e80270034013802902de006c0da8575002600b43188637047a2d3c434400180162dec5bf82b7000100b6044800d0c6618c431a86371246242c313841b22562e22014c01b0aea009c006800b0c6218d431b82811da6050c705802904f626a4016401b8aea009c006800b0c6218d43308637018a05d4140816b00ca3b4c00d804105a600b41088e39009d00b6330800b05a618cc32e86310efa2dec5bf8b890002158c15b89228053003431a863702de04aa013cc750c6200cc044800d0cba19840088c67088231b42c484df02ee059c06483ed18e22f8c5d284971e1a11b43598e970d2e3be45b2847b18d20fec22c8bc88023003431986352255003600680890096022400684f300222cc407f8b3e80230034319863500c20464586400d801a009c59b400d801a002c31986350022009c62a8c91086645d420084ef08da2db41bf906d175e2e3404b8c0e804f137c00640118112111400684df195100360288089005200340188026801b00b4014807f00a200342f9800b0c6618d42198485080211b41bf906d008e45ec0518b6d171a396c00882d510c62fba016c029011201440058c55088e3172014c6350c66026402186310866100483684850dfe006c00580470c3600b475790ad0556013c02880290a2204fc273806308da01fc05481bf00b204e43458b4b00023aac78340a982722d4a04cc08900a2010c04c8445005a2fdc02186310c6a14440b9808900a20264222865d0cc21df403f81bf0c6218d4288813f0086139c044805101321114738868b1d5631f204cc02d001618c431a8c4f17d202e428884e7027e05cc5d586fb171101fe021805100fe2ecc04c84e7194902660448051088e32b203fccad0016316404486330c6a111c2228ca5192600b48ba840108662fcc5b7906d08da051c03f40438152139c044804300a218cc318863518da110c0198c670232060a021c00d00a202a4021809918da0224025c4470095010e005865d0cc2010c30440a981120144054844518e902a6028800b0c66197431a8661174a31246339175080210cc8368b6506fe11b460383ed012f0adc35d407f82923042028c6130c3201fc278807f16762c3c31886350a222ca409f81c900a2002c592802d02e62c5458680bb1e0e1ae475d86891d0a002c592800d0be619743308609012e15ec2f2858d163a0b646378ec706222c6459082af1645025e006800b0cc219743048b25087e2f140118b3317ce123458e82d9019901fe318863500fe025c2888b36812f002c59286310c6a198431b8061161a038c1258beb16120b4c1f78b1880ff2ca40b4815b22ee2cda009c6330c6218d448b8ab4801b01fc009800d0016022414480a901fe030c242809681ff11042228b3681872cc42238c908153004c006800b0512022424c80c3012f1984005809680ff004c006800b0c6218d4147851102e60e240c990e909e606d42ba80890c6618c431b8159223a168448b807e812f0b4c08a8e33026a013e005804f16c22d5c1588b5c8027025c07f8013167e064c006800b18ba30545fb8cb309ce0b7424880a9176d03fe00680fe826b18cc3188635125a24bc4858f5f124503fe0058c510511004e00980ff00260034005906a81ff064c07f8cad0c6218d40eb886d079903fe0058ed511fe31c2009c013167d00b631886351c29004e07f8097001a002c3188635051e38540058c5d191200b4279865d0c6218d4330863707ea2fdc00981bd07a604fc0b983710efa065c323917c81ff003460a40b1855a2afa051c0890c6a058c3404097967e32a4025c65d0cc20224018910d009601843be4063801602e40588b60801b025c006402f8db22762006c0630112028c0068b3f0062009c139802f0c6218d42738bb70a22002c62e80b90cba198409f89c302f201643be86f917ed0036051806301121114220800d04e62cdc58e84e7161e3c5c1c48373165a0bf474a83cc8147018c0518b30801b18cc30b86130c6200341398590814702243198631192e00c40068c9104e615ec2738bab01fe028c0c9814717d103fe0058c4f184a0b640448031192202e409f89c302f23e345c48be91c323c32031c06318ce025e026910c80c72ca463a84450111010e005865d152900c62239138804f32442228ca880170964197800b0c2e096401382770061009e2ba800b04b20c94198831f0086301c63a85f30af60c0431986310c6e018c4c485a7004e1bf46318eab13621bcc5d28be31e1a315a031c6310c6e3c8c36a40438016096430b82710063180c42140278c6618c41da8a2c801700c400580270c62179c4b98cb28063190c013c00b0c6618c4006400b80620a0c0058c75004e18d4319863100c61912013c5a30111002e07f803105060cbc3188073064a002c63a857f004e31e2018c0ff0c62025c197813500860c9438586330cba18d4330863705162ca413a8beb006245e41f64135826a045460a827d18e904d6197809701fe08d4385828a812f180c07f8325063e025c13e8097011204fc09a8c31167e)) (q (ReplayFast.packedGroup 6 0xf84712800880370c8c00d865907ea1a5470f90fc8037005432d8323059a3bfc79f865907a2117402f83fd089a084c00d83f50cfa3bc43658456803719541f084670011005632c801504fe0a041fb83f1065a1b04049401580be195400a80091d1a196419182f907ea002432a865b059e119c1cd801a802b195415783d107c206c41ef827306fa0fe403d80870586117400a8f011de219f446c85191aaa17cc23380b3091a117a017c097021a28b401780dd010604640364083812e038c041800b116e276406e80d91faa3c82071c097021a28b4017c02f0871025e04b805701fd025e04b806d00ae2624071811998be22da071c07115ce015c4c4809700da0464005409780162b9c04b85e901c62ad208dc51b08a2199a08ccc470235036602b80d9131103fe07f88b71312076407f88b71312036409f90891312426c5cd40ff805e0434516402f805e046403889d8805f03fc02b802e81ff03ac072811f03fe2f4407780fe823f27644c4811f0db100be549802f096207fc81481b0805f12c4036898900562ad407c802f0a46041c48382bf11cd04d67ea81b4823f211c07c811b80562ad208cc3bb0726362421c4115a0ce0222086c3b515ce3fa4081c21f001503fe017898881cb021c0168206812f142c32b84a90bd203944d9883b11e60b8c1a6809700e641a457e40e595ce39142f48545049a208c12940e389422bf428d8fe90cce0eb42d58f411e32262206ec057131103667bf8ab4819b0eec4f140a992a60a2416380a8818b058436c40018002458a061c001073902f600083608173000452040a980020d92051c001045502660008c80812f00044f5408b800242a203fc00107d1013e0008e168097000430240338002198a010cf1d0562377a008c00120fe0d92005c04b00420044027819f1432002c50a80890b363c9450b400b8022013c005803317be197c32c8eb91aba10040008555023642648138aaf1cba0e746fd86f680670044027800b009600840198803033e01fc2aa8639092a16fc871855702363ae44cc823509ba0f1c4928387128101fe00085090aaa18e40cf865f0cb2192408d8eb91aba047c24f9053032632ea027c04b0042284c0278a190022306c010804b1006015c02580211282004433780890016258c0ae84c5227e08d4470912d0311013e02580211426013c010804b142602242d0815d0836383450b404f80960084008800b1c8e0744474894109d62382025c0110c76380c008402180ae012c010820d12f50086025804f01ca01fc02583b500ae1d041ec866b1e4619a40f581df05ba008203fc04f076a012c72480e4809f306c008404b8066013c8a5804a80b3166c044404b80960044561819f1592449c563404ba042002c025805880c7140c0444059921a452c027c04f0f9a002c02c823d124a0186038808a80b320d40088833033e449c41b405187661b12027c00b009700ac19c83b50096452c41387711c5e0f5c1ec8e7305b214c429f80dd0205012e02d9133106100ce869801080431244086401b9c6e1272008c57500660224008801b15a6008456f401180222a1400d8ad3083208d402585bd064a0b4c03784768097015c4be8011150a006c5698915008f08f41ab860d006215a2021c23d087500c620c8088803704dc005805712fa245401889c900362b7c10b8adc806301c4005401b81b6002a008c00b00362b7c00880db15a5004602189c90016011c50d8011122a0ebc01840478086272400d8adf00162b740238c9b1229011e19487291fe1004602180111391010e005801b15be01c402b83251e7e08d40b8401b8016006c56983e30b7e44240218427008e43c488a404795ba24544e4805712fa0cec64a404395ba172c005801b15a60f8c48a80430a9218ac2ac90ad187a2722021c01b218e2b4a019cba70061006e00d80278b42022200dc00b004e006a018c05712f900b60fc81b0804f05b456e400d88360222005c05700160034430901b02a900360058027001a067c01688a320362b0a016c00b00530364082400b801a002c0138029005a0d54401402d801621f402b8c5f128100a6014802718360032014c00b00ae250489d815c801b002c0148a11001a286a014c0290aea2b2a014c00d1152002c85a8e42804f00b4014805702aa009c62f90d3106100b601380290016015c016901b128100b600583392036315c63080ef11d20572014c00b004e15d450d901b1595009e02b8861001621f403388a6802700045d4401180ae42f44be400b811200440058e8f00262b4c010c4bd15b9006e02b897d212a2452009ce8f0016006c54280110026245402b897d0112155c386802113920ce464a8adc8043006432b90f10fc212d40d580728037002c7478013122a22a402b897d18be01b45eb841300362a8c254850b1c61006e517808880273a3c005805703e201b41c482a48017002c008ce8f002215d456f40118aea004c0088e8f15a6006c02b8e8f03e24664036401b9d1e42c2009c0111d1e15d456f80131d1e027448a85b90ce6156c7da8cf9004206442498add1936214c4e440139d1e2b2c4548a8500262a8c6f280888027027448a8a8518be01b42dc8bd719f2091c2098cc10655004602b8e8f0aea25f2006c6450a020222005cfc101110006000800d0016197433086090cf10006013800d0cba) (q (ReplayFast.packedGroup 6 0x7e418280c709c903b625481711bfa100470d87010056391423c8485043606140088289031627544218da521ba1574666813b01d90156016854d0ad2412c02a41bd837a023a0efcbfb005906f60de8c5683bb1e9424e41d9845e02cc017416382c242540b141d581263b82066c0cd032a002a044c4fd0111074627a80888017148c00541c98a4e002a0e2c4610015070e29d800a836f12e400541958962002a0c3c6550015054e1348152829b067c0a6400380ae000a0b8c19f01b5045e2de8214818330cc29e40bb822e0b0405d8135005a045c160800902e217742ed813907660abc0b781551ee60f5c0f781e1018105c608b82c1001205c208bc5f30126061c017802d1d06112c2a681951f1643442958135022e06020cac02d030e002c01785cb1d06114c0b085c3004e35aa0c3ccfd032a00b4117818717a9068e5d686da832b06548d48134832b002c0ca82c1023205520cac1350012036c09c81551eea02120b8cee1027104967ba8134823f00b464d81348233457c01640bb808a02ec7f2800b001204e4066cf9302a902ee20481c4816b315c0b0409d977e022201fc0c9007d01e60a081e901fd01560b0823d02c50116022805500ae008a02ac045001204dc08e404580aa16f480c83ad008a012e1178c290059011600483ad008a08d4016813700f2015402583ab016a02048264079805e027479c8078816b10f48784079816a016a02ac02d052204dc0178055001601e4589405580120eb4148802d008a015c09b802f0176244c02a40bba2d6027202ac513026e00bc004802d005605c48b5810502c10116044804b075a103402b80450016002409b8023005e02ec0aa805b0382015205dc02f227a02d60ae8e4300e502760db83d902b10256706802c80970c94004804b039e0f3417a8cb10dbd012e0e7820b001319cc2de804b001200ca025c0eb2332006c54185110ce616f434d812b171e00ca00dd19901d601b4001801b052202740178ff10b8e4514016401b8036178c00583290ce616f467782cf0502088c23d8f3d000e306200dc01b20820a64025838914d62b6a025d0410156012c8558406809741040fd806d03b6006c2f1800b01d6012c28281a2809703ac09a8c5f012d008e05a802b005a00bc04a804b038a008c0e14095808a002c8558ce713663b1423582a301de2e7c04a404b8cae16f4245804b032900b606682af005a049408c80570c820ed408f83d707b219ac3348067020a02ec0f085310bc203020e0c57503f902c62ba80b0805f15d4017414d8aea05320d1c575034506fe2ba81d482a715d40a941bd8aea0f92052c575014901b62ba806c836f15d418b41ab8aea189a0ccc5750de906462ba840a831315d411841838aea130a0bdc5751f0505de2ba8eee82eb15d44b941738aea45f20b8c575121105be2ba874a82db15d42d3416b8aea26920b4c5751449059e2ba8a3882cb15d454041638aea24020b0c57512d105662ba8a00829f15d454d41498aea2a3a0a3c575116505162ba88c0828315d442d41398aea253209ac575127104c62ba8974824b15d451b411f8aea2bc208cc5750f5904362ba890a821315d449741018aea247207fc57511d503ee2ba8af281eb15d44de40f18aea236a071c57513c903762ba89c081b315d43ad40d78aea222204bc57510ed023e2ba88ce810b15d443440738aea228201dc575158100b62ba802d0016033401d8af1010a2a64044906700e502162ba80cd007600b40058af1016e01b454f807380562afa01dc57515e215d445f802d0076002c29780730332151201dc0570c820ce401d835880e7015c62b8640807715d402b8641117e00b407a80f101f62bc47ca85450aea0ce400587ad15e23e540ee81e71fd2199c1de8ba70a3a147c253848f021204041098378805b1a4c2ba802d03c615d4042802d117e00ec01780d700e62afc0478a99012e40543204097868e17c2047c57500e62afc01d802f01ae01145788097160d01ce2ba80d7019a178c583808f153202243f08073046620ea047c5750262190406685e3027e00ec0178339011e15d4583803b005e033415783d101123b6420c8bb50bee0b743748448811f0d6c0778b9908260aa2042c575011e033404285e3046a00ec0178ed913ae15aa047c575005a22fc02b8641046a04940364085805a08d43498575157e3ddc45f402d81ae03340838907010a020401680ac810b035c06681c1019a035c0838777120e0afc20690008077035c066808f01b215d445f80cd00ae0c8c7b38251154233f4320803b1bba317c042828481b30334075864118ae15d41f180ef04ba145206bc57501ae037402b80d90c8103762ba89e301ba03ac06680c50c8103762ba80cd01ae2afc4f18a9901ba07fc02b8641026a01bc23b8e0508263f3401740dd8aea035c55f89e300da31ac34940d78aea3ff44f140cd8aea035c06685750cd614ac5a08f9481b3145436c89e281af1a4c2ba8071117e035c7bf8abe81af15d419c8071117e24b42548c5b00da142c10e80ef06b608f4017822115322d1c26840b38b2e022204bc0891ed6083a049c2030581020e806800a80f702ec06b405f8a4a002a00dc009083d0056294800a8013196432a800b002a0c8c79f800903fe0fd41fb8f3d08ce06bc0b780068013005432d8323059a3bfc00d82870caa) (ReplayFast.packedGroup 6 0x446c58563000236fa003c031004a0104051850b00da007c01b81d90c7a00bc25480230056013c5a68007060a0f1c0638c650022362c11e81011c9203fa003c5bb03a6089c0c3832100ca02ac1978b7d00ee33cc46c800f000d008e01880410146142c00f802f0952008c03f897900120322011c04106a600c401280a30a16007c01784a912f2008c06440318082007c01884a9005e00dc0138057009900c605180370082007c017802700ae0b04285806d0056027a012c0410146142c036801f005e00dc013802500ae053c018805d005600fa02ec095005d009602080a30a1613cc00f802f006e009405e80c300ae01740ef40c980ae06f2061c06d017a013c02b80c3011e0664080833906b23f3c2a340c3805e013c0168bfb193606fa05ec02f0062158c02b8ba702c1028e02080370952000426840958312077a026c0c3021100fe020801f005e00dc013802502ee01340a240378082007c01b8235007d01fe020807d860a031c1e3820900f900de02b803680fb11ac6b94037808201f401b80bd08f900de05e807d00fe02542e18036812b010403e80951d8a03bc0248037803e0104017805d006d025603e807f090a104c00f80411f1200bc02e856a80fb01fc020801f005e12a47228b4d019201f4209809480fb007c02080e900563b1407780a300fa1272051c02f0916112c016854d1bf2028a074c4871f89032602785bb092601941dc81d3060a031c4a4407f892a010400f8025005e01fc0188162817b007c4d98413008201fe04a802e80bb01b40de823d02aa0214026c0631fd5012662b80ba807f00bc626802c803f01245c58495009212a426b85b9008201245c580bd0a1601b400f804d007e1b7c137401f8192010405e850b0b72036c0248b8b095213a409e801f01d2042c6c280570c46253c65581bd1d0e01341538d1f00ba01fc182410b9e22000420b40c980922e2c6ed40bd96e2012602080bd019201b408580db021e0124001820908d600046bd410f8b723304354843e821712541bd81a8819326cc214810b204e02f6193849516d213da04fcc5f0289026e14880c880ab04e405e8b6b01990106474810f1eba1c0c254850911e60da4268863b0082015c325810f178e01542788f451dee3a0409380ab014e00ac4fc833500ca37f404f8011026501562848369095223cc31d80410c96043c21f8e3d0cb2015401589f9199a0044135884305e217b202ac63b0a120da4020843f0a5612a447984d100ae192c077810f178e01542c1809b03ae39e204dd0f502ae045c04d875500c6393a08bc209022e01346bf41178b4a00642d4883c808318ec020410f8c4a18ec2848bdf0aaa10f432f865902fa23a2083d0bd005d0326064822e81db023c1c9811e81cb025c07e80dc819707443cb40c9805a05d41a240c392f20b02060c91900d902f61da8138815b009c37140a980ae04e2048c41d0875021e0e88130809f00740384045815a0afc0e78fff001500760438137005e00b42a680a9003a01141d3862d0392112c852401d815202440548675009e02f41d48f41074e0a7c162862d069e06c40d981c908ca00740fb802b025902f605480bd058a0e8c2c381b0817b0eac057c62d20020722054c087026e00bc01680a9001201147a080bb015e114c0148158815f153485240a9805a021c05780fb029e114c09b802f0a9a429c05440878132021c05e40af8be602bc04c80bd81ca19d2057c137005e00b42e5811922860522054c611094200ac01d4091820e241c0ca80910015029602b80ba8123070c0564087802619bc0228f410122021c08b80a51fae2c2c20640a5810e045c1f18fdf036610340fb86a28123004c33788b500450236048832d0119028e0848ecb058101ae006802e80d3047c047405591d2258c32c8068809b0004284804d000237f42e98e950d6a0302026c0011bfa14248ab84a9217623a46ff8e9513c101062879152803318fc01385a4800300045278dfd0082000424a84a9149e00bc23c8177002a1e5c2548001093a032412c8a4f005e05dc6fe84f300c62dc46ff806d02b600641464041893a032424a8259005e05dc2a984f300c601b441d801900d602f41444019892a09ac477400180ae0004218802f085a104c012805523120062012c01b0239006625481c88003015c6fe80190c7a009402086230aaa0002020c0190e0237f400c80250c7a17cc2bd8561085214cc67e816d1bb63a1c36f8497048a409c78a86b1079e02bc06486e7211a133406180a504e605fc052806d060a032c1e8831520c20b6416d8d92804b37f431e84a90e0210a42aa90fe803337f4241842500320104136826b0b9a20ac012813b043601345f38b7c809b01b410483050452133c05240419bfa18f4215802f08f200b42a68425008243742ff804d02963f62026cdfd0c7a00642158425005e00b42a6804121ba17942e686030952015c004804d0712142c12a835f050e3af40a8404d88f210ac67380570436049c0c280a916e101060178057003e20ac0208009065e09d44d4404188260c144438568803346240768041085a37f40268121003239146ed86df060a04f4052404d87ce01040268121085a0064197859f0bb2254c03884cb014503b66fe80ed04d609b40b8802b1c8a3b74036821b087a10dc01285cd0276043c0388ea9035a)))) (q (q (ReplayFast.packedGroup 6 0x2400e801b024603740108f67010207443cb8541032a14ac00a808303450086004801d00360374091802f004203d40e885410a564024297844b00bd0086004801d0036037400783231e7e08d405b915b00d9006e00480c501a6000a009c00f0006054c0164009802600b40048c9b02190026009802d0012326c08040098012013c1a9801b0aaa004c635806d001e07442a0852b1eae03bc0108257048e00ac2b884131d4a061c041902706a202e2015c1ff0712197c2df808d036900860ff83891d7243542df9047036a044c164401b800608bc02c8bb08027000c027819701ba03c409180d903a2151c2a080cb0a5614c40ca8015089600b42e587850b6a17ec03d82b122b500260048003015a00ba004c02f047a000c08680250201000e00780130012000c02780210036043406e8925046a08f467c802e8037008401580130006003c07c80c08007015c0078003003600ae02b800f002600240038c5700d1006e1c4869a800700ac00d8003007a0082015c013001e00240034003801e004c00180c08043003c0098009000e015c09a8013001e0024076401b8026003c001806d19f2008400d802f001a015c007801300123d3c40b823d03bd0086009800f0012001c48c8057005e04c4086807301ba0674016401b8026003c001806d19f200bc00680091232015c19784c9035603442608035047a08e430784a3094a05bc07382870d66098c43f40178282326c04b4013807603ec00b80130a5e12848248337023600b2009c017000e013c002823500ae004c160401786ea038c01d803101c6125400b80c506e9005e00b802f01c6015c16081891249005e24a80e307c6015c16085bf124a08d475c822f005a042436782930055003e00d801706ea00dc010801b002e05ec36c800f01c500de00d8021002e0dd40bd86d90057001c071402583a2008e0068024802f008400b8057004604e200bc01b004200dc01f80170056015c049402b80560ecc336852b00ae033200bc02d008a172c07e835d0cd20ecc1db80d918c2401422d90930d9a183401c85b107f6216400b8ea70dc22f645958c0d0ccd011601686eb012d00de00d803701ba015c0ae802100e627d4098403f803600de00780068043013c063801b0042059c33485cb0059008601b8383004100de010801b01c6019c0b5402b80ae04d2010c0a90036015c0ea401b80ae00ac00d81550042013c09a8505020500860aa80bb010a001c092401b804224940108393018e006c0158f0910de1b641ec83d70562040428287310ee100860158021006e013c06e81231e86011201bc01b000e008402380dc803700ac010801b006e3d0c01f80450245011e8028096808b031c7398ee118ae1dc40828f2307b214c407981a6807f00ac00d85bd018e04ba01bc01b0056014406e402b805605ac0b485050017002c8a8402b8036001a010c057004204e401b80ff003605ac0158021006e03fc0ae803f008a056201bc02100ae04e42098047009e05ac01b8924808f015c0108139055e057406b8fc3000e05aa010c41300ae0084027804701ba04c4028810d01ba041c2dc814d0af1011e010800d01b600ba022c413083a34fc017403f87c601aa01bc235047a11d40174021808a011c209804900ae012c01b800d03a200bc23a82351f6e001c07e8020806f001c01f4021812e00dc19d80208097021406681e90a5607442a1404980ae05540e086d9000e048a023c04500ae01cc09889f5000e0372022c01b00ae02ec2de8045008e03940e38096808f015c02880ba808b006c02b80bb0b7a037c09140418a0a016a01fc0f101fe040403c8f72807b08d401bc92501ca0d72018cfc3028900ae0b986d8804b009c2b2401f812e3dfc06e401383223f42002c01b0026029c1e4862d06460f0c1d4802d05220d3431582fb01560724225804507ea197c169800503962c4c0174013803e02bc00f862d0036004c0e281c88027004c2e1834f063206e200fc057003e007400d800900020644024401f805a007c121802f0a9a060200fc02d00360024117801f005e01642e0802d0b9617e4180809b0599007e1178f2d1e49006e02b8137000200bc00e80bb004600a405d400f80ae003c01680010076449c0ae400f803a02ec7bf801b0289001e038800f000e0004012802b02be00bc00f8031008e0432018c41d012208f40c1809d0201007e1a9801f016900ae007808b004b003c003835300020ce4012818302e60ed48a0802f203a14cc025402598ae001a007c00f0002001c0bd8c56804705cc62b401b80ce035a007c01b001e00b200dc01b0059007e0b280fd0335006e003800103823e2c008c52f00170654295800a801f06341ac800780ae001c02a800102620214047800f0b8e004400d802f204a16ec79b8160803719cc299855506d64582008c0e1045d003e00380551f7219cc1978a8b071200f41994007800e0154042815503ca01b40ed82c1012619a42fd83ad15a9001e0aa8547010e000602080a30a16009401880070002013c855846b001e32bc09c400f8146142c02080250062000485583050cae007c01b81d9068e0444690400180620104051850b000200ac00d807c8003001c01280310b76010400f802f000203ac0478135204a45a401640018082028c285801f006e076431e802f09520c141e380c718ca) (q (ReplayFast.packedGroup 5 0x20c03c807f09e6002c264402da042006600c801300360134000913300bd006600985d10bae000c01e4013876a0f5c2ef903100a61dc419c8c57076a0f640dd891f157a0282005c03501f200c2002c005001605e403e8005001600b40c986df0b76004c21e8c1c8027025c019400b80f6064a002c00b000a023c32f85550ae201d411a8003012213cc02b84950e1a12d400984790f2e0722009cba702a9002e002800303521252002c09100ee004c037808b000a002c01d804d04ce0122005c01300de022c0028019107e002c73940198026005602b8067017d004e00a8005076a004c005866a8027015c0008012802b01bc0458001000a017c00c806900b600540174019800a002c86c8090802705540048c56800b025424a8005012a035404a83db000a024402b801300ee064c0a1828d051e09ac1c24013819e0152002c095000a0254000800f012201dc02b80130136006443240058122015c0008077000900660138dc28027015c028812b1a820064695400b8026002a04dc3b5010e026c07b805e800f37f45e28006813b02cc0068d24801f003c0ee409b801e081200cc00f0031000e0cf800280eb01d40014097801e052a04ac1cd0005024e00786508123455c001408f990e000a046c00f0aa1022e7268002810f003c3534085a20e000a041cc1b0005020635e800280ff1a94001407d801e224a03dc5d3000501e6325800280ef143400140739c7a000a037c63b000501b631c800280d719bc0014069801e287a032c00f1105018e007871080bf003c0ae405d801e217202dc00f14390156007833480a3003c104404f801e1ffa026c00f100d012e00787b68093003c4064047801e2012022c00f10150106007894a807f003c4a2403d801e28d201dc00f101100e60078a26806f003c5184035801e230a018c00f0f8d00be0078a22805b1924001402b801e24c200bc0170f7500965fc801f1fd1008600783b51205007e00783b502b90076044806300b5006e8698002802f016c007901b02b9001600782ed000900560068fac802714bc0ca400f9d1e000a005c52b0a5e2f1400a400984020552003d0eb0929001602b82090b4a04ac69540038002015c0018005000e01a2002c0a50007003c009800b000a03c400180dd005a0c8c0a9802f002e30d411a829105960a540378e0501e90016004800500b63dfc0a340058036001c001802d031a403c002401b805a457c0014013855e001c0094017801603740048f77012d004e0058009003d002e19d800b06b200240e0400b8026010400540138012004c7e18393002e00b2009c013005e000c2f98025004e02c42fb4009801e) (ReplayFast.packedGroup 4 0x2402b80bf076a21346148104801f00240038014801300240038049001e33f401d80590025003e0038057017e0004018805f1efe012c0228c9b00c1002602b8007017e00240078067032e01340238027002d00760218030802f000402f806303a204a2009d11b0089003e0038057017e211401480488013001c02b800900263dfc05f4009800e1f0400a804a800f015c0008007001e0024000800701f2452c02f400f802e0554007801f09f2151a00bc001001e04fc00390db0135003e0c98155002e00740f6800f1afd0076020911b0c81005e0aa813f002e07b40208059004e024c0468fe9092a00bc3864017800200740d2400798ae015c0aa8007003e13e401080170a8d008602b8155003e13e4010401f8002007a010c057075a00840d28001027e076c0d781b1074e0d3c1254007801e315c02b8007096e00040aa813f02560144696801783da079402e4007805a000402b8c57000e017c0c788c6800f001c02b8c57002e00fc0c788cc802f0224011400780ae315c0038001002e0552003c00118ae017c0448155004a12542df870d000e00be0db85bf1aba11e40e4402d80ae315c0aa914b0081005e0f6801d0a8d004e00080168017015c070801300150066000800d00bd002e01680190bae17442e3800100be003401e806f06a6))) (q (ReplayFast.packedGroup 3 0x1a403d84f30002002c034800500be003c2648f6301de06bc1f940098002004c02f800d0012000400a805f001e02047a1804e8013005c0048001022a017a00bc0010026017c006801b0002017c0078f430039004e009801b0099004e0038001001600e402f806d0022004a00ac06b000d0046279807880170004005801500bd002e04e8003002a016c00580110ccd00560058ee0802744d4007c001001e006c05f815503da39942a3400f82aa000402f801b017e13e400780351fd601740388641193600aa007c0070002017c00d80bf02aa13e4001803f00323a9400440038006001a004c1870109001e00d8007001e) (q (ReplayFast.packedGroup 2 0x14004803700ca03f40378011002d002600780150002006c043806d00e613cc00b4005802a0034036800500e613cc00a800900260264007801b081a006400781a100610066000805f01f2005e000805f00321322006c00100be002c007801b226600ea003c5f3000d002600380010026017c006800b0012) (ReplayFast.packedGroup 0 0xae000c000800f00160412000c001000e004c02f800b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34561 : (runProg 6 (evenMask 217) (s34561,get4 s34561 0) p34561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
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
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h63 h64 h69 h77 h84 h91 h94 h99 h100 h104 h107 h110 h112 h116 h117 h127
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
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u103 := (R u104 (R u99 (R u71 Z2010 71) 99) 104)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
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
  have good : Claims4 f s34561 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4828,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z798,Z5606,Z798,Z798⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6356,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2913⟩,⟨⟨Z290,Z4985,Z290,Z290⟩,⟨(R u84 Z1010 84),Z5715,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1960,Z6580,Z1960,Z1960⟩,Z3322⟩,⟨⟨Z461,Z5266,Z461,Z461⟩,⟨Z1182,(R Z5863 u117 117),Z1182,Z1182⟩,⟨Z2259,(R Z6926 u77 77),Z2259,Z2259⟩,Z3800⟩,⟨⟨Z595,(R Z5398 u112 112),Z595,Z595⟩,⟨Z1433,Z6128,Z1433,Z1433⟩,⟨Z2626,(R Z7488 u116 116),Z2626,Z2626⟩,(R Z4621 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4847 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R (R Z5634 u112 112) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R Z6412 u28 28),Z1735,Z1735⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z315 7),Z5019,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,Z5765,Z1054,Z1054⟩,⟨(R u57 Z2089 57),(R Z6668 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384⟩,⟨⟨Z484,Z5300,Z484,Z484⟩,⟨Z1217,Z5982,Z1217,Z1217⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7049,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4079⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5517 u117 117),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6188,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2678,(R (R Z7595 u28 28) u116 116),Z2678,Z2678⟩,Z4687⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4887 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z888 u20 20),(R (R Z5659 u100 100) u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1832,Z6480,Z1832,Z1832⟩,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z363 71),Z5054,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1105,Z5786,Z1105,Z1105⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6753,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3446⟩,⟨⟨Z547,Z5344,Z547,Z547⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z6024 u116 116),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R Z7135 u28 28) u116 116),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z4281⟩,⟨⟨(R u7 Z716 7),Z5549,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1581,(R Z6240 u77 77),Z1581,Z1581⟩,⟨(R u126 Z2816 126),(R Z7737 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4748⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4944,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z915,(R (R Z5687 u100 100) u112 112),Z915,Z915⟩,⟨Z1902,Z6532,Z1902,Z1902⟩,(R u126 Z3204 126)⟩,⟨⟨(R u1 Z405 1),Z5239,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1143 7),(R Z5838 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2221 107),Z6886,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3524⟩,⟨⟨Z578,Z5363,Z578,Z578⟩,⟨Z1322,Z6058,Z1322,Z1322⟩,⟨Z2560,(R (R Z7322 u28 28) u77 77),Z2560,Z2560⟩,Z4427⟩,⟨⟨Z768,(R Z5581 u117 117),Z768,Z768⟩,⟨Z1638,Z6308,Z1638,Z1638⟩,(R u63 Z2843 63),(R Z4795 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4833,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z807 u112 112),Z5612,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6364 u28 28),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R Z2926 u116 116)⟩,⟨⟨(R Z294 u69 69),Z4989,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5733 u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1969,(R Z6594 u116 116),Z1969,Z1969⟩,Z3326⟩,⟨⟨Z469,Z5274,Z469,Z469⟩,⟨Z1198,Z5954,Z1198,Z1198⟩,⟨(R u107 Z2271 107),(R Z6957 u116 116),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3854⟩,⟨⟨Z609,Z5406,Z609,Z609⟩,⟨(R u84 Z1437 84),Z6138,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u99 Z2656 99),(R Z7520 u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z4641⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4861 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R Z5639 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z6428,Z1746,Z1746⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z321 71),Z5034,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5770 u112 112) u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6694 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3390⟩,⟨⟨Z488,Z5305,Z488,Z488⟩,⟨Z1223,(R Z5990 u28 28),Z1223,Z1223⟩,⟨(R Z2347 u77 77),Z7071,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z4103⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5524 u100 100),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1497 u77 77) u94 94),Z6200,(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R Z2689 u20 20),(R Z7641 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z4709 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4895,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,(R (R Z5665 u100 100) u112 112),Z897,Z897⟩,⟨(R (R (R Z1841 u35 35) u40 40) u164 164),(R Z6494 u28 28),(R (R (R Z1841 u35 35) u40 40) u164 164),(R (R (R Z1841 u35 35) u40 40) u164 164)⟩,Z3116⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5200,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1118,(R Z5820 u112 112),Z1118,Z1118⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6782,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3488⟩,⟨⟨Z553,(R Z5348 u117 117),Z553,Z553⟩,⟨(R u121 Z1270 121),Z6032,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2507,(R Z7192 u28 28),Z2507,Z2507⟩,Z4303⟩,⟨⟨(R u7 Z723 7),Z5564,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z6254 u28 28) u77 77),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2826,(R Z7744 u28 28),Z2826,Z2826⟩,(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4950,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z944 84),(R (R Z5691 u100 100) u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6546 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z427 65),Z5244,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),(R (R Z5843 u112 112) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2225 107),Z6890,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3548⟩,⟨⟨Z582,Z5371,Z582,Z582⟩,⟨Z1338,Z6068,Z1338,Z1338⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7354 u28 28) u77 77),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4455 u117 117)⟩,⟨⟨Z774,(R Z5588 u100 100),Z774,Z774⟩,⟨Z1650,Z6318,Z1650,Z1650⟩,(R (R Z2873 u117 117) u127 127),(R Z4814 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4838 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R Z5625 u112 112),Z811,Z811⟩,⟨(R u65 Z1704 65),Z6390,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨(R Z298 u69 69),(R Z4997 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1023,Z5738,Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6614,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3355⟩,⟨⟨Z476,(R Z5288 u117 117),Z476,Z476⟩,⟨(R Z1205 u20 20),Z5964,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2294 u100 100) u112 112),(R Z6990 u116 116),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z3997⟩,⟨⟨Z621,(R Z5413 u117 117),Z621,Z621⟩,⟨(R Z1443 u91 91),Z6160,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R Z2661 u116 116),(R Z7568 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4876 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z5644,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,(R Z6442 u116 116),Z1758,Z1758⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z335 7),(R Z5039 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1077,(R Z5775 u117 117),Z1077,Z1077⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6708,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3422⟩,⟨⟨Z492,Z5327,Z492,Z492⟩,⟨(R u84 Z1227 84),Z5998,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u63 Z2409 63),(R Z7080 u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z4197⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),(R (R Z5528 u100 100) u117 117),(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨Z1555,Z6220,Z1555,Z1555⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7652,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4723⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4901,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z903 84),(R Z5669 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1876,Z6504,Z1876,Z1876⟩,(R Z3121 u116 116)⟩,⟨⟨Z387,Z5222,Z387,Z387⟩,⟨(R Z1127 u94 94),Z5825,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2183 u110 110),(R Z6808 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3501⟩,⟨⟨Z561,(R Z5353 u100 100),Z561,Z561⟩,⟨(R Z1282 u91 91),(R Z6040 u77 77),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2524 57),Z7229,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4391⟩,⟨⟨(R u71 Z740 71),(R Z5569 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1606,(R Z6272 u77 77),Z1606,Z1606⟩,⟨(R u63 Z2830 63),(R Z7774 u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4782⟩⟩,⟨⟨⟨Z263,(R Z4972 u112 112),Z263,Z263⟩,⟨(R u84 Z997 84),(R Z5696 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6558 u28 28),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 Z3303 126)⟩,⟨⟨Z446,(R (R Z5251 u100 100) u112 112),Z446,Z446⟩,⟨(R u71 Z1165 71),(R (R Z5848 u112 112) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2238 107),Z6895,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3633⟩,⟨⟨Z587,(R Z5378 u117 117),Z587,Z587⟩,⟨(R u27 Z1353 27),Z6092,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R Z2607 u116 116),(R Z7434 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4495 u100 100)⟩,⟨⟨Z779,(R Z5593 u100 100),Z779,Z779⟩,⟨(R Z1654 u94 94),Z6336,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z4819 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4843 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z5629,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,Z6400,Z1724,Z1724⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z305 7),Z5010,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1046,(R Z5748 u117 117),Z1046,Z1046⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6626,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,Z3375⟩,⟨⟨Z480,(R (R Z5294 u112 112) u117 117),Z480,Z480⟩,⟨Z1210,Z5974,Z1210,Z1210⟩,⟨Z2313,Z7003,Z2313,Z2313⟩,Z4055⟩,⟨⟨Z653,Z5513,Z653,Z653⟩,⟨Z1464,(R Z6172 u77 77),Z1464,Z1464⟩,⟨Z2671,(R Z7589 u28 28),Z2671,Z2671⟩,(R Z4667 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z871,Z5650,Z871,Z871⟩,⟨(R Z1762 u100 100),Z6452,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z340 7),Z5048,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5780,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2128 121),Z6737,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3428⟩,⟨⟨(R u107 Z526 107),Z5338,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6016,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2423 u43 43),Z7112,(R Z2423 u43 43),(R Z2423 u43 43)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u7 Z707 7),(R Z5535 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u27 Z1564 27),(R Z6228 u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u126 Z2809 126),(R (R Z7695 u28 28) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4934,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z907,(R Z5682 u100 100),Z907,Z907⟩,⟨Z1893,Z6522,Z1893,Z1893⟩,(R u126 Z3195 126)⟩,⟨⟨(R u1 Z396 1),(R Z5231 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1135 7),Z5830,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2188 u110 110),(R (R Z6846 u28 28) u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3517⟩,⟨⟨Z574,(R Z5358 u100 100),Z574,Z574⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6048,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2542 121),(R Z7292 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4411⟩,⟨⟨(R Z754 u77 77),Z5575,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6292 u77 77),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2837,(R Z7796 u116 116),Z2837,Z2837⟩,Z4791⟩⟩,⟨⟨⟨Z270,(R Z4979 u100 100),Z270,Z270⟩,⟨(R u84 Z1002 84),(R (R Z5702 u100 100) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z1951 104),(R Z6566 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3318⟩,⟨⟨Z456,(R Z5255 u100 100),Z456,Z456⟩,⟨(R u71 Z1172 71),Z5855,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2255,Z6900,Z2255,Z2255⟩,Z3756⟩,⟨⟨Z591,(R Z5393 u117 117),Z591,Z591⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z6108 u77 77),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R Z2612 u116 116),(R Z7449 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4547⟩,⟨⟨Z787,Z5598,Z787,Z787⟩,⟨Z1659,(R Z6344 u116 116),Z1659,Z1659⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z801,Z5609,Z801,Z801⟩,⟨(R u65 Z1692 65),Z6358,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u104 Z2914 104)⟩,⟨⟨Z291,Z4986,Z291,Z291⟩,⟨(R u84 Z1013 84),(R Z5725 u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1962 104),Z6586,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3323⟩,⟨⟨Z462,Z5269,Z462,Z462⟩,⟨Z1184,(R Z5864 u117 117),Z1184,Z1184⟩,⟨Z2260,(R Z6931 u77 77),Z2260,Z2260⟩,Z3821⟩,⟨⟨Z598,(R (R Z5399 u112 112) u117 117),Z598,Z598⟩,⟨(R u84 Z1434 84),(R Z6130 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u99 Z2651 99),(R Z7491 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,(R Z4623 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4852 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z5635 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1736,Z6416,Z1736,Z1736⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z316 7),Z5030,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1060,Z5766,Z1060,Z1060⟩,⟨(R u57 Z2091 57),Z6672,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3385⟩,⟨⟨Z485,Z5301,Z485,Z485⟩,⟨(R u84 Z1219 84),Z5984,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z7051 u116 116),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,Z4091⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5518,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1484,Z6192,Z1484,Z1484⟩,⟨Z2680,(R Z7596 u28 28),Z2680,Z2680⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4890 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z891 84),(R Z5660 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1833,Z6484,Z1833,Z1833⟩,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5195,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1108,(R Z5817 u112 112),Z1108,Z1108⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6754 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3469⟩,⟨⟨Z548,(R Z5345 u112 112),Z548,Z548⟩,⟨(R u57 (R u27 Z1250 27) 57),Z6026,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7159,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4283⟩,⟨⟨(R u7 Z719 7),(R Z5559 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1582,(R Z6244 u77 77),Z1582,Z1582⟩,⟨(R u126 Z2818 126),(R (R Z7739 u28 28) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4749⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4945 u112 112),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z917,(R (R Z5688 u100 100) u112 112),Z917,Z917⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6534 u28 28),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u65 Z415 65),(R Z5240 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1145 7),(R (R Z5839 u112 112) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2222 107),Z6887,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3545⟩,⟨⟨Z579,Z5365,Z579,Z579⟩,⟨Z1328,Z6060,Z1328,Z1328⟩,⟨Z2576,(R Z7331 u77 77),Z2576,Z2576⟩,Z4431⟩,⟨⟨Z770,(R Z5582 u117 117),Z770,Z770⟩,⟨Z1640,(R Z6310 u28 28),Z1640,Z1640⟩,Z2848,Z4796⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4834 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z808 u112 112),(R Z5613 u117 117),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6368,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z295 u69 69),(R Z4992 u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5734 u112 112) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1975 u110 110),(R Z6596 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3351⟩,⟨⟨Z470,Z5275,Z470,Z470⟩,⟨Z1202,Z5956,Z1202,Z1202⟩,⟨(R u107 Z2272 107),(R Z6961 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3866⟩,⟨⟨Z615,Z5409,Z615,Z615⟩,⟨(R u84 Z1438 84),Z6148,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2657,(R Z7522 u28 28),Z2657,Z2657⟩,Z4643⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z5640,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,Z6434,Z1755,Z1755⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z330 71),(R Z5036 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5771 u112 112),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 Z2115 121),Z6700,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3412⟩,⟨⟨Z489,(R Z5307 u117 117),Z489,Z489⟩,⟨Z1224,(R Z5992 u28 28),Z1224,Z1224⟩,⟨Z2401,(R Z7072 u28 28),Z2401,Z2401⟩,(R Z4107 u117 117)⟩,⟨⟨Z689,(R (R Z5525 u100 100) u112 112),Z689,Z689⟩,⟨(R (R Z1498 u77 77) u94 94),Z6202,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨Z2731,(R Z7648 u28 28),Z2731,Z2731⟩,(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4896,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z899,(R Z5666 u100 100),Z899,Z899⟩,⟨Z1871,(R Z6496 u28 28),Z1871,Z1871⟩,(R Z3118 u116 116)⟩,⟨⟨(R u71 Z368 71),(R Z5201 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1123 u94 94),(R Z5821 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2164,(R Z6783 u28 28),Z2164,Z2164⟩,Z3489⟩,⟨⟨Z555,Z5349,Z555,Z555⟩,⟨(R u121 Z1271 121),Z6034,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2509 57),Z7198,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4305⟩,⟨⟨(R u7 Z725 7),(R Z5566 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1603 u127 127),(R (R Z6256 u28 28) u77 77),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u63 Z2827 63),(R (R Z7746 u28 28) u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4774⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4966,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z947 84),(R Z5693 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6548 u28 28),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z428 65),Z5245,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),(R Z5844 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z6891 u28 28),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,Z3550⟩,⟨⟨Z583,Z5374,Z583,Z583⟩,⟨(R Z1339 u94 94),Z6080,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z7358 u28 28) u77 77),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4457⟩,⟨⟨Z775,(R Z5590 u100 100),Z775,Z775⟩,⟨Z1651,Z6320,Z1651,Z1651⟩,(R (R Z2874 u103 103) u117 117),Z4815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4839 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z5626,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z6392,Z1712,Z1712⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z302 7),(R Z4999 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1032,Z5741,Z1032,Z1032⟩,⟨(R u104 Z2072 104),Z6618,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3357⟩,⟨⟨Z477,Z5289,Z477,Z477⟩,⟨Z1206,(R Z5968 u77 77),Z1206,Z1206⟩,⟨Z2295,(R Z6993 u28 28),Z2295,Z2295⟩,(R Z4023 u112 112)⟩,⟨⟨Z623,Z5415,Z623,Z623⟩,⟨Z1447,(R Z6162 u116 116),Z1447,Z1447⟩,⟨Z2667,Z7569,Z2667,Z2667⟩,(R (R Z4659 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4877,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,Z5645,Z859,Z859⟩,⟨(R Z1759 u100 100),(R Z6444 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z336 7),(R Z5040 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1079,Z5776,Z1079,Z1079⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6710 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3424⟩,⟨⟨Z493,(R Z5328 u100 100),Z493,Z493⟩,⟨Z1228,Z6006,Z1228,Z1228⟩,⟨(R u63 Z2411 63),Z7089,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z4199⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z5529 u100 100),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R u63 Z1557 63),Z6222,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7654,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4925 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),(R Z5670 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1879,Z6512,Z1879,Z1879⟩,(R Z3123 u116 116)⟩,⟨⟨(R u1 Z389 1),(R Z5223 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1128 u94 94),Z5826,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2185 u110 110),Z6820,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3503⟩,⟨⟨Z564,(R Z5355 u100 100),Z564,Z564⟩,⟨Z1288,Z6042,Z1288,Z1288⟩,⟨(R u57 Z2525 57),(R Z7248 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4399⟩,⟨⟨(R u71 Z748 71),(R Z5570 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,(R Z6280 u77 77),Z1614,Z1614⟩,⟨Z2831,Z7775,Z2831,Z2831⟩,(R Z4787 u100 100)⟩⟩,⟨⟨⟨Z267,(R Z4975 u117 117),Z267,Z267⟩,⟨(R u84 Z998 84),(R (R Z5698 u100 100) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6560 u28 28),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 Z3305 126)⟩,⟨⟨Z450,(R Z5252 u100 100),Z450,Z450⟩,⟨(R u71 Z1167 71),(R Z5850 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,Z6897,Z2242,Z2242⟩,Z3663⟩,⟨⟨Z588,Z5379,Z588,Z588⟩,⟨(R u27 Z1358 27),(R Z6094 u116 116),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2608 u116 116),(R Z7444 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4531⟩,⟨⟨Z780,(R (R Z5594 u100 100) u117 117),Z780,Z780⟩,⟨(R Z1655 u94 94),Z6338,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2878,Z4820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4844 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),Z5630,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1726,Z6404,Z1726,Z1726⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z306 7),(R Z5014 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1047,Z5750,Z1047,Z1047⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u112 112),Z6628,(R (R u104 (R Z2080 u103 103) 104) u112 112),(R (R u104 (R Z2080 u103 103) 104) u112 112)⟩,Z3376⟩,⟨⟨Z481,(R Z5295 u112 112),Z481,Z481⟩,⟨Z1212,Z5976,Z1212,Z1212⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7007 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4059⟩,⟨⟨Z654,(R Z5514 u112 112),Z654,Z654⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6176,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2672,(R Z7591 u28 28),Z2672,Z2672⟩,Z4675⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4883 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z881,(R Z5653 u100 100),Z881,Z881⟩,⟨(R Z1764 u100 100),(R Z6456 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u7 Z342 7),Z5049,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5781,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2136,(R Z6738 u28 28),Z2136,Z2136⟩,Z3441⟩,⟨⟨(R u107 Z532 107),(R Z5340 u100 100),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u57 Z1242 57),Z6018,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2440 107),Z7122,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4247⟩,⟨⟨(R u7 Z710 7),(R Z5538 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6232,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R u126 Z2812 126),Z7699,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4741⟩⟩,⟨⟨⟨Z163,Z4935,Z163,Z163⟩,⟨Z908,(R (R Z5683 u100 100) u117 117),Z908,Z908⟩,⟨Z1894,Z6524,Z1894,Z1894⟩,(R u126 Z3197 126)⟩,⟨⟨(R u1 Z398 1),Z5233,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),(R Z5832 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2216 107),(R Z6883 u116 116),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3519⟩,⟨⟨Z575,(R (R Z5359 u100 100) u117 117),Z575,Z575⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6052,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2547 121),(R (R Z7297 u28 28) u77 77),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4413⟩,⟨⟨Z758,(R Z5577 u117 117),Z758,Z758⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6296,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u63 Z2839 63),(R Z4792 u112 112)⟩⟩,⟨⟨⟨Z287,Z4981,Z287,Z287⟩,⟨(R u84 Z1004 84),(R (R Z5703 u100 100) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1954 104),(R Z6568 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3319⟩,⟨⟨Z457,(R Z5256 u100 100),Z457,Z457⟩,⟨(R u71 Z1174 71),(R Z5857 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2256,(R Z6920 u77 77),Z2256,Z2256⟩,Z3757⟩,⟨⟨Z592,Z5394,Z592,Z592⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z6114,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,⟨Z2613,(R (R Z7451 u28 28) u116 116),Z2613,Z2613⟩,Z4567⟩,⟨⟨Z790,Z5600,Z790,Z790⟩,⟨(R u1 Z1666 1),Z6348,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z4824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4831 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z805,(R Z5610 u112 112),Z805,Z805⟩,⟨(R u65 Z1694 65),Z6360,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u104 Z2920 104)⟩,⟨⟨Z292,(R Z4987 u117 117),Z292,Z292⟩,⟨(R u84 Z1017 84),Z5730,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1963 104),Z6588,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3324⟩,⟨⟨Z466,(R Z5270 u112 112),Z466,Z466⟩,⟨Z1196,Z5866,Z1196,Z1196⟩,⟨Z2261,(R Z6936 u28 28),Z2261,Z2261⟩,Z3823⟩,⟨⟨Z605,(R Z5400 u112 112),Z605,Z605⟩,⟨(R u84 Z1435 84),(R Z6132 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2652,(R Z7502 u28 28),Z2652,Z2652⟩,Z4631⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4857,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u65 Z845 65),(R Z5636 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z6418,Z1743,Z1743⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z317 7),(R Z5032 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1070 u69 69),(R Z5768 u112 112),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u57 Z2093 57),Z6690,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3386⟩,⟨⟨Z486,(R Z5303 u117 117),Z486,Z486⟩,⟨(R u84 Z1221 84),Z5986,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2345 u77 77) u110 110),(R (R Z7058 u28 28) u77 77),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,(R Z4095 u112 112)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5519,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1495 u94 94),(R Z6194 u28 28),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2683,(R Z7603 u116 116),Z2683,Z2683⟩,Z4699⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4891,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z892 84),(R Z5661 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1834,(R Z6488 u116 116),Z1834,Z1834⟩,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z365 71),(R Z5196 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1112,(R Z5818 u112 112),Z1112,Z1112⟩,⟨(R (R Z2160 u58 58) u170 170),Z6760,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3471⟩,⟨⟨Z550,Z5346,Z550,Z550⟩,⟨(R u57 (R u27 Z1251 27) 57),Z6028,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z7177 u77 77),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4291⟩,⟨⟨(R u7 Z720 7),(R Z5562 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1600 u91 91),(R Z6248 u77 77),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2821 u117 117),(R Z7740 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4770⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4946,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u27 Z935 27),(R (R (R Z5689 u100 100) u112 112) u117 117),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6536 u28 28),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z421 65),Z5241,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),(R Z5840 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 (R u99 Z2223 99) 107),Z6888,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,Z3546⟩,⟨⟨Z580,(R Z5366 u112 112),Z580,Z580⟩,⟨(R Z1336 u94 94),(R Z6062 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7349 u77 77),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4439⟩,⟨⟨Z771,Z5584,Z771,Z771⟩,⟨Z1642,(R Z6312 u28 28),Z1642,Z1642⟩,Z2858,Z4797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4835,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z809 u112 112),Z5614,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6380,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z296 u69 69),(R (R Z4995 u100 100) u112 112),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5735 u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6600,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3352⟩,⟨⟨Z472,(R Z5285 u112 112),Z472,Z472⟩,⟨(R Z1203 u20 20),Z5958,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2278 107),(R Z6972 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3868⟩,⟨⟨Z618,Z5410,Z618,Z618⟩,⟨Z1439,Z6154,Z1439,Z1439⟩,⟨(R u99 Z2658 99),(R (R Z7529 u28 28) u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,(R Z4649 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4865,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),Z5641,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,Z6436,Z1756,Z1756⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z5037 u112 112),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5772 u112 112),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u121 Z2117 121),(R Z6702 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3413⟩,⟨⟨Z490,(R Z5308 u117 117),Z490,Z490⟩,⟨(R u84 Z1225 84),Z5994,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2403,Z7073,Z2403,Z2403⟩,Z4111⟩,⟨⟨(R (R Z699 u77 77) u94 94),(R Z5526 u100 100),(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨Z1553,Z6212,Z1553,Z1553⟩,⟨Z2735,(R (R Z7650 u28 28) u116 116),Z2735,Z2735⟩,(R Z4713 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4898 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),(R Z5667 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1873,Z6500,Z1873,Z1873⟩,(R Z3119 u116 116)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5202,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1124 u94 94),Z5823,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2171,Z6789,Z2171,Z2171⟩,Z3498⟩,⟨⟨Z557,Z5350,Z557,Z557⟩,⟨(R u121 Z1279 121),Z6036,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2512 57),(R Z7200 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4307⟩,⟨⟨(R u71 Z736 71),(R Z5567 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6260 u77 77),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2828,(R Z7755 u28 28),Z2828,Z2828⟩,Z4776⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4967 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z5694 u100 100) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1924,(R Z6554 u28 28),Z1924,Z1924⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z436 u77 77),(R Z5248 u100 100),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u71 Z1161 71),(R Z5845 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6892,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,Z3613⟩,⟨⟨Z585,(R Z5375 u112 112),Z585,Z585⟩,⟨(R Z1340 u94 94),Z6086,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2596,(R Z7413 u28 28),Z2596,Z2596⟩,Z4459⟩,⟨⟨Z777,(R (R Z5591 u100 100) u112 112),Z777,Z777⟩,⟨Z1652,Z6328,Z1652,Z1652⟩,(R (R (R Z2875 u103 103) u117 117) u127 127),Z4816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4841 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),Z5627,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1717,(R Z6394 u116 116),Z1717,Z1717⟩,(R u121 Z2950 121)⟩,⟨⟨(R u7 Z303 7),(R Z5000 u100 100),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1038,Z5744,Z1038,Z1038⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u112 112),Z6620,(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u112 112)⟩,Z3372⟩,⟨⟨Z478,Z5290,Z478,Z478⟩,⟨(R Z1207 u20 20),Z5970,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2308,(R (R Z6999 u28 28) u116 116),Z2308,Z2308⟩,Z4031⟩,⟨⟨Z625,(R Z5509 u100 100),Z625,Z625⟩,⟨Z1459,(R Z6164 u116 116),Z1459,Z1459⟩,⟨Z2668,(R Z7578 u28 28),Z2668,Z2668⟩,(R Z4663 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4879 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,(R Z5647 u117 117),Z864,Z864⟩,⟨(R Z1760 u100 100),Z6448,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z337 7),Z5042,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1082,Z5777,Z1082,Z1082⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6712 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3425⟩,⟨⟨(R Z515 u43 43),(R Z5333 u112 112),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1232,Z6008,Z1232,Z1232⟩,⟨(R u63 Z2415 63),(R Z7097 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z4221⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5530 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z6224,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7658 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4737⟩⟩,⟨⟨⟨Z141,Z4929,Z141,Z141⟩,⟨(R u84 Z905 84),(R (R Z5680 u100 100) u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1885,Z6518,Z1885,Z1885⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u1 Z392 1),Z5227,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1129,(R Z5828 u117 117),Z1129,Z1129⟩,⟨Z2186,(R Z6839 u28 28),Z2186,Z2186⟩,Z3505⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z5356 u100 100) u112 112),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1296,Z6044,Z1296,Z1296⟩,⟨(R u121 Z2535 121),(R Z7253 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4405 u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z5573 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z6284 u77 77),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R u63 Z2833 63),(R Z7785 u116 116),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4788⟩⟩,⟨⟨⟨Z268,Z4976,Z268,Z268⟩,⟨(R u84 Z999 84),(R Z5699 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z6562 u28 28) u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨Z452,(R Z5253 u100 100),Z452,Z452⟩,⟨(R u71 Z1169 71),(R Z5853 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,Z6898,Z2253,Z2253⟩,Z3666⟩,⟨⟨Z589,Z5380,Z589,Z589⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z6100,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨(R Z2610 u116 116),(R Z7445 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4539 u117 117)⟩,⟨⟨Z783,(R Z5595 u100 100),Z783,Z783⟩,⟨(R Z1656 u94 94),Z6340,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2885,Z4821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4845 u100 100) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z828 1),(R Z5632 u112 112),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1729,Z6408,Z1729,Z1729⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 Z312 7),Z5015,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1049,(R Z5761 u112 112),Z1049,Z1049⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u112 112),Z6664,(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u112 112),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u112 112)⟩,Z3378⟩,⟨⟨Z482,(R Z5296 u112 112),Z482,Z482⟩,⟨(R u84 Z1213 84),Z5978,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7042,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4067⟩,⟨⟨Z657,Z5515,Z657,Z657⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6180,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2674,(R Z7593 u28 28),Z2674,Z2674⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4885 u112 112) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z882,(R (R Z5656 u100 100) u112 112),Z882,Z882⟩,⟨(R u107 (R u99 Z1805 99) 107),Z6460,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z361 71),(R Z5051 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5783 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2145,Z6744,Z2145,Z2145⟩,Z3443⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z5341,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u57 Z1244 57),Z6020,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R Z7128 u28 28),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,Z4263⟩,⟨⟨(R u7 Z713 7),Z5540,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 (R u27 Z1571 27) 63),(R Z6234 u77 77),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R u126 Z2813 126),(R Z7703 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4745⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4939,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z909,(R Z5684 u100 100),Z909,Z909⟩,⟨Z1895,(R Z6526 u116 116),Z1895,Z1895⟩,(R u126 Z3200 126)⟩,⟨⟨(R u1 Z402 1),(R Z5235 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1139 7),(R Z5833 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 (R u99 Z2217 99) 107),Z6884,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,Z3521⟩,⟨⟨Z576,(R Z5360 u100 100),Z576,Z576⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6054,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2548 121),(R Z7298 u77 77),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4415⟩,⟨⟨Z762,Z5578,Z762,Z762⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6300,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u63 Z2840 63),Z4793⟩⟩,⟨⟨⟨Z288,Z4983,Z288,Z288⟩,⟨(R u84 Z1007 84),(R Z5705 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1956,Z6570,Z1956,Z1956⟩,Z3320⟩,⟨⟨Z459,Z5260,Z459,Z459⟩,⟨(R u71 Z1175 71),(R Z5858 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2257,(R (R Z6922 u28 28) u77 77),Z2257,Z2257⟩,Z3793⟩,⟨⟨Z593,Z5395,Z593,Z593⟩,⟨(R u84 Z1431 84),Z6120,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2617,Z7457,Z2617,Z2617⟩,Z4571⟩,⟨⟨Z795,Z5602,Z795,Z795⟩,⟨(R u1 Z1677 1),Z6352,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z4826 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4832,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z806 u112 112),Z5611,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u65 Z1695 65),(R Z6362 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u104 Z2924 104)⟩,⟨⟨Z293,Z4988,Z293,Z293⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5732 u112 112),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1966 104),Z6592,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3325⟩,⟨⟨Z467,(R Z5273 u117 117),Z467,Z467⟩,⟨Z1197,(R Z5869 u117 117),Z1197,Z1197⟩,⟨Z2262,Z6937,Z2262,Z2262⟩,Z3825⟩,⟨⟨Z606,(R Z5401 u112 112),Z606,Z606⟩,⟨Z1436,Z6136,Z1436,Z1436⟩,⟨(R u99 Z2655 99),(R Z7510 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,(R Z4633 u117 117)⟩⟩,⟨⟨⟨Z35,Z4860,Z35,Z35⟩,⟨(R u65 Z847 65),Z5638,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1744,Z6420,Z1744,Z1744⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z320 71),Z5033,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5769 u112 112),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u57 Z2100 57),Z6692,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3388⟩,⟨⟨Z487,Z5304,Z487,Z487⟩,⟨Z1222,Z5988,Z1222,Z1222⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z7059 u77 77),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,Z4099⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5522 u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z6196 u28 28),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨(R Z2688 u20 20),(R Z7633 u28 28),(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z4703⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4892,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z894 84),(R Z5664 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1838,Z6492,Z1838,Z1838⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z366 71),Z5198,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1114,(R (R Z5819 u112 112) u117 117),Z1114,Z1114⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6762 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3472⟩,⟨⟨Z551,Z5347,Z551,Z551⟩,⟨(R u121 Z1268 121),Z6030,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z7191,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4299 u117 117)⟩,⟨⟨(R u7 Z722 7),Z5563,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6252 u77 77),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2825,(R Z7742 u28 28),Z2825,Z2825⟩,Z4771⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4949,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5690 u100 100) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z6538 u28 28),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z422 65),(R Z5243 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R Z5841 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6889,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,Z3547⟩,⟨⟨Z581,Z5370,Z581,Z581⟩,⟨(R Z1337 u94 94),(R Z6064 u28 28),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7352 u77 77),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4443 u112 112)⟩,⟨⟨Z773,(R Z5587 u100 100),Z773,Z773⟩,⟨Z1649,Z6316,Z1649,Z1649⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),Z4813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4836,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z810 u112 112),Z5615,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u65 Z1703 65),Z6386,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z297 u69 69),(R Z4996 u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5736 u112 112),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1993 7),Z6608,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3353⟩,⟨⟨Z473,Z5286,Z473,Z473⟩,⟨(R Z1204 u20 20),Z5962,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2284,(R Z6980 u116 116),Z2284,Z2284⟩,Z3995⟩,⟨⟨Z620,(R Z5412 u117 117),Z620,Z620⟩,⟨(R u84 Z1440 84),Z6156,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u99 Z2659 99),Z7531,(R u99 Z2659 99),(R u99 Z2659 99)⟩,(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R Z5643 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1757,Z6440,Z1757,Z1757⟩,(R u121 Z2964 121)⟩,⟨⟨Z334,(R (R Z5038 u112 112) u117 117),Z334,Z334⟩,⟨Z1076,Z5774,Z1076,Z1076⟩,⟨(R u121 Z2119 121),(R Z6704 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3415⟩,⟨⟨Z491,Z5310,Z491,Z491⟩,⟨(R u84 Z1226 84),Z5996,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u63 Z2404 63),Z7078,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z4115⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R Z5527 u100 100),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R u27 Z1554 27),Z6218,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2738,(R Z7651 u28 28),Z2738,Z2738⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4899 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z902 84),(R (R Z5668 u100 100) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1874,Z6502,Z1874,Z1874⟩,Z3120⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5206,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1126 u94 94),(R Z5824 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2177,(R Z6791 u116 116),Z2177,Z2177⟩,Z3500⟩,⟨⟨Z559,(R Z5352 u100 100),Z559,Z559⟩,⟨(R u121 Z1280 121),(R Z6038 u77 77),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2518 57),(R Z7217 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4371⟩,⟨⟨(R u71 Z739 71),(R (R Z5568 u112 112) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6264 u77 77),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2829,Z7772,Z2829,Z2829⟩,(R Z4777 u112 112)⟩⟩,⟨⟨⟨Z247,Z4971,Z247,Z247⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5695 u100 100),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1931,(R Z6556 u28 28),Z1931,Z1931⟩,(R u126 Z3301 126)⟩,⟨⟨Z440,(R Z5250 u100 100),Z440,Z440⟩,⟨(R u71 Z1163 71),(R (R Z5847 u112 112) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6893,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,Z3632⟩,⟨⟨Z586,Z5376,Z586,Z586⟩,⟨(R u27 Z1352 27),Z6090,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2605,Z7425,Z2605,Z2605⟩,Z4463⟩,⟨⟨Z778,(R Z5592 u100 100),Z778,Z778⟩,⟨(R Z1653 u94 94),Z6334,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R Z2876 u103 103) u127 127),Z4818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4842 u100 100) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z819 1),(R Z5628 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1723,(R Z6396 u116 116),Z1723,Z1723⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z304 7),(R Z5005 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1044,Z5745,Z1044,Z1044⟩,⟨(R (R u104 (R (R Z2078 u100 100) u103 103) 104) u112 112),(R Z6622 u116 116),(R (R u104 (R (R Z2078 u100 100) u103 103) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u103 103) 104) u112 112)⟩,Z3373⟩,⟨⟨Z479,(R Z5292 u112 112),Z479,Z479⟩,⟨(R u84 Z1209 84),Z5972,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2310,Z7001,Z2310,Z2310⟩,Z4041⟩,⟨⟨Z652,Z5511,Z652,Z652⟩,⟨Z1461,Z6168,Z1461,Z1461⟩,⟨Z2669,(R Z7588 u28 28),Z2669,Z2669⟩,(R Z4665 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z869,(R Z5648 u117 117),Z869,Z869⟩,⟨(R Z1761 u100 100),Z6450,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z339 7),Z5045,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,(R Z5779 u117 117),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z6713,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3427⟩,⟨⟨(R u107 Z523 107),(R Z5336 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1235,Z6014,Z1235,Z1235⟩,⟨(R u63 Z2417 63),Z7109,(R u63 Z2417 63),(R u63 Z2417 63)⟩,(R Z4227 u112 112)⟩,⟨⟨Z705,Z5534,Z705,Z705⟩,⟨(R u63 Z1562 63),(R Z6226 u116 116),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7659,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4738⟩⟩,⟨⟨⟨Z159,(R Z4930 u112 112),Z159,Z159⟩,⟨(R u84 Z906 84),(R Z5681 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1888,Z6520,Z1888,Z1888⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u1 Z395 1),(R Z5228 u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1132 7),Z5829,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2187 u110 110),(R Z6844 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3506⟩,⟨⟨Z573,(R Z5357 u100 100),Z573,Z573⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6046,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2541 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4407 u117 117)⟩,⟨⟨(R u71 Z751 71),Z5574,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z6288 u77 77) u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u63 Z2836 63),(R Z7792 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4789⟩⟩,⟨⟨⟨Z269,Z4977,Z269,Z269⟩,⟨(R u84 Z1001 84),(R Z5700 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R Z6564 u28 28) u116 116),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3317⟩,⟨⟨Z453,(R (R Z5254 u100 100) u117 117),Z453,Z453⟩,⟨(R u71 Z1171 71),Z5854,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,(R Z6899 u116 116),Z2254,Z2254⟩,Z3752⟩,⟨⟨Z590,(R Z5390 u112 112),Z590,Z590⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z6104,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨Z2611,(R Z7447 u28 28),Z2611,Z2611⟩,Z4543⟩,⟨⟨Z785,(R Z5596 u100 100),Z785,Z785⟩,⟨(R Z1658 u94 94),(R Z6342 u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z4822 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4846 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z830 1),(R Z5633 u112 112),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1734,(R Z6410 u28 28),Z1734,Z1734⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z313 7),Z5018,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1051,(R Z5764 u117 117),Z1051,Z1051⟩,⟨Z2083,(R Z6666 u116 116),Z2083,Z2083⟩,Z3382⟩,⟨⟨Z483,(R Z5299 u117 117),Z483,Z483⟩,⟨(R u84 Z1215 84),Z5980,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7043 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z4071⟩,⟨⟨Z663,Z5516,Z663,Z663⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6184,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2677,(R Z7594 u28 28),Z2677,Z2677⟩,Z4683⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4886 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z887 u20 20),(R Z5658 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103),Z6472,(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103),(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103)⟩,Z3071⟩,⟨⟨(R u71 Z362 71),(R Z5052 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1103,(R Z5784 u117 117),Z1103,Z1103⟩,⟨Z2151,(R Z6746 u116 116),Z2151,Z2151⟩,Z3445⟩,⟨⟨Z546,Z5342,Z546,Z546⟩,⟨(R u57 Z1245 57),(R Z6022 u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2461,(R Z7133 u28 28),Z2461,Z2461⟩,Z4271⟩,⟨⟨(R u7 Z714 7),(R Z5544 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 (R u27 Z1572 27) 63),(R Z6236 u77 77),(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R u126 Z2815 126),(R Z7733 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4940 u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z910,(R Z5685 u100 100),Z910,Z910⟩,⟨Z1897,(R Z6528 u116 116),Z1897,Z1897⟩,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z404 1),Z5237,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1141 7),Z5835,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z6885 u77 77),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,Z3522⟩,⟨⟨Z577,(R Z5361 u100 100),Z577,Z577⟩,⟨Z1317,Z6056,Z1317,Z1317⟩,⟨(R Z2556 u117 117),(R Z7303 u77 77),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4421 u100 100)⟩,⟨⟨Z764,Z5579,Z764,Z764⟩,⟨Z1637,Z6304,Z1637,Z1637⟩,(R u63 Z2842 63),Z4794⟩⟩,⟨⟨⟨Z289,(R Z4984 u112 112),Z289,Z289⟩,⟨(R u84 Z1008 84),(R Z5710 u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1957,Z6572,Z1957,Z1957⟩,Z3321⟩,⟨⟨Z460,(R Z5261 u112 112),Z460,Z460⟩,⟨Z1177,Z5860,Z1177,Z1177⟩,⟨Z2258,(R Z6923 u77 77),Z2258,Z2258⟩,Z3795⟩,⟨⟨Z594,(R Z5397 u112 112),Z594,Z594⟩,⟨Z1432,Z6126,Z1432,Z1432⟩,⟨Z2620,(R Z7459 u116 116),Z2620,Z2620⟩,Z4583⟩,⟨⟨Z796,Z5605,Z796,Z796⟩,⟨(R u1 Z1678 1),Z6354,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u104 Z2912 104),Z4827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34561 ok34561)
