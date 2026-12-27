import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s20717 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080969471201902603) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 864791188308705334) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614661) (lf 8191246156226359771144) (lf 114912455614661) (lf 114912455614661)) (lf 3383707)) (node (node (lf 614411) (lf 1035953267949748324) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 1026938369496236090) (lf 103915460010125) (lf 103915460010125)) (node (lf 1720468) (lf 6493947549655459119124) (lf 1720468) (lf 1720468)) (lf 3473729)) (node (node (lf 99516339626131) (lf 8855401009271242670104) (lf 99516339626131) (lf 99516339626131)) (node (lf 846777897163456660) (lf 1026930672914874440) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 15504023779) (lf 101165405241370) (lf 15504023779) (lf 15504023779)) (lf 1080947482513244184)) (node (node (lf 18143888236557) (lf 8855446047466539712540) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1117019159881777254) (lf 4765294659) (lf 4765294659)) (node (lf 1080995317645164718) (lf 1071965575314260038) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1116991672963498036))) (node (node (node (lf 1597579) (lf 1035937874786959432) (lf 1597579) (lf 1597579)) (node (lf 30239724199971) (lf 9150449851752004452406) (lf 30239724199971) (lf 30239724199971)) (node (lf 13960298692) (lf 6125012663782550487052) (lf 13960298692) (lf 13960298692)) (lf 3162391)) (node (node (lf 1187979) (lf 126452293746699) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 1035953265466703930) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553951382) (lf 828750302432985110) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375457)) (node (node (lf 84023517438318590189256710) (lf 9150666008041444212760) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288719513) (lf 1080973870188331080) (lf 106115288719513) (lf 106115288719513)) (node (lf 15369535652) (lf 7674638256163890004000) (lf 15369535652) (lf 15369535652)) (lf 85771235835932)) (node (node (lf 103914386137229) (lf 9150449846254446313516) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646789) (lf 666607517547266056) (lf 1646789) (lf 1646789)) (node (lf 679987) (lf 8781650087062056714310) (lf 679987) (lf 679987)) (lf 1026920779927552054))) (node (node (node (lf 13221568645) (lf 1080981567642140758) (lf 13221568645) (lf 13221568645)) (node (lf 11208532105) (lf 1116992771199811638) (lf 11208532105) (lf 11208532105)) (node (lf 16040730831) (lf 7453232280287582666764) (lf 16040730831) (lf 16040730831)) (lf 3277089)) (node (node (lf 3288473609) (lf 8855247886883911794712) (lf 3288473609) (lf 3288473609)) (node (lf 16174686381) (lf 963875879414054976) (lf 16174686381) (lf 16174686381)) (node (lf 794715) (lf 999900282413105174) (lf 794715) (lf 794715)) (lf 3424633)) (node (node (lf 48930482233367) (lf 864776894657544220) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953559221) (lf 1035951066443415642) (lf 12953559221) (lf 12953559221)) (node (lf 1108012517094375590) (lf 1071944679627096096) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 900814492534374444)) (node (node (lf 53328528777241) (lf 1080962874132086836) (lf 53328528777241) (lf 53328528777241)) (node (lf 113812943986883) (lf 828750301493461000) (lf 113812943986883) (lf 113812943986883)) (lf 7986667575) (lf 117656804573242))) (node (node (node (lf 1630343) (lf 8456454155) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 900825483422728250) (lf 11745452195) (lf 11745452195)) (node (lf 15101206673) (lf 8781541968785162420236) (lf 15101206673) (lf 15101206673)) (lf 3375413)) (node (node (lf 1812127763) (lf 7379562404179991855128) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 1008911878103760960) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 720660608680460314) (lf 1843297) (lf 1843297)) (lf 774702708119928856)) (node (node (lf 6789122479188201341064) (lf 864776898818342940) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581121) (lf 9150612004428334268512) (lf 1581121) (lf 1581121)) (node (lf 15235375275) (lf 999900283755282474) (lf 15235375275) (lf 15235375275)) (lf 864790093561856052)) (node (node (lf 1008894837687255184) (lf 1080962874132348980) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 48933703852103) (lf 7305676339897124077576) (lf 48933703852103) (lf 48933703852103)) (lf 2105533) (lf 136348770959418)))) (node (node (node (node (lf 286739) (lf 1116998270033264704) (lf 286739) (lf 286739)) (node (lf 55528894275589) (lf 1008906378532044854) (lf 55528894275589) (lf 55528894275589)) (node (lf 936859236700815496) (lf 1071931485487562760) (lf 936859236700815496) (lf 936859236700815496)) (lf 3260681)) (node (node (lf 1663115) (lf 1117018060974129252) (lf 1663115) (lf 1663115)) (node (lf 846773498580074636) (lf 117656200593466) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1761367) (lf 7305631310497920057364) (lf 1761367) (lf 1761367)) (lf 3162439)) (node (node (lf 99516339658901) (lf 1116976278525394968) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957927) (lf 8412724213885960978504) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892579) (lf 7674737332057157451802) (lf 1892579) (lf 1892579)) (lf 83571944439832)) (node (node (lf 2214830093) (lf 8855464061865049227292) (lf 2214830093) (lf 2214830093)) (node (lf 13356277955) (lf 5903588682303826657288) (lf 13356277955) (lf 13356277955)) (node (lf 62129856716849) (lf 999913478834339920) (lf 62129856716849) (lf 62129856716849)) (lf 100059450884107))) (node (node (node (lf 7158066364012550996100) (lf 1117002668079775816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 8412616117599299239990) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13960249484) (lf 7305604284502109274124) (lf 13960249484) (lf 13960249484)) (lf 3293463)) (node (node (lf 1433739) (lf 131950456062064) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 1080990361923141690) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 8191093041535610290198) (lf 66526963769431) (lf 66526963769431)) (lf 3424613)) (node (node (lf 118209782161559) (lf 7084360458003596869660) (lf 118209782161559) (lf 118209782161559)) (node (lf 136901614297241) (lf 1117010363385856086) (lf 136901614297241) (lf 136901614297241)) (node (lf 6912794663) (lf 909828290536620064) (lf 6912794663) (lf 6912794663)) (lf 1080949681804935196)) (node (node (lf 846763051944411276) (lf 8486529189186280128556) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1876165) (lf 6493929528659879837704) (lf 1876165) (lf 1876165)) (lf 2023603) (lf 1080963975187660854))) (node (node (node (lf 11074183301) (lf 117657073336406) (lf 11074183301) (lf 11074183301)) (node (lf 12416491657) (lf 8855446061760190873654) (lf 12416491657) (lf 12416491657)) (node (lf 14966972615) (lf 7305676342096147333132) (lf 14966972615) (lf 14966972615)) (lf 3260711)) (node (node (lf 9731940489) (lf 819738701105381400) (lf 9731940489) (lf 9731940489)) (node (lf 16174686353) (lf 9150548936441364922432) (lf 16174686353) (lf 16174686353)) (node (lf 53332690034775) (lf 7674737329858134196246) (lf 53332690034775) (lf 53332690034775)) (lf 3187075)) (node (node (lf 48929945329673) (lf 1026906483658801180) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058205) (lf 1035953265466703962) (lf 12685058205) (lf 12685058205)) (node (lf 8121016421) (lf 891813892429758502) (lf 8121016421) (lf 8121016421)) (lf 1008900883859898412)) (node (node (lf 87046201075363972919820312) (lf 8265006135112823734324) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 127008023060679) (lf 7674566185375712411656) (lf 127008023060679) (lf 127008023060679)) (lf 16577781975) (lf 9328869434))) (node (node (node (lf 9739988966106397196292) (lf 1026943869671735392) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 1026926274868150330) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178546321) (lf 1071933684510818316) (lf 132505178546321) (lf 132505178546321)) (lf 3522869)) (node (node (lf 14161191059) (lf 8486367048604578218008) (lf 14161191059) (lf 14161191059)) (node (lf 169328347856916) (lf 1026926276613275712) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332287299617) (lf 7305649328194964455450) (lf 53332287299617) (lf 53332287299617)) (lf 83566776221707)) (node (node (lf 828750302635278472) (lf 8855337961075482624028) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115557171361) (lf 1035951068054077536) (lf 106115557171361) (lf 106115557171361)) (node (lf 15168258218) (lf 101166881636400) (lf 15168258218) (lf 15168258218)) (lf 963869285364187188)) (node (node (lf 2617548835) (lf 8486511179185817124916) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 882806691161735176) (lf 48933166964745) (lf 48933166964745)) (lf 17249018097) (lf 900825487650652224)))) (node (node (node (node (lf 1138821) (lf 963880280480464968) (lf 1138821) (lf 1138821)) (node (lf 15369281699) (lf 1116992771199549494) (lf 15369281699) (lf 15369281699)) (node (lf 1486230763019452426) (lf 5682272791614206427148) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 3244301)) (node (node (lf 10537279629) (lf 125352782102539) (lf 10537279629) (lf 10537279629)) (node (lf 401455) (lf 131948912263226) (lf 401455) (lf 401455)) (node (lf 47834326425623) (lf 101165002588180) (lf 47834326425623) (lf 47834326425623)) (lf 3195211)) (node (node (lf 99516339626117) (lf 9150593950447406153752) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 8486529204579442917448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1859747) (lf 8191291202118238208026) (lf 1859747) (lf 1859747)) (lf 810733704162213916)) (node (node (lf 88521223397517) (lf 9150620974244193681436) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 7305541231908302716936) (lf 15235342531) (lf 15235342531)) (node (lf 141303419117745) (lf 7674737355146901635140) (lf 141303419117745) (lf 141303419117745)) (lf 864791193341919286))) (node (node (node (lf 4630585349) (lf 1008923973335646294) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 900819989488533558) (lf 15503515811) (lf 15503515811)) (node (lf 6375989323) (lf 8191048000041778364428) (lf 6375989323) (lf 6375989323)) (lf 3195163)) (node (node (lf 1695919) (lf 136348771008632) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126800) (lf 131949851967546) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882073) (lf 765694405930991638) (lf 66526426882073) (lf 66526426882073)) (lf 3482023)) (node (node (lf 7896026202252887867526) (lf 810733703289798684) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622837) (lf 9150593984532266614870) (lf 16711622837) (lf 16711622837)) (node (lf 127008828350631) (lf 7305793446681575456800) (lf 127008828350631) (lf 127008828350631)) (lf 85770362912779)) (node (node (lf 270367) (lf 1080958477025542188) (lf 270367) (lf 270367)) (node (lf 1630279) (lf 8191029983444245594120) (lf 1630279) (lf 1630279)) (lf 135255098540210) (lf 1116992772475125814))) (node (node (node (lf 1105927) (lf 126450683035659) (lf 1105927) (lf 1105927)) (node (lf 96768164659336) (lf 8855464076158700388406) (lf 96768164659336) (lf 96768164659336)) (node (lf 12396716465226540187664) (lf 792710506137124876) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3375405)) (node (node (lf 10805715081) (lf 864774695634288664) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 1035933474257322048) (lf 3691421747) (lf 3691421747)) (node (lf 69825364418639) (lf 936831191771381782) (lf 69825364418639) (lf 69825364418639)) (lf 3383707)) (node (node (lf 10330573015638421438472) (lf 85770363158556) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 8523358267) (lf 1080990361923141722) (lf 8523358267) (lf 8523358267)) (node (lf 8121016393) (lf 7305793449980110340134) (lf 8121016393) (lf 8121016393)) (lf 1116987274648551468)) (node (node (lf 106113677893785) (lf 8265042163909842763828) (lf 106113677893785) (lf 106113677893785)) (node (lf 8486466154191170060422) (lf 7305649318299359805448) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2039929) (lf 125353654517818))) (node (node (node (lf 13490004101) (lf 1080987065200279648) (lf 13490004101) (lf 13490004101)) (node (lf 1351106279510458380) (lf 109957203165242) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5839151171) (lf 6051207677487115059220) (lf 5839151171) (lf 5839151171)) (lf 3473723)) (node (node (lf 12013756563) (lf 7896107267041817853976) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 9150666030031676768320) (lf 99517816152213) (lf 99517816152213)) (node (lf 141302345490593) (lf 7305676349792728727578) (lf 141302345490593) (lf 141302345490593)) (lf 963853892201398296)) (node (node (lf 85231410240267290920763402) (lf 8855401011470265925660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197695649) (lf 8855473108646722584676) (lf 141300197695649) (lf 141300197695649)) (node (lf 13503521126143398363182) (lf 1071953475720118320) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1008905281906409524)) (node (node (lf 11208532131) (lf 8486529193584326639668) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 101164197281800) (lf 44535120437257) (lf 44535120437257)) (lf 17248952513) (lf 105559156588555)))) (node (node (node (node (lf 1204359) (lf 1026930675263766600) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 8265006136212335362102) (lf 12148056197) (lf 12148056197)) (node (lf 14027415749) (lf 675616915825278988) (lf 14027415749) (lf 14027415749)) (lf 3293455)) (node (node (lf 253969) (lf 1117019160485757030) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 1035951066443415610) (lf 7449468967) (lf 7449468967)) (node (lf 103367511405016791359471638) (lf 6051225692985136201750) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3490135)) (node (node (lf 6641530511650192507012) (lf 9150611964845915668504) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639157) (lf 8855473093253559795784) (lf 12416639157) (lf 12416639157)) (node (lf 1603336999258325028) (lf 747685504979615776) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 85771235573788)) (node (node (lf 103914386186381) (lf 1116978477951549468) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490495683) (lf 5903624711100845686792) (lf 13490495683) (lf 13490495683)) (node (lf 1153054011731607728) (lf 909835982286176326) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 100064886997046))) (node (node (node (lf 4630683653) (lf 1035945571099918422) (lf 4630683653) (lf 4630683653)) (node (lf 127005875298467) (lf 1008906378532306998) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 720652912099065868) (lf 7449862223) (lf 7449862223)) (lf 3391773)) (node (node (lf 2214731789) (lf 8855139800492854706200) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 8486403099391829803072) (lf 16174686383) (lf 16174686383)) (node (lf 66526426767385) (lf 882806692101259286) (lf 66526426767385) (lf 66526426767385)) (lf 3539315)) (node (node (lf 18143619768341) (lf 819740900128636956) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622809) (lf 1035945570495938646) (lf 16711622809) (lf 16711622809)) (node (lf 135805189808295) (lf 8191246169420499304480) (lf 135805189808295) (lf 135805189808295)) (lf 819749699509993516)) (node (node (lf 6375596055) (lf 8855256909476329340980) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 7305604282303086018568) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121147479) (lf 105557411708939))) (node (node (node (lf 581639) (lf 136348502523994) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1035927978309894198) (lf 1400875) (lf 1400875)) (node (lf 15101206729) (lf 7305793435686459179020) (lf 15101206729) (lf 15101206729)) (lf 3178801)) (node (node (lf 14027071633) (lf 1035911484024504344) (lf 14027071633) (lf 14027071633)) (node (lf 12282405043) (lf 8412724209487914467392) (lf 12282405043) (lf 12282405043)) (node (lf 15034212566) (lf 6272613645666841002010) (lf 15034212566) (lf 15034212566)) (lf 94567060045835)) (node (node (lf 88520954929289) (lf 8412580074508629049372) (lf 88520954929289) (lf 88520954929289)) (node (lf 8523309111) (lf 131949851967578) (lf 8523309111) (lf 8523309111)) (node (lf 8121098313) (lf 8781650069469870669862) (lf 8121098313) (lf 8121098313)) (lf 819754097288069172)) (node (node (lf 123705863905425) (lf 8855401024664405458996) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535120453701) (lf 828753600028393480) (lf 44535120453701) (lf 44535120453701)) (lf 140754200477880) (lf 131948912001035))) (node (node (node (lf 1138699) (lf 123154363039840) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 1080973869248479290) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430134467) (lf 675621313871790100) (lf 14430134467) (lf 14430134467)) (lf 3350935)) (node (node (lf 29139004465171) (lf 900803496814116888) (lf 29139004465171) (lf 29139004465171)) (node (lf 846777897163571364) (lf 8412679177889687191624) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 140752589668512) (lf 792718202718519322) (lf 140752589668512) (lf 140752589668512)) (lf 1008889888743620632)) (node (node (lf 85772310036618) (lf 1116978477548650524) (lf 85772310036618) (lf 85772310036618)) (node (lf 1153027620096901280) (lf 1080989263351119972) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 132507192058063) (lf 1071964475802632260) (lf 132507192058063) (lf 132507192058063)) (lf 1080962874132037643)) (node (node (lf 11476983971) (lf 1035926878798266420) (lf 11476983971) (lf 11476983971)) (node (lf 5973352521) (lf 882780299661443080) (lf 5973352521) (lf 5973352521)) (lf 3195139) (lf 1035933476472012864))))) (node (node (node (node (node (lf 286725) (lf 1080969473014235200) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 900819985864540214) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455598217) (lf 909801897425715208) (lf 114912455598217) (lf 114912455598217)) (lf 3178761)) (node (node (lf 1155211) (lf 1080989263955099748) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 1035945568885194810) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14094467220) (lf 6051252713483388846100) (lf 14094467220) (lf 14094467220)) (lf 3522881)) (node (node (lf 10537312403) (lf 9150548914451132366872) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 1080973869248626760) (lf 1499191) (lf 1499191)) (node (lf 1876195) (lf 999900282681540634) (lf 1876195) (lf 1876195)) (lf 1080947482781679640)) (node (node (lf 15944730714125) (lf 9150593952646429409308) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 1117024657439916144) (lf 5033730115) (lf 5033730115)) (node (lf 1974385) (lf 936859785516154954) (lf 1974385) (lf 1974385)) (lf 98965107228724))) (node (node (node (lf 1335443) (lf 1080973870792310856) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 864791192469504054) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114362766885004) (lf 6272586616372495335436) (lf 114362766885004) (lf 114362766885004)) (lf 3211543)) (node (node (lf 1187975) (lf 126453166358630) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 1080989262411497530) (lf 11745452199) (lf 11745452199)) (node (lf 1108003719927611542) (lf 7305631311597431685142) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490145)) (node (node (lf 84023517546408279781031942) (lf 1080947481909264408) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184567) (lf 1117002667207360584) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892455) (lf 792721501253402656) (lf 1892455) (lf 1892455)) (lf 1008892087766876188)) (node (node (lf 720662262378037388) (lf 8855401020266358947884) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369576645) (lf 8191020976244990836744) (lf 15369576645) (lf 15369576645)) (node (lf 1666396739890462770) (lf 999913472794493008) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1035927978913873974))) (node (node (node (lf 10000375941) (lf 1117010364392734806) (lf 10000375941) (lf 10000375941)) (node (lf 11879637129) (lf 100064014581814) (lf 11879637129) (lf 11879637129)) (node (lf 13893198023) (lf 747674509863337996) (lf 13893198023) (lf 13893198023)) (lf 3195173)) (node (node (lf 3288604689) (lf 819738698957897752) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 8412679173491640680512) (lf 132504104607917) (lf 132504104607917)) (node (lf 745501) (lf 7305793441184017317910) (lf 745501) (lf 745501)) (lf 3449251)) (node (node (lf 48929945346057) (lf 900805692213379100) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559213) (lf 1080987063388209242) (lf 12953559213) (lf 12953559213)) (node (lf 1108016365720617126) (lf 765702102512386084) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 963864887586111532)) (node (node (lf 53330676293661) (lf 1116991671687921716) (lf 53330676293661) (lf 53330676293661)) (node (lf 118210990497987) (lf 7231844327605877866504) (lf 118210990497987) (lf 118210990497987)) (lf 16712130791) (lf 117653516009483))) (node (node (node (lf 1122313) (lf 9329164378) (lf 1122313) (lf 1122313)) (node (lf 783720904639398026) (lf 963875879145439290) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16174948497) (lf 909804096448970764) (lf 16174948497) (lf 16174948497)) (lf 3391797)) (node (node (lf 10134659219) (lf 864774697379168280) (lf 10134659219) (lf 10134659219)) (node (lf 819754100241744018) (lf 8486529200181396406336) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332690018385) (lf 6272631660065350516762) (lf 53332690018385) (lf 53332690018385)) (lf 810731505138958360)) (node (node (lf 720660063086346376) (lf 900805693421453340) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362477601) (lf 1026943868799320160) (lf 4362477601) (lf 4362477601)) (node (lf 15973761226) (lf 891806190613872682) (lf 15973761226) (lf 15973761226)) (lf 864790088797028363)) (node (node (lf 1008911880453062808) (lf 1116991671688183860) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 5436416071) (lf 765686709349597192) (lf 5436416071) (lf 5436416071)) (lf 2097340) (lf 9060728890)))) (node (node (node (node (lf 548899) (lf 105562176995392) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 1026920777309962294) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 110514207752328) (lf 5682263784414951669772) (lf 110514207752328) (lf 110514207752328)) (lf 3293449)) (node (node (lf 80999653353768227677749252) (lf 1117018059967332363) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 123151745499194) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 720657310145576980) (lf 52232775721031) (lf 52232775721031)) (lf 3227975)) (node (node (lf 10537345173) (lf 83571340165144) (lf 10537345173) (lf 10537345173)) (node (lf 828762948696850582) (lf 8855446071655795523656) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15504007363) (lf 891797394520850458) (lf 15504007363) (lf 15504007363)) (lf 83572212875288)) (node (node (lf 1946329101) (lf 9150611967044938924060) (lf 1946329101) (lf 1946329101)) (node (lf 13624713411) (lf 6051162634893771505672) (lf 13624713411) (lf 13624713411)) (node (lf 7583965233) (lf 122058139484248) (lf 7583965233) (lf 7583965233)) (lf 100064886734902))) (node (node (node (lf 872488965) (lf 109960223506504) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 8486403093894271664182) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 7453178237092054122508) (lf 5436465223) (lf 5436465223)) (lf 3326231)) (node (node (lf 1695883) (lf 131949851967499) (lf 1695883) (lf 1695883)) (node (lf 35737416622125) (lf 1117019159478976570) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287348761) (lf 7305658333195195957270) (lf 53332287348761) (lf 53332287348761)) (lf 3539301)) (node (node (lf 118209782145171) (lf 810733700873879580) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526453) (lf 117656200626262) (lf 12953526453) (lf 12953526453)) (node (lf 61029808136231) (lf 936849888300892192) (lf 61029808136231) (lf 61029808136231)) (lf 1116978478555529244)) (node (node (lf 846764701413179532) (lf 1026915281496997932) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1613957) (lf 828744803935240200) (lf 1613957) (lf 1613957)) (lf 1859795) (lf 1080963973643681803))) (node (node (node (lf 13221666949) (lf 123154631229530) (lf 13221666949) (lf 13221666949)) (node (lf 12416589961) (lf 9150593966940080570422) (lf 12416589961) (lf 12416589961)) (node (lf 16040714439) (lf 765688908372852748) (lf 16040714439) (lf 16040714439)) (lf 3309863)) (node (node (lf 10805715085) (lf 8264961083723387158552) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607889) (lf 963875881829974080) (lf 132504104607889) (lf 132504104607889)) (node (lf 69825498701915) (lf 891795195497594902) (lf 69825498701915) (lf 69825498701915)) (lf 3219847)) (node (node (lf 48930482233353) (lf 1035913683047759900) (lf 48930482233353) (lf 48930482233353)) (node (lf 12684992669) (lf 1080989262411497562) (lf 12684992669) (lf 12684992669)) (node (lf 6913040457) (lf 101166210547750) (lf 6913040457) (lf 6913040457)) (lf 1026915279751708683)) (node (node (lf 87046201075363972919820304) (lf 8486367063997741006900) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127008023044291) (lf 720650713075810312) (lf 127008023044291) (lf 127008023044291)) (lf 16577781943) (lf 123154631229498))) (node (node (node (lf 9740205138888510980100) (lf 1035951068658057312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 1035933474257109050) (lf 24741897609229) (lf 24741897609229)) (node (lf 8855446076609906933904) (lf 8781650055176219508748) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3359035)) (node (node (lf 10403111059) (lf 8855301930079440338968) (lf 10403111059) (lf 10403111059)) (node (lf 169328347742228) (lf 8855473088855513284672) (lf 169328347742228) (lf 169328347742228)) (node (lf 12986944728738332016672) (lf 7305658335394219212826) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 83572212318232)) (node (node (lf 828750302635262088) (lf 9150485866255372320796) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115557105825) (lf 9150666047623862812768) (lf 106115557105825) (lf 106115557105825)) (node (lf 130857051963562) (lf 891809489148756016) (lf 130857051963562) (lf 130857051963562)) (lf 98965106933812)) (node (node (lf 2886000675) (lf 8855446060660679245876) (lf 2886000675) (lf 2886000675)) (node (lf 4899528713) (lf 891813890416492552) (lf 4899528713) (lf 4899528713)) (lf 17249018081) (lf 963875882433953856)))) (node (node (node (node (lf 1204357) (lf 109960491647048) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 7379562420672666271798) (lf 12148121765) (lf 12148121765)) (node (lf 1695947) (lf 828744804203675660) (lf 1695947) (lf 1695947)) (lf 3162383)) (node (node (lf 11610988677) (lf 125353654730852) (lf 11610988677) (lf 11610988677)) (node (lf 3154468903) (lf 136347495645242) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 891794095985967124) (lf 52232641372183) (lf 52232641372183)) (lf 3178833)) (node (node (lf 10537312389) (lf 1008889887871205400) (lf 10537312389) (lf 10537312389)) (node (lf 1107986675685179542) (lf 8855464086054305038408) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1876069) (lf 999883785980543002) (lf 1876069) (lf 1876069)) (lf 819740903148535836)) (node (node (lf 103914654638235) (lf 1035913684658733084) (lf 103914654638235) (lf 103914654638235)) (node (lf 8338874188302428700867) (lf 7453115184498247565320) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140753663541456) (lf 891820484265033796) (lf 140753663541456) (lf 140753663541456)) (lf 900819990092513334))) (node (node (node (lf 1409392645) (lf 1008923973604081750) (lf 1409392645) (lf 1409392645)) (node (lf 12282355879) (lf 8412679167994082541622) (lf 12282355879) (lf 12282355879)) (node (lf 7449731147) (lf 8781343810401557757964) (lf 7449731147) (lf 7449731147)) (lf 3244315)) (node (node (lf 927837190414745734) (lf 702645108646051864) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11216124835161333678096) (lf 136347898544186) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769417) (lf 8191120063133374562326) (lf 66526963769417) (lf 66526963769417)) (lf 3359091)) (node (node (lf 963870386017198214) (lf 819740897981153308) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953526425) (lf 8486529212276024311894) (lf 12953526425) (lf 12953526425)) (node (lf 135805726941383) (lf 7453376406470775062560) (lf 135805726941383) (lf 135805726941383)) (lf 85771236130844)) (node (node (lf 2080595991) (lf 1116987274044571692) (lf 2080595991) (lf 2080595991)) (node (lf 47833655337027) (lf 5903651732698609958920) (lf 47833655337027) (lf 47833655337027)) (lf 2023543) (lf 100064618856502))) (node (node (node (lf 73735) (lf 126453166162010) (lf 73735) (lf 73735)) (node (lf 101166211170440) (lf 9150611981338590085174) (lf 101166211170440) (lf 101166211170440)) (node (lf 15101206735) (lf 8191147079233580695564) (lf 15101206735) (lf 15101206735)) (lf 3391789)) (node (node (lf 11879456905) (lf 900803493190123544) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 1080969471202115648) (lf 3959857203) (lf 3959857203)) (node (lf 105784551419033653416149022) (lf 999881586957287446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408255)) (node (node (lf 88520954929301) (lf 7379562406379015110684) (lf 88520954929301) (lf 88520954929301)) (node (lf 8523358263) (lf 1117019159478976602) (lf 8523358263) (lf 8523358263)) (node (lf 8121098341) (lf 891803991590617126) (lf 8121098341) (lf 8121098341)) (lf 1116987273641295883)) (node (node (lf 123705863938201) (lf 8412616116499787612212) (lf 123705863938201) (lf 123705863938201)) (node (lf 8486466157489772093574) (lf 7453223270889304653832) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 206716307161176) (lf 126450682773511))) (node (node (node (lf 13490069641) (lf 1117015861950873696) (lf 13490069641) (lf 13490069641)) (node (lf 1351104630041640972) (lf 1008916274136809530) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1761491) (lf 6272568606372032331796) (lf 1761491) (lf 1761491)) (lf 3162431)) (node (node (lf 14161240211) (lf 8265042148516679974936) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 1080969472141819968) (lf 103916265447573) (lf 103916265447573)) (node (lf 141302345375905) (lf 7674611231267590848538) (lf 141302345375905) (lf 141302345375905)) (lf 83571944144920)) (node (node (lf 85232590831888008332066826) (lf 1026906483659063324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197630113) (lf 9150621013826612281444) (lf 141300197630113) (lf 141300197630113)) (node (lf 16175194343) (lf 891820490707484740) (lf 16175194343) (lf 16175194343)) (lf 1026919677798285323)) (node (node (lf 11476967587) (lf 8855464075059188760628) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 999900281473581064) (lf 5973286981) (lf 5973286981)) (lf 17248821441) (lf 1008911876090232843)))) (node (node (node (node (lf 1335431) (lf 1026930675532202056) (lf 1335431) (lf 1335431)) (node (lf 15369412773) (lf 8412580088802280210486) (lf 15369412773) (lf 15369412773)) (node (lf 14027415693) (lf 8781325796003048243212) (lf 14027415693) (lf 14027415693)) (lf 3178773)) (node (node (lf 385035) (lf 1117019159478976523) (lf 385035) (lf 385035)) (node (lf 909359) (lf 1080987063388209210) (lf 909359) (lf 909359)) (node (lf 122609976631495) (lf 7305604289999667413014) (lf 122609976631495) (lf 122609976631495)) (lf 3391835)) (node (node (lf 1237015) (lf 1026904286380720152) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 9150620998433449492552) (lf 101717107974297) (lf 101717107974297)) (node (lf 15369781444) (lf 8191102054232423186464) (lf 15369781444) (lf 15369781444)) (lf 864776894657298443)) (node (node (lf 88521223348365) (lf 8855256905078282829868) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 828743704423596040) (lf 1614019) (lf 1614019)) (node (lf 140753663295664) (lf 936857580050448454) (lf 140753663295664) (lf 140753663295664)) (lf 1008906381418037302))) (node (node (node (lf 9463472261) (lf 1035945568885194763) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1026920777310224438) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448523) (lf 738667310608580620) (lf 14027448523) (lf 14027448523)) (lf 3178785)) (node (node (lf 3288473613) (lf 9150287705672744402968) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 8855337980866691924032) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087579) (lf 891813891356016662) (lf 6376087579) (lf 6376087579)) (lf 3252619)) (node (node (lf 13745439023113) (lf 8264961085922410414108) (lf 13745439023113) (lf 13745439023113)) (node (lf 9150449853405433594008) (lf 1080981566769725526) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1108016365720846534) (lf 909815091565248544) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 94561892663307)) (node (node (lf 778271) (lf 864790088797077556) (lf 778271) (lf 778271)) (node (lf 98531217785703672605851654) (lf 7674539163777948139528) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121147447) (lf 105562444922938))) (node (node (node (lf 1122439) (lf 136347495645195) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 9150666024534118629430) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16174948553) (lf 7453376395475658784780) (lf 16174948553) (lf 16174948553)) (lf 3211569)) (node (node (lf 14027202705) (lf 1080947480969297944) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 8486511185782886891584) (lf 12148170915) (lf 12148170915)) (node (lf 15034212558) (lf 6493974574551758274586) (lf 15034212558) (lf 15034212558)) (lf 702645113813434392)) (node (node (lf 88520954912905) (lf 8486367050803601473564) (lf 88520954912905) (lf 88520954912905)) (node (lf 11732417493144888000542) (lf 136347898544218) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 16040878283) (lf 792726998811541546) (lf 16040878283) (lf 16040878283)) (lf 819754091852234763)) (node (node (lf 123708011454617) (lf 1008905279020679220) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933166964805) (lf 7305658325498614562824) (lf 48933166964805) (lf 48933166964805)) (lf 140754200477880) (lf 131950724382778))) (node (node (node (lf 106507) (lf 123153758814219) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 1117002666804314170) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 8191029990041315360788) (lf 14430134419) (lf 14430134419)) (lf 3375425)) (node (node (lf 29139004497941) (lf 8265105198911463276568) (lf 29139004497941) (lf 29139004497941)) (node (lf 846777897163571348) (lf 8855401035659521736776) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1153045214564843680) (lf 8191147086930162090010) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 1026904286984699928)) (node (node (lf 10403070090) (lf 85770363420700) (lf 10403070090) (lf 10403070090)) (node (lf 1153027620096835744) (lf 1117018060370149476) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 132507192058031) (lf 936857586492899398) (lf 132507192058031) (lf 132507192058031)) (lf 1080962875944468532)) (node (node (lf 12013854883) (lf 9150666023434607001652) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 7453376393276635529224) (lf 48933703852041) (lf 48933703852041)) (lf 3227907) (lf 1035933474257109003))))) (node (node (node (node (node (lf 548869) (lf 1116998269764829248) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 963870381587251254) (lf 1351717) (lf 1351717)) (node (lf 114362699792580) (lf 936823495189987336) (lf 114362699792580) (lf 114362699792580)) (lf 3211529)) (node (node (lf 1269899) (lf 1080989262411497483) (lf 1269899) (lf 1269899)) (node (lf 846773498580123788) (lf 1080981565829988410) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14094467220) (lf 6272613642368306118676) (lf 14094467220) (lf 14094467220)) (lf 3547567)) (node (node (lf 12147925139) (lf 1026904284635807768) (lf 12147925139) (lf 12147925139)) (node (lf 30239992635415) (lf 1117002666804461640) (lf 30239992635415) (lf 30239992635415)) (node (lf 15369789635) (lf 7305793443383040573466) (lf 15369789635) (lf 15369789635)) (lf 1116976279532273688)) (node (node (lf 18143888187405) (lf 1008892086894460956) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 5534653800828964536328) (lf 5033746499) (lf 5033746499)) (node (lf 7584211025) (lf 111063023157322) (lf 7584211025) (lf 7584211025)) (lf 98964502642699))) (node (node (node (lf 1597587) (lf 1080973871060746312) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 900819987072614454) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13960298636) (lf 6493947545257412608012) (lf 13960298636) (lf 13960298636)) (lf 3227927)) (node (node (lf 1433745) (lf 1117024658043895920) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 1117018059967332410) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553853078) (lf 720658409657204758) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3514795)) (node (node (lf 100615582834835) (lf 1116976278928293912) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 1026938369496268886) (lf 12416639129) (lf 12416639129)) (node (lf 7449927751) (lf 8781442900588476366880) (lf 7449927751) (lf 7449927751)) (lf 1026906486276390940)) (node (node (lf 846764701413228692) (lf 1080958476085837868) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15369576645) (lf 5903633718300100444168) (lf 15369576645) (lf 15369576645)) (node (lf 2023651) (lf 1071971067906162768) (lf 2023651) (lf 2023651)) (lf 1035927976698888203))) (node (node (node (lf 11074117765) (lf 117656804900950) (lf 11074117765) (lf 11074117765)) (node (lf 12416508041) (lf 8412724203990356328502) (lf 12416508041) (lf 12416508041)) (node (lf 14966972619) (lf 8191102043237306908684) (lf 14966972619) (lf 14966972619)) (lf 3227941)) (node (node (lf 5436088337) (lf 7084369463003828371480) (lf 5436088337) (lf 5436088337)) (node (lf 12953460881) (lf 8486466149786613104704) (lf 12953460881) (lf 12953460881)) (node (lf 794653) (lf 882787996242837526) (lf 794653) (lf 794653)) (lf 3506553)) (node (node (lf 18143619751945) (lf 85767947239452) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559197) (lf 1117015860944044122) (lf 12953559197) (lf 12953559197)) (node (lf 9076870067985174806694) (lf 792723700276658212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 94564040146955)) (node (node (lf 53330676293657) (lf 98964502691892) (lf 53330676293657) (lf 53330676293657)) (node (lf 127007083520195) (lf 7305631303900850290696) (lf 127007083520195) (lf 127007083520195)) (lf 16712130775) (lf 117657073008698))) (node (node (node (lf 40133852209157) (lf 1026943869403299936) (lf 40133852209157) (lf 40133852209157)) (node (lf 1417261) (lf 105559156588602) (lf 1417261) (lf 1417261)) (node (lf 132506252353737) (lf 8191264172823892541452) (lf 132506252353737) (lf 132506252353737)) (lf 3424565)) (node (node (lf 10403094675) (lf 8265006119719660945432) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 8855464081656258527296) (lf 1482805) (lf 1482805)) (node (lf 53332690018337) (lf 6493992588950267789338) (lf 53332690018337) (lf 53332690018337)) (lf 819738704125280280)) (node (node (lf 828750302635278484) (lf 8265042150715703230492) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 175926222913568) (lf 8855473106447699329120) (lf 175926222913568) (lf 175926222913568)) (node (lf 15973761194) (lf 891813893100847152) (lf 15973761194) (lf 15973761194)) (lf 900818890580885556)) (node (node (lf 1008911880453062800) (lf 98964502954036) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535120453641) (lf 7305703361494888349704) (lf 44535120453641) (lf 44535120453641)) (lf 8523735135) (lf 8456192011)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105561572507659) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 1035927976698921014) (lf 11611185315) (lf 11611185315)) (node (lf 114362699792520) (lf 6051198665889813790732) (lf 114362699792520) (lf 114362699792520)) (lf 3178765)) (node (node (lf 9887580933094851559428) (lf 1117018061242564708) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719403) (lf 125351037190202) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 765693306419363860) (lf 52232775720983) (lf 52232775720983)) (lf 3260743)) (node (node (lf 10268876933) (lf 8412724187497681911832) (lf 10268876933) (lf 10268876933)) (node (lf 1107986675685277862) (lf 9150593976835685220424) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15504007331) (lf 909811793030365210) (lf 15504007331) (lf 15504007331)) (lf 774704907143184412)) (node (node (lf 10477894764999764770828) (lf 1026906485403975708) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13624729795) (lf 6272523563778688778248) (lf 13624729795) (lf 13624729795)) (node (lf 141303419363537) (lf 130854232637528) (lf 141303419363537) (lf 141303419363537)) (lf 864791193073483830))) (node (node (node (lf 1409359877) (lf 117656804606038) (lf 1409359877) (lf 1409359877)) (node (lf 11745419427) (lf 8855337975369133785142) (lf 11745419427) (lf 11745419427)) (node (lf 7449747535) (lf 7674539165976971395084) (lf 7449747535) (lf 7449747535)) (lf 3408153)) (node (node (lf 1433735) (lf 131950724497520) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 126452293746746) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882121) (lf 747680007421476886) (lf 66526426882121) (lf 66526426882121)) (lf 3285391)) (node (node (lf 819738705199775878) (lf 8264952078723155656732) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115288703129) (lf 8412724221582542372950) (lf 106115288703129) (lf 106115288703129)) (node (lf 131407143526599) (lf 101165807894560) (lf 131407143526599) (lf 131407143526599)) (lf 1116978477548142603)) (node (node (lf 2214846491) (lf 8855473077860397006892) (lf 2214846491) (lf 2214846491)) (node (lf 15369543813) (lf 7305586267904576503816) (lf 15369543813) (lf 15369543813)) (lf 1859763) (lf 1080963975456096310))) (node (node (node (lf 13221798021) (lf 125351037190155) (lf 13221798021) (lf 13221798021)) (node (lf 828759099600830600) (lf 1008906380545622070) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040845519) (lf 8191120057635816423436) (lf 16040845519) (lf 16040845519)) (lf 3326247)) (node (node (lf 11879456909) (lf 8486322012608304431128) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 1008911876090445888) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 69825498701911) (lf 8191246163922941165590) (lf 69825498701911) (lf 69825498701911)) (lf 3416479)) (node (node (lf 10330573015638421454868) (lf 1080949679992553500) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 864795044384964764) (lf 1117018059967332442) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8121098343) (lf 999900283486847014) (lf 8121098343) (lf 8121098343)) (lf 1080958476085461003)) (node (node (lf 87046201075363972919787536) (lf 8855301945472603127860) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7896134315035445444742) (lf 8191075019440519381000) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16577650871) (lf 125351036928007))) (node (node (node (lf 9731907717) (lf 1035951066443415563) (lf 9731907717) (lf 9731907717)) (node (lf 26941055082509) (lf 1080969471201902650) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 5682272796012252938260) (lf 1728595) (lf 1728595)) (lf 3391803)) (node (node (lf 12013723795) (lf 9150449835259330035736) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 9150620994035402981440) (lf 101716973740181) (lf 101716973740181)) (node (lf 141302345490641) (lf 747682206444732442) (lf 141302345490641) (lf 141302345490641)) (lf 864774700399067160)) (node (node (lf 1269787) (lf 900805695837372444) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 1080987064327864416) (lf 106115288670369) (lf 106115288670369)) (node (lf 1957999) (lf 936845485422542896) (lf 1957999) (lf 1957999)) (lf 98962086723595)) (node (node (lf 3422871587) (lf 9150593965840568942644) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852101) (lf 909828288926007304) (lf 48933703852101) (lf 48933703852101)) (lf 17249018049) (lf 963875879145439243)))) (node (node (node (node (lf 1597573) (lf 1008916276754251848) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 7896071254737473241142) (lf 11611185285) (lf 11611185285)) (node (lf 1663171) (lf 7305586270103599759372) (lf 1663171) (lf 1663171)) (lf 3244303)) (node (node (lf 11611119757) (lf 1080990363466727526) (lf 11611119757) (lf 11611119757)) (node (lf 385067) (lf 8456454202) (lf 385067) (lf 385067)) (node (lf 103367511432038939215151174) (lf 8191246162823429537812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3359063)) (node (node (lf 12147990677) (lf 8486529178191163850776) (lf 12147990677) (lf 12147990677)) (node (lf 1107986125593821334) (lf 9150611991234194735176) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6778806309) (lf 1071941381092212762) (lf 6778806309) (lf 6778806309)) (lf 819740903416971292)) (node (node (lf 86322065875085) (lf 9150666010240467468316) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 630578720528236552) (lf 1613893) (lf 1613893)) (node (lf 140753663541424) (lf 8781541999571487998020) (lf 140753663541424) (lf 140753663541424)) (lf 963870384875814966))) (node (node (node (lf 2483134469) (lf 1026938371845161046) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 8855401025763917086774) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 6272613637970259607564) (lf 6375989319) (lf 6375989319)) (lf 3277083)) (node (node (lf 1187857) (lf 7084252369413516525592) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 900825484630753344) (lf 11879702701) (lf 11879702701)) (node (lf 53332287234073) (lf 792716003695263766) (lf 53332287234073) (lf 53332287234073)) (lf 3391859)) (node (node (lf 963870385950048390) (lf 7084369465202851627036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711688377) (lf 1026938371241181270) (lf 16711688377) (lf 16711688377)) (node (lf 135805726941351) (lf 7674737335355692335136) (lf 135805726941351) (lf 135805726941351)) (lf 810742494416699403)) (node (node (lf 253979) (lf 7084369478396991160372) (lf 253979) (lf 253979)) (node (lf 47834058006599) (lf 6125012661583527231496) (lf 47834058006599) (lf 47834058006599)) (lf 8523817079) (lf 100064014286859))) (node (node (node (lf 188423) (lf 131948912263179) (lf 188423) (lf 188423)) (node (lf 101166882275464) (lf 1026920779055136822) (lf 101166882275464) (lf 101166882275464)) (node (lf 16174948559) (lf 909828289194442764) (lf 16174948559) (lf 16174948559)) (lf 3440941)) (node (node (lf 14026940553) (lf 1008889885857628184) (lf 14026940553) (lf 14026940553)) (node (lf 3557187619) (lf 1116998268757950528) (lf 3557187619) (lf 3557187619)) (node (lf 123710025162959) (lf 1071939182068957206) (lf 123710025162959) (lf 123710025162959)) (lf 3441023)) (node (node (lf 84122774184073) (lf 864776896402423836) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523358255) (lf 126452293746778) (lf 8523358255) (lf 8523358255)) (node (lf 7584129097) (lf 8191246172719034187814) (lf 7584129097) (lf 7584129097)) (lf 1116987274916986924)) (node (node (lf 106113677893777) (lf 8855337974269622157364) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486466157489704943750) (lf 738665111585325064) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 141303956299961) (lf 126450682773515))) (node (node (node (lf 13490135177) (lf 1117015860944044043) (lf 13490135177) (lf 13490135177)) (node (lf 1351106279510409228) (lf 1026930672914726970) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1728707) (lf 828744804740546580) (lf 1728707) (lf 1728707)) (lf 3211583)) (node (node (lf 7748434236364146507923) (lf 8412616101106624823320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 1116998269160849472) (lf 101716973625493) (lf 101716973625493)) (node (lf 140752589668560) (lf 765696604954247194) (lf 140752589668560) (lf 140752589668560)) (lf 83572212580376)) (node (node (lf 85232590957989897410068490) (lf 1035913683048022044) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 869298094524989600) (lf 1035953267077333092) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16175194319) (lf 107764488273988) (lf 16175194319) (lf 16175194319)) (lf 1026919680415924276)) (node (node (lf 12013838499) (lf 1026919679543509044) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 7305793433487435923464) (lf 48933166948361) (lf 48933166948361)) (lf 1157561459784024256) (lf 1026926274868150283)))) (node (node (node (node (lf 1204363) (lf 1035937874518523976) (lf 1204363) (lf 1204363)) (node (lf 15369281669) (lf 8486367065097252634678) (lf 15369281669) (lf 15369281669)) (node (lf 13624713357) (lf 5903651734897633214476) (lf 13624713357) (lf 13624713357)) (lf 3195157)) (node (node (lf 647179) (lf 1117019160754192486) (lf 647179) (lf 647179)) (node (lf 11879702699) (lf 1117015860944044090) (lf 11879702699) (lf 11879702699)) (node (lf 135804653068487) (lf 693636811892932630) (lf 135804653068487) (lf 135804653068487)) (lf 3318163)) (node (node (lf 47832447000599) (lf 8855473066865280729112) (lf 47832447000599) (lf 47832447000599)) (node (lf 136901614297269) (lf 1035937873914544200) (lf 136901614297269) (lf 136901614297269)) (node (lf 15369781412) (lf 765699903489130528) (lf 15369781412) (lf 15369781412)) (lf 900805696441352220)) (node (node (lf 103914654638229) (lf 1035922479140782124) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369543875) (lf 7305577260705321746440) (lf 15369543875) (lf 15369543875)) (node (lf 974899) (lf 999907975236354118) (lf 974899) (lf 974899)) (lf 1026920779659116598))) (node (node (node (lf 10000343173) (lf 1035945571368353878) (lf 10000343173) (lf 10000343173)) (node (lf 11879637157) (lf 1035927976699183158) (lf 11879637157) (lf 11879637157)) (node (lf 14027448519) (lf 6272640659568023879692) (lf 14027448519) (lf 14027448519)) (lf 3211553)) (node (node (lf 5435957261) (lf 702645113209454616) (lf 5435957261) (lf 5435957261)) (node (lf 12953460909) (lf 9150485886046581620800) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 936849887629803542) (lf 52232909840411) (lf 52232909840411)) (lf 3375481)) (node (node (lf 48929945346069) (lf 8412535038512355262492) (lf 48929945346069) (lf 48929945346069)) (node (lf 3959775259) (lf 1117010363788755030) (lf 3959775259) (lf 3959775259)) (node (lf 1108016365720846502) (lf 8781587015776552484896) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 94567328596012)) (node (node (lf 1318945) (lf 98962086772788) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 693629115311538184) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8523800663) (lf 109960223064122))) (node (node (node (lf 1237127) (lf 136348770959450) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 1080963974583681078) (lf 11745468587) (lf 11745468587)) (node (lf 14027399313) (lf 891789697939456012) (lf 14027399313) (lf 14027399313)) (lf 3244337)) (node (node (lf 1204243) (lf 1116976278525132824) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 8855446067257749012544) (lf 12148170899) (lf 12148170899)) (node (lf 123160269340878) (lf 7305631313796454940698) (lf 123160269340878) (lf 123160269340878)) (lf 702645114081869848)) (node (node (lf 101715631349909) (lf 8855301932278463594524) (lf 101715631349909) (lf 101715631349909)) (node (lf 11732696719620319854622) (lf 8486529217773582450784) (lf 11732696719620319854622) (lf 11732696719620319854622)) (node (lf 16040878251) (lf 909828291207708714) (lf 16040878251) (lf 16040878251)) (lf 98959939239947)) (node (node (lf 123708011454609) (lf 1026919677798596660) (lf 123708011454609) (lf 123708011454609)) (node (lf 4899528773) (lf 747672310840082440) (lf 4899528773) (lf 4899528773)) (lf 16712122552) (lf 136348502523962))) (node (node (node (lf 221195) (lf 123154631475296) (lf 221195) (lf 221195)) (node (lf 103915460059277) (lf 109959619084346) (lf 103915460059277) (lf 103915460059277)) (node (lf 14161584277) (lf 6051225691885624573972) (lf 14161584277) (lf 14161584277)) (lf 3408193)) (node (node (lf 10182728842672787832836) (lf 8412679151501408124952) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 828761849185206420) (lf 9150548940839411433544) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 140752589553824) (lf 909828290133966874) (lf 140752589553824) (lf 140752589553824)) (lf 1026904284635267083)) (node (node (lf 1286173) (lf 8412724189696705167388) (lf 1286173) (lf 1286173)) (node (lf 1153027619828400288) (lf 9150666050922397696102) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16040911055) (lf 108863999901766) (lf 16040911055) (lf 16040911055)) (lf 1116991672695062580)) (node (node (lf 15235080355) (lf 1080962875072053300) (lf 15235080355) (lf 15235080355)) (node (lf 5436416009) (lf 7674737322161552801800) (lf 5436416009) (lf 5436416009)) (lf 3318163) (lf 1035933476740448320))))) (node (node (node (node (node (lf 286731) (lf 1116998268757737483) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 100061598400566) (lf 55528894341157) (lf 55528894341157)) (node (lf 936859236700815496) (lf 999873890375893000) (lf 936859236700815496) (lf 936859236700815496)) (lf 3227913)) (node (node (lf 1400971) (lf 1080989264223535204) (lf 1400971) (lf 1400971)) (node (lf 846771849111306380) (lf 1117010363385823290) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1605780) (lf 828750302298767380) (lf 1605780) (lf 1605780)) (lf 3195205)) (node (node (lf 86321931657349) (lf 1080947480969560088) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691307031) (lf 109959619231816) (lf 3691307031) (lf 3691307031)) (node (lf 15369789603) (lf 7453376403172240179226) (lf 15369789603) (lf 15369789603)) (lf 1116976279800709144)) (node (node (lf 2214830101) (lf 8486529180390187106332) (lf 2214830101) (lf 2214830101)) (node (lf 6644392003) (lf 5682227753418909384712) (lf 6644392003) (lf 6644392003)) (node (lf 7584210993) (lf 114361558040656) (lf 7584210993) (lf 7584210993)) (lf 100064618299446))) (node (node (node (lf 1597603) (lf 1117002667811340360) (lf 1597603) (lf 1597603)) (node (lf 10847144912192639614982) (lf 8265042165009354391606) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13557596300) (lf 828747003226963980) (lf 13557596300) (lf 13557596300)) (lf 3277079)) (node (node (lf 1695889) (lf 1117024658312331376) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 125352782102586) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 8191075027137100775446) (lf 53332287348809) (lf 53332287348809)) (lf 3539297)) (node (node (lf 118207768879251) (lf 810733698726395932) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622839) (lf 1080981565830021206) (lf 16711622839) (lf 16711622839)) (node (lf 7449927719) (lf 891813892027105312) (lf 7449927719) (lf 7449927719)) (lf 1035913683047514123)) (node (node (lf 846764701413228684) (lf 1116987273641672748) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13490495621) (lf 6051207670890045292552) (lf 13490495621) (lf 13490495621)) (node (lf 2023635) (lf 8781650092559614853200) (lf 2023635) (lf 2023635)) (lf 1035927979182309430))) (node (node (node (lf 13221601413) (lf 117656200593419) (lf 13221601413) (lf 13221601413)) (node (lf 12416589989) (lf 8486511180285328752694) (lf 12416589989) (lf 12416589989)) (node (lf 16040714443) (lf 828755799320117260) (lf 16040714443) (lf 16040714443)) (lf 3162407)) (node (node (lf 5436219409) (lf 7379517368183718068248) (lf 5436219409) (lf 5436219409)) (node (lf 16174817457) (lf 8855401031261475225664) (lf 16174817457) (lf 16174817457)) (node (lf 1826911) (lf 8191237156723686408214) (lf 1826911) (lf 1826911)) (lf 3539321)) (node (node (lf 48930482233365) (lf 1008892084880883740) (lf 48930482233365) (lf 48930482233365)) (node (lf 12685058221) (lf 123153758814298) (lf 12685058221) (lf 12685058221)) (node (lf 7584145509) (lf 891802892078989348) (lf 7584145509) (lf 7584145509)) (lf 94567328858156)) (node (node (lf 87046200935750735069642768) (lf 864790090541957172) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 118211393167559) (lf 7453205256490795139080) (lf 118211393167559) (lf 118211393167559)) (lf 16712130743) (lf 6040272907))) (node (node (node (lf 40133852274697) (lf 1026943867054456843) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131685) (lf 1008911876090232890) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085524113) (lf 8191291194421656813580) (lf 123709085524113) (lf 123709085524113)) (lf 3473717)) (node (node (lf 12013707411) (lf 8412580072309605793816) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856932) (lf 9150611986836148224064) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332689952801) (lf 828752501724708890) (lf 53332689952801) (lf 53332689952801)) (lf 83571943882776)) (node (node (lf 828746454143238280) (lf 8412616103305648078876) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115557171377) (lf 9150621011627589025888) (lf 106115557171377) (lf 106115557171377)) (node (lf 15973564586) (lf 909828291610361904) (lf 15973564586) (lf 15973564586)) (lf 900818886352863243)) (node (node (lf 1008911880453030032) (lf 8412724202890844700724) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5973286983) (lf 792708307113869320) (lf 5973286983) (lf 5973286983)) (lf 1720444884563640414) (lf 9329164346)))) (node (node (node (node (lf 1106053) (lf 105562445430848) (lf 1106053) (lf 1106053)) (node (lf 12148056227) (lf 1080963973643714614) (lf 12148056227) (lf 12148056227)) (node (lf 114362699776136) (lf 6272559594774731063308) (lf 114362699776136) (lf 114362699776136)) (lf 3195149)) (node (node (lf 9887652990688889487364) (lf 125353386295396) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719399) (lf 126450683035706) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 936849887495585812) (lf 48934106488855) (lf 48934106488855)) (lf 3293511)) (node (node (lf 12147957909) (lf 8855446045267516456984) (lf 12147957909) (lf 12147957909)) (node (lf 1107986675685277846) (lf 1008916276150272072) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1859779) (lf 936833390794637338) (lf 1859779) (lf 1859779)) (lf 810733698323546123)) (node (node (lf 88521223397525) (lf 8855473069064303984668) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 828739306377019400) (lf 14161600707) (lf 14161600707)) (node (lf 132507191877809) (lf 7453376426261984362564) (lf 132507191877809) (lf 132507191877809)) (lf 864791188308672523))) (node (node (node (lf 2483101701) (lf 117657073041494) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 9150485880549023481910) (lf 12282290339) (lf 12282290339)) (node (lf 5302214727) (lf 693631314334793740) (lf 5302214727) (lf 5302214727)) (lf 3490073)) (node (node (lf 1695879) (lf 136348502573176) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 1117024657037197370) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106505241) (lf 8191102048734865047574) (lf 48934106505241) (lf 48934106505241)) (lf 3342703)) (node (node (lf 963853893275631750) (lf 8855247889082935050268) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622745) (lf 8855446079352376918102) (lf 12416622745) (lf 12416622745)) (node (lf 131407143526567) (lf 999900283084193824) (lf 131407143526567) (lf 131407143526567)) (lf 1116978478823964700)) (node (node (lf 2214846487) (lf 9150666019036560490540) (lf 2214846487) (lf 2214846487)) (node (lf 15369543813) (lf 675614716802023432) (lf 15369543813) (lf 15369543813)) (lf 1728691) (lf 1116992772206690358))) (node (node (node (lf 7231862348606289805445) (lf 125353654517850) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101166882275492) (lf 8486529194683838267446) (lf 101166882275492) (lf 101166882275492)) (node (lf 1712209) (lf 7305703363693911605260) (lf 1712209) (lf 1712209)) (lf 3244331)) (node (node (lf 14026940557) (lf 819738703521300504) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 1026926274868363328) (lf 1466419) (lf 1466419)) (node (lf 69825364451415) (lf 8781541974282720559126) (lf 69825364451415) (lf 69825364451415)) (lf 3359103)) (node (node (lf 10330573015638421454856) (lf 1116978477548388380) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4362559543) (lf 125352782102618) (lf 4362559543) (lf 4362559543)) (node (lf 7584145481) (lf 1071957877524906022) (lf 7584145481) (lf 7584145481)) (lf 1080958477897957420)) (node (node (lf 87046201075363972785569808) (lf 9150449850652492824628) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 8486430125394151096454) (lf 6272631650169745866760) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1117028512710705334) (lf 125351036928011))) (node (node (node (lf 10268778629) (lf 1035951068926492768) (lf 10268778629) (lf 10268778629)) (node (lf 1351106279510458404) (lf 1116998268757737530) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107619411) (lf 5903633724897170210836) (lf 6107619411) (lf 6107619411)) (lf 3440955)) (node (node (lf 14161207443) (lf 864774699795087384) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995733) (lf 1035933475868033088) (lf 103915996995733) (lf 103915996995733)) (node (lf 123710025113761) (lf 828755800259641370) (lf 123710025113761) (lf 123710025113761)) (lf 900803497418096664)) (node (node (lf 50031738724379) (lf 8412679153700431380508) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197695665) (lf 1117015861346893920) (lf 141300197695665) (lf 141300197695665)) (node (lf 69826572574823) (lf 8191291214212866113584) (lf 69826572574823) (lf 69826572574823)) (lf 98965375369268)) (node (node (lf 6644097059) (lf 1008905281033994292) (lf 6644097059) (lf 6644097059)) (node (lf 5436416069) (lf 936849886690279432) (lf 5436416069) (lf 5436416069)) (lf 17248952545) (lf 105562176700480)))) (node (node (node (node (lf 1138823) (lf 1008916277022687304) (lf 1138823) (lf 1138823)) (node (lf 15369347237) (lf 864791190053584950) (lf 15369347237) (lf 15369347237)) (node (lf 13893198019) (lf 7453160222693544607756) (lf 13893198019) (lf 13893198019)) (lf 3260687)) (node (node (lf 6346382602072256233604) (lf 1080990363735162982) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 385063) (lf 1026943867054456890) (lf 385063) (lf 385063)) (node (lf 103367511432038939215151126) (lf 999880487445659668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3408215)) (node (node (lf 12147925125) (lf 8855464059666025971736) (lf 12147925125) (lf 12147925125)) (node (lf 106115288719541) (lf 1026930674659786824) (lf 106115288719541) (lf 106115288719541)) (node (lf 6778560549) (lf 8781650062872800903194) (lf 6778560549) (lf 6778560549)) (lf 85765799510027)) (node (node (lf 103914386186389) (lf 1080949680932519964) (lf 103914386186389) (lf 103914386186389)) (node (lf 1459205866317692932) (lf 5534689829625983565832) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 132507124760752) (lf 936856480538820676) (lf 132507124760752) (lf 132507124760752)) (lf 100064618561590))) (node (node (node (lf 2483200005) (lf 1026938369496236043) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 963870384271835190) (lf 15503646887) (lf 15503646887)) (node (lf 7449731143) (lf 7305631306099873546252) (lf 7449731143) (lf 7449731143)) (lf 3293467)) (node (node (lf 1140957193) (lf 8412417942723020161048) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 8412616123096857378880) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769369) (lf 8191147084731138834454) (lf 66526963769369) (lf 66526963769369)) (lf 3506547)) (node (node (lf 1253401) (lf 7379517370382741323804) (lf 1253401) (lf 1253401)) (node (lf 136902151184537) (lf 8855473100950141190230) (lf 136902151184537) (lf 136902151184537)) (node (lf 131407143297191) (lf 891800693055733792) (lf 131407143297191) (lf 131407143297191)) (lf 810742500255236140)) (node (node (lf 253975) (lf 8264961099116549947444) (lf 253975) (lf 253975)) (node (lf 56630687899719) (lf 828747002958528520) (lf 56630687899719) (lf 56630687899719)) (lf 8121147495) (lf 100064887291958))) (node (node (node (lf 319495) (lf 131950724382810) (lf 319495) (lf 319495)) (node (lf 101166882259080) (lf 8855473083357955145782) (lf 101166882259080) (lf 101166882259080)) (node (lf 123709085573321) (lf 101164465717260) (lf 123709085573321) (lf 123709085573321)) (lf 3457325)) (node (node (lf 11879587985) (lf 1026904284635545624) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 105561572720704) (lf 3557187603) (lf 3557187603)) (node (lf 123160269340878) (lf 6051252716781923729434) (lf 123160269340878) (lf 123160269340878)) (lf 83571943604235)) (node (node (lf 101715094462613) (lf 8265006121918684200988) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523358239) (lf 1117024657037197402) (lf 8523358239) (lf 8523358239)) (node (lf 8121000009) (lf 999890383050309670) (lf 8121000009) (lf 8121000009)) (lf 94566456066059)) (node (node (lf 123708011454621) (lf 9150485879449511854132) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 6272640657369000624136) (lf 1646665) (lf 1646665)) (lf 17181909238) (lf 126453166161978))) (node (node (node (lf 7379382255801213173892) (lf 1117015862219309152) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511147) (lf 1035937872303685690) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728659) (lf 7453160227091591118868) (lf 1728659) (lf 1728659)) (lf 3309887)) (node (node (lf 1220629) (lf 9150485864056349065240) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 8265105225299742343240) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709957996704) (lf 8191120065332397817882) (lf 123709957996704) (lf 123709957996704)) (lf 1008889888475185176)) (node (node (lf 10470252682) (lf 1080949679992815644) (lf 10470252682) (lf 10470252682)) (node (lf 1153027620096901296) (lf 9150666049822886068324) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16175194287) (lf 999906881764573252) (lf 16175194287) (lf 16175194287)) (lf 1035926877187244043)) (node (node (lf 15235063971) (lf 8855473082258443518004) (lf 15235063971) (lf 15235063971)) (node (lf 4899512329) (lf 7674728314962298044424) (lf 4899512329) (lf 4899512329)) (lf 3187075) (lf 1026926277485690944)))) (node (node (node (node (lf 1335435) (lf 1035937872303685643) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 8855301946572114755638) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027366541) (lf 6051225687487578062860) (lf 14027366541) (lf 14027366541)) (lf 3227925)) (node (node (lf 81605370723245044590002182) (lf 126452897923174) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 123153758814266) (lf 11879702695) (lf 11879702695)) (node (lf 999917328870719638) (lf 6272613643467817746454) (lf 999917328870719638) (lf 999917328870719638)) (lf 3342687)) (node (node (lf 84022336846697872777953286) (lf 1035911485635477528) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953526455) (lf 9150666034429723279432) (lf 12953526455) (lf 12953526455)) (node (lf 125909249589412) (lf 8191120068630932701216) (lf 125909249589412) (lf 125909249589412)) (lf 963856091224653852)) (node (node (lf 103914654638221) (lf 1116987273641410604) (lf 103914654638221) (lf 103914654638221)) (node (lf 15369543875) (lf 7674512142180183867400) (lf 15369543875) (lf 15369543875)) (node (lf 811059) (lf 1071965570348023878) (lf 811059) (lf 811059)) (lf 1026920777309929483))) (node (node (node (lf 11074084997) (lf 1080981567373705302) (lf 11074084997) (lf 11074084997)) (node (lf 12416508069) (lf 1080963973643976758) (lf 12416508069) (lf 12416508069)) (node (lf 14966989007) (lf 7305658327697637818380) (lf 14966989007) (lf 14966989007)) (lf 3244321)) (node (node (lf 2214731785) (lf 8855211858086892765208) (lf 2214731785) (lf 2214731785)) (node (lf 11879686289) (lf 900825487046672448) (lf 11879686289) (lf 11879686289)) (node (lf 12765570287405265141786) (lf 101165136805910) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3408249)) (node (node (lf 18143619768329) (lf 819740902544556060) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414162721943142426) (lf 1026943867054456922) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1071983720075411622) (lf 999887084515426336) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 864785690750451723)) (node (node (lf 35736342732825) (lf 1008905279020417076) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768159698950) (lf 6051252706886319079432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7986798679) (lf 109955995090955))) (node (node (node (lf 1368199) (lf 9060728922) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 1116992771602710582) (lf 11611234467) (lf 11611234467)) (node (lf 16175079633) (lf 8191246158425383026700) (lf 16175079633) (lf 16175079633)) (lf 3309873)) (node (node (lf 1543675923) (lf 83571339903000) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 9150593972437638709312) (lf 12282388643) (lf 12282388643)) (node (lf 14967029966) (lf 7674566195271317061658) (lf 14967029966) (lf 14967029966)) (lf 774702701744422923)) (node (node (lf 101715094446217) (lf 9150449837458353291292) (lf 101715094446217) (lf 101715094446217)) (node (lf 11732696716321784971294) (lf 8855464099248444571744) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 16040681643) (lf 101166478983210) (lf 16040681643) (lf 16040681643)) (lf 98965375107124)) (node (node (lf 864779649611399312) (lf 1035926877187555380) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 40136939708425) (lf 8191102041038283653128) (lf 40136939708425) (lf 40136939708425)) (lf 17181909176) (lf 136347495383051))) (node (node (node (lf 352267) (lf 1035953267681312868) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 1008923970718318650) (lf 97318390243469) (lf 97318390243469)) (node (lf 1720516) (lf 6272586620770541846548) (lf 1720516) (lf 1720516)) (lf 3440961)) (node (node (lf 10268876947) (lf 8486466127796380549144) (lf 10268876947) (lf 10268876947)) (node (lf 846776247694688404) (lf 1008916274136957000) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6913040483) (lf 936849887898239002) (lf 6913040483) (lf 6913040483)) (lf 1026904287253135384)) (node (node (lf 18143888236565) (lf 8486511165991677591580) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602263833815416992) (lf 1080990362862747750) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040911023) (lf 999907981276201030) (lf 16040911023) (lf 16040911023)) (lf 1116991671687872523)) (node (node (lf 12013887651) (lf 1116991672091082804) (lf 12013887651) (lf 12013887651)) (node (lf 5973286921) (lf 891787498916200456) (lf 5973286921) (lf 5973286921)) (lf 3514795) (lf 1080969472745799744))))))
set_option maxRecDepth 524288 in
private def p20717 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf32717c52918b538960c180fc8da310f41e6422b8c4e08aa30dc1210c42186a366c101041e00a2365c5690a06144410f46c987120f52361c1f5043d1aee21e83d48d73116473846b388b6166a34cc6990d65181e30380688c3b00b430e80688c3f187c07e46b781b20782357c5e90bbd0c4e308808c86170c2c2d48312845308a471e83ba8bfb01ec2fe400580b20012356c1af1c49096e03f825a877f10c41df46a9835e39a2349c1af0d2501ae029806a80d3014c034417180fa05c2111c0570445023e03d808e82e701f40b9417580fa05d21ddc0590775022e03d808a8823020420843b980b20ee21dec0590779089e02b82268457015c115422980ae08a2091c0550245048602a8120823f015408f408d80f60232352c6c30d51194e36686528c731b3431c400d8d760032322c6bb0c89187e35d861e8d0b1b2471746838d0a1a0a334c6850cd11a8e35286a28d331a9434c45fb8da217ea33cc6790d5d1a7e33c869e8c831ab432045f98d9617e2343c6cb0d0d190e36586428b471ae42d146b38d6e168a2fdc6b30b4500362fd800c8bf317e40064e3381c201547194e798b8a176a6f5c0871bd508ee02f823a84c7021c1314db5810e36d21e7c061079d04ce02e8132826b017409a407780b601da04bc083012d04c602e8130825f01740974179810a05e21e8c06107a10f4e03083d2879b01841e64e778b8637fa6eac38d1ba936a602f8da88c9301740a986489ceb143c0144e7381c604b602e812c8c3b1814365861d01f91ac613986670caf1ac432b4e718bde166a737c3710bc5377e2f98dde9cdb03bc2404e4f8bd6371e2e285d68d3b06d402b83071c9d19de6e3834303bd0f5603083d486fb1a7433b437586fa17841ba4e6b88b61082734c0df0272047a6dec0411b79399e5bc854916fd089602b82248c2f2b345458351168d027e30b809e8c8f00d405c86469cab015c72a4e6581b610fc05945fd8bfa023a731c93306a62502532c2b70165184e15c80b288a3027c22886128d131a24301464b94ca192a730c32506191a4636586909cbf035c0594e37813e38dc0904e5d80be0a7c0594e5b88be166a72cc43f09bd000618380008d27014c09f812088a31b2434984509c5f184c04f46b58d9a1ad42d14a659cb219761a783531529192e50b8ad706b22992004c0530011182e303865c801300bc034400180a6000434e864b044600240018e2e8003014c3058629000139665218e5786a2281a1aec5e506b9395607081b300fe0cf418381711c9e394e31286328bfb17f404f46c18d820d92728c6070c21393e070811e84b70cf412d466d8d9a19b2720c083019a09fc72046c18d8219fa34dc6cd0d351b0636186c08c33186404f467b85a60ba2335c67b0cd5393621f84450849383e70782e69c970b4c1734e49810a03940ca81789c47032c7114e47888202ca2fbc0c90bed181e35d86069c8b1b443354e4380f609b40474dd9807a3762307c6cb0c1d389e71382b09c83011404b465b80ae196a323c1ad0302027c04685fd8c261b2430645f7810600ec04b40058c8e192c2fb85fd0c061a3c00246158c2a027a002c00500d51a2e35d868a9c7f100c23f4e3d8c961a74347465b83d608921dfc38509260efa000c0690002047a157c2af0c1e1b2c32d4e3b811238e621d80b29c6b38d404f46258d76189271bc6250d76185271ac6171bae047a32fc5fd0cbd001600283ba873b0e7428d4e238106066c71146218d921882712c055005e02fc09f8069013e389430146358d5a18d2719c1b3023d38c636486468c631b2c31846898d921a2231dc09f1c4a18ea0bbc08502ed1926071812c8c4f189c35686489c5f047c03486210d92180a716c6cb0c3938ae2fe864a82f70214075817a9c530abc713c09f0cb2389636486129c47010c04b4e21864e176270fc3a90a3537a610d8de89c3b02140bd4e1b8892137a70cc44909e937ce22c85928d9f37cc33541fb83f607f42d846018c021b3a70bc1290621024604884289c2b03dc0b14e1385a638462e982e91c1f1afc331c6cd0cc5180630086bd0ba538362df83b70929382e16c82fa9c130ca42ee4e07874211fa702c0f705d1380e07b84809c03171c2f683230bb537fe2f485d69bfb16d42e94dfb83ea00a233dc6010cf537e62398115090137de2398df5821612026f9c6d10cc137c616882e88c5f01d420645ff8bfe18ba34ac1d709f91996368869485971b0c33242bb85960aec05945c18b8212ac6f7c11d092d37b62f585d69bd707cc13c82629bd30cac6f3c34105f137960a980e3023137866f08c0507c62ffa6f1c5eb0bbd37861fc83e717f919ce36486729bbf0d0c2f14ddd814e07826edc061079e17241e64dd980b603440ad80769baf1ab431341f7815602bc01441f583ea07dc2d84dd580c2110c1e64c9585ea046263dcc9718f6123c64a4dd38bda177a6e8c5c30bb9373e068815903c1373605181e4894b035c166449f894a169c24f4dcb89e6178a6e4c4ed0bc5371e0ef81e11b8b17cc2f14dc38942127c2e48dc1887a01842008389079d36fe277843f09b536f602d80d5080601da6ddc5bb096e174a6dcc34b0bc536de1a285e29b6b07e4131445788ae119c0594db38da21b3a6d8c5b90962174a6d7c5eb0652176a6d6c5bb0ba536ae23a8477005136a60fc82a30475) (ReplayFast.packedGroup 6 0x122437f86dd0156021426b87111a060d6477a816f0e651c46388884b099a218a388c4c9099e21f237fc7110dc21ec436e87990bda1bac38a816f0e7202240418011010e02146778c2704d6339c75b86ca8dc31b8437f87370986212c0448083084e30d41d4873d90ae154c42747378e4602240418c35084e1ca41d485530e490dfe0ed837e8dff1bac3cd86eb1df11b860418085098a1bfc3708ef3098a1cda370c6e10e6f130439046e1810602141a281a901ee045426086f50ede1b846dd470d858e166a383c5730b291b8635f86630cf51b7677586dd0e0e3bec39c87470dc21bac26087488dc31d1c195873706661b84042870d0f0203ec0b78c6d023a3aec3a147078dba0cd43838083010e1cf443b87db0aa60af43e88217050521de1a18083010e0b0c14247c585a203ec1744781803a00443afc33306560462371c083010a06a236ec3350e0e3bac36e86e30f151bae1a28083010a21da371c5bb01120074008808706660cac375875f05a21b8c08c871901f60ba433086650f923aec3e284b1023a11bc24b8c7318ee12f460546e38ebe0b443758083010a0d1477781d70f9636ec35f86630f020ba236ec6e30db91c463cd86ff89821e62371c3451cde3bba36ec6dd06d239ba36ec01d0666004419581191dd61b8c36e86ff067a1b7400e80110232021c3888c8518e6050464647118dba021c3888c9f027a3472388c139028e32c237fc089010e39ec38882650022007c042821f0e4a081c63e8cd702723262371c01d06660044195811904ca3bac0448083010e007c0428c0f181a302c6408c11183a04e43718e7b043e1bfc1038c1e981b0ccc195816f0ede05bc00e8011023209940448083010e007c37a8e7b01f6087c4278207190606046064c8184d209ac0c28cdb048e335a605c083010a302c134826b1902091c63e4c7f8d7e198c7254c358112020c22f8424981f021c66c8c0f0302060c6424c0f99b2020c0438c0f02fe30d243bc1d7034d1e0607b81a88e0f1f8438387810e5e05bc42e4781868a3bbc0eb875590ee130442e470781060214383872f068a0cac3c08f051dfa1d5463f8089010e338c1038e7b1119338e0418087010a307c671826919c93c1619580890022021c00f8efb1cf6087a77ec3450106021c042828318ff0db40d347079dfa3c140be8083003a0044043808506660cac38381190f0203ec6058c7d04d631fa782c17d010600740088087010a0ccc123832b0e0e04643c080fb181632041348c7e9dfb1d5404180871dfa1d541a18083010e091c1424f038e5e130c42e4efd857a0a0a77dc3430106021c7764cd98106021c0428c2319b2061463f4ef79dee0d3c4074eed857a0a12775ceed1dea3bac77d8eeb1dda130c77e4f018752087a77fc46b08493bf61ac87329df7130c38a4ef986b221f2407c359101d3bde3c883510f6d3bd63cc835910c53bae00e8eeb02593bce1a281d1034d3bc622c84fc9ddf020c04281a69ddb00740968ee50e323bae6fb81349dd30e947484ee798ae06046964ee589861f22771c5c51dc317b42ed4edf89961f2276ec3530fcd3b6e0ff82010b61186603f828d0c313b6604084310d093b5e05d80c317113b5622583d29da700fc03b4b198aae154c58c4ed18a9a15442a48b129d9b01747664ecf88e6128a766c061093d333e6678527195533161fd83f1198930f6146828f18793b2e1c4847e9d9306cc07081708c3f187c3084ec58c0e1842045ce51011503c60788e1c9d4716bc2404e3780aa38da450c5cb0b6103ae0758134913711241e9486d88863b12428c2d906920bea33fc2cb0cfd1e9604a81aa8e4f0cd46e9432d821e0cb417d44bf897e1c9c2618850897f228443684bf113617ac2eb85c70bc63a8c3d24ec78bda0cdc2ed4ec5871a0f3a450c4c110a120ee2d3847e903f025414447778bd2178a25fc777097e12044508473103e12b441d48a18eee1a6e1d08486897f228425f86bf1bf912fe34d87770902228403e808108da11cc428883b099e12fa761c5cd061d3b062f882c70b293afe23984829d7b0d0410d83009d7711cc2404eb98752121a75bc3410bc53ad616c82fc9d670d0417d47778eee21423fdc3a90a3d1f5607281788eef03dc26084c310da1c9c08a87770faa1fec337c66f059619ea3fdc8a100fa01fc19f835905a61e941a887770ff60c5c1a485f31d63075c1bc4eaf8b9a04a42504ead80ea103a755c5f10bc53aa608984849d4f141c28280289d4b045417f4ea3868a1fec1a787d49d430ab41384e9f875211fa347c2d3067d1a2e15e837680af015c347868b1c56185400382249d3b020421986848197020c06580b29d0b036474243bb87761a26344806a9d3714242b14e7d811639f40e34e999ba6378c0f24e97864a04d274ac1b7060e047a73ac095034d14ce2888e748a5b14b429985b08d3b116c166439187220e3c2d8462786920be21b9c3070d3a189c111436b86e60dac2f14e93887a0f3a748c47308fd38f60ab8e72844f38f41134e8f85b20be2746c3670bc53a2e0ab81189d13140c28d464f8c9e189434e45918b22178a743c0b7005601a2742c4ef03c93a0e2c08e818a1215a233cc4731c0d15d62ba80b28c9b19e43264e7f81c604d273ec60f0c7915c614785270b0e15c273dc5030ad138f671e83bc9ce314242a04e698892)) (q (ReplayFast.packedGroup 6 0x152c149865a97170ffc0e64b89914a0ab44024b8589da01846bf84f90f32178a439c0610a8513b61f5806107fe3674276854290d706dc00041cd80c2016c0e68de08f33057400c800f05e6067408c46d980c2016c5f58bf107c22fba0e6c06100b60734157cbeb07ce2fc20e6c06100b60734157864797fe18ee1ee8bf8855f0734030805b04f30f9c77241cd90ca07bc43584ef001e006c20f8dc905e6073431d83a9043e09e43cc82ae8c770064007801b1d020462157c05b00be017409b887307ce2ebc5ee8bcb172a2ef436c8be2839b339c0f7886510d6106420f81cd1b920bcc22f84ef015a028c00c800f0c8e1e6415782cd04ee0d2c08c805f00b6014409b887307ce2f745e58c03172a2f5431d8bbc90e7018402f805d00b62eb45ed8bc517222ee45f086d98302395231dc2970c750abe030805b055d191e02f805b181d18ee040842f0c8d0736277863b039a0bd400c800f1b920d1419981188c77018402d8dc906ce0abe5f283e717cd07361b082a9039a0a361a18288839b21cc02d8ed7015a018402e80510036098c36c8b85051a0abc5e88ba717aa2efc5e981af039a10bc31d42af806a0abc04741cd828206bc0e6428d80be016c147828d17ad2e1602d8ed700c2017c02e805117222e245c98b85187a06bc2178e2890e702b402d801b04ca098c4398b8b04ce2e32439c26904da2f3a435c06100b6301c1f38c0090cb21941f58ce7064621cc681855110d5340e0578d031062137419b486590ca018402d8d5917fe3b961f98bf49ab32194057806107fe367423f847309ad2196673832310e60ea42ab886497471afc3318df08a870ff41ff8d9a83df07bc02d80610a862e720f7c1ef07d23aec64b8b9f815e137a0f7cebb00b62e8c1eb8d5903de309c5d041ef80b601745cb8b9f173239bc5d041ed83de07b42fd4e6f8282123c3784b9f89de2e841f08b9e9ab3016c5d1805d172e339c6ac8b9917420f842478b9f09de20c26acc05b00ba06f40b14ce780b613846738e6f174213846ac4e6f89c20c8c057806100ba12cc253884309b6127a6acc3231ab239ba770c3dd17ed3a061a58f009cdf339c02d8c81180d3886280851c9c1b16ac2d284a29b773a7430146ad81021ab26d0c2970001356625984b50e0a042c6aac4c50e5535364218d038b922f7a673c3ff07d601846408d9c99cb31b475581e699b70fac66d4ce38cc60baa66dc0610a870ffc649453f8a86169429f4cd980c2335e1ff83eb1af933362c882548c3f061430f4c29985233740c18c36985306140bf8c288b3b16842ce849498f304fc63c4c8980c20174651813b191132ce2da85e69963057475d4caf812a10a2656c0191c3932363a8877d040e22225c3cb871712060c5d94b87830a05fc5c34c85814604dc0f38c768c3f187c04643bb864e3042001c00b00060eea63bc05d00b631da305c06100b630242958bfe8563182c158432399020c8a641c05f00ba016c5ee8cad027e3462613cc27190620c425a8810990712ac2578814984f1bdc37784a70de12f7e030805d1d9d0c8e641833500be32146ab805d19a60c8c19b8c8301462f7c0f38d3f027e0c9c6134c858646320c6428c8d06720cdc02e8061199a0fa405181e7194e303464fc06100b632661d0840a991b0cd46414c858646123c19b814319062f7c193806100be3554613c3070dc92f7e19c8c82866f018402e805b180e2ec42478c0086470174030849f190620c419b8bdf06461fac64286f10652309a642c0a300b604dc0e281e717990c8e1918c27984e1e525efcc83066a0174030849f108a20c464187eb17be3234378832919093236051805d026e07140f38ca697bf0174030849f0fd6320c41880a30672079c37881c5028634fa19bc05d00c2127c422805f00b6355c5ef8caf02861bc419b8329190f1fac642c3530f29320e640805d00c2127c02f8d8b1afe33046a6848f0bba170c2948838990302bc26d4c7d97e205045d54c7798ee31f45cd805d00b604e45d54c7d80ba31dc02d8bc098ef31dc09f814518e931de643813b194131ce09f8d2e98db028c0f3834503c1309e02e805b060e2ec260fcc1f1aaa14946ac4c1f8a52149c6d04c1d89821bca608c05f00ba0c2a3d2c34b0f49303e1548250981b205437781c50fd1302e030805d00b632ec5f5813f1a4d2eee02f805d05b20c4243ec5010a811a662df86991c19015e1478056800b001411240c983d20a64112403b8076032403b48499b56120a419c1f7079d20be2be85090a751f260d980e10245054e0a9812e8f3705f40b7817717751e660cb87d48f0317bc3a4c45f09f91d1e23985cd0b611aee20586bb081d1d0e2e38e2086370c6c4284739866a3b8239bc5010a351cce16e810505fd1cbe0148dab0902040c07f81de8e330d2c04a82848e2b02240438e808e23170c77046eb816e00ac2fe428386f2020c04382bd04260a0a370c3a508150de61bc86e10f961bac385cee50e311b8626087c88dbb199424b437986f21b8436e85f30bb61bfe04480870b4a15a2370c3790dc2217437584c30e5d0de637087550dba0de42f680ab010e021473c84d71a060cf46b0437986f21bfc2e2882f1066132c42446ff8bda1b742ed43798e221c5437f834509121b742f68eeb015613741bc81d1010e02146818359067a1c2c08e8cb28e2b) (ReplayFast.packedGroup 6 0x61405c86110c1a189400686850442047a0bfc00100b6023c20f8b8f006601745d580df033e2f040bf81af030a122430886250241067e0478009000203dc02e805b09de2fc40b38ecd17e6122c378417f80b601740478bab0012000407b8161178239bc5f8408f87d60022017c1b909260482004c4d700c2335c00484d700c205fc047800109ae00bc1ff813b033d00be030805d005d0a0626186f284ef0ab41b2419f8182018402f805d1996354c147886a82ff0db40bf806107ae028c2a1828104ee067c0ef4277869609da140c0af0146372c2c8846a84ef01842a1836d02fe02b405182cd0b22117c636819f826e0ffc030805f00ba332c62e8d53016e09f20bfc0610a86107c276402d833e178a004c4d7000200240bf8061005a30dc05b82770626018461b80b701ee3224182427780c205f413b8c2884fb06dc6d04277803205e20bfc06107fa0fdc69a841f1a61002613b817f0012135c000805d00c2332406f8145017e18720bfc0090002018400c817d02fe09dc0bc8d0884ef0ff426b4009801206bc26b800100ba01840a280bf005a0fdc6618069083e181460a860f0309002626b800107ae02bc051827d08d6002413b828105250c1601686068527051405f802d00c201442f185910b1a0fdc03486030c0a183c0c28c4f18c2316414784191d3a316a140c0af01460f5c235841f0836051405f802d00c201442f1858d05020a641fb8d8f1b7601a213bc4d700c2000402f8277187e107c1fb8d5084ef0174030805f1956037c0a280bf005a187a004c4d707ee002426b8001028a02fc016806100be09dc61f8ec5030909de00484d70002051405f802d00c201a4302860f030a09dc62c8419052509de056805f00b6006c1318deb04ee0942149c145017e00b4030805d00a201a430186050c4238c43078185182a316c62480df0d261aa41ff82930bf2196c1828ed908e20e1c34c400989ae00040a280bf005a018402e841f0836002403486051c5a0fdc66180df01f90a061fb8d9484fb135c0008145017e00b413e86070c7d09f627084d70002051405f80610032071c0be827d02f230a213ec41f01ee121a004c0a302fa003c04b817f028a02fc016806100be0174028801904fa0a040bc8d0719d233c46828ceb19360e0c00480df0bf2181226bc06100b6000443984d717fd06160c2861a8bf301fc0f585f88c3702e404644f18b9a0c5226bc05b00c201745d6813d01ee006430d8b9109ae2ee40bc819109e1135e07b84d710ca3aec416816f0f81219675d871e89af016c030805d175a04f406f81b30242188c71686310c362e4407b817d01fa05cc01c8bf5083a2fec25e8c0109ae13c60b18ebb0de1135e057819f0bc613c475d84d68c37016c030805d175a037c6568bb90366186c432487380b6018402e8bad09122ffc2468b9f180121960198e24907300640c981788f33169c24046ad8b561212321c3e31dc110c61b78e8c87b7132442243bf89961c22157c4bd105907361f483db17d1015e2dc85d2800307bc02b83eb00ae018402f800107fe354a000c05700c20174000802f87fe332a000c02f00ae0184000808f87fe35aa000c1cd005e015c04782af098e01840008143027e324c69b87991b9500061478057018207340dc8000855f0fac1ff83d7015e028c235858300c2017c02e80510032003c6498d6b1996354c27680c103720a3c20c841f1b32317404084311db200ac713860d0c060234136806902fa351c09b8c94811f336402bc06100b60abc356802f039a131c76683d7011e015c613815d07ce018402e805b1709015e030805f00ba016c0288be717fe2ebc5ee843503720f742948bf90832107c6018b95077e02ec02b408f839a018402d808f17fe01745d7849300be2f7426386ad0f323b3429488390a7e178c2c685eb0c85023e0e684c70d5a1e6476683e700c2017402d8bad0bc612342f585ef011d1e662f0879909f11ab6030805b0d5910e62f985e306d213e2017c06100b600bc21c86ad973a0f9c5d0443999b600be0e6802f03de01844328cd70bc2131c1eb80af0146091c3cc84f908d6163c1f5806100be0174276841907fe351c69b8ccb1aa6367c6cc843905321ab2432c5e1098e3b341eb80af0146018402e805b10ca1e6427c846b0b1e21cc5ff8b85975a2f1424684e5106121ce02f80610a7e131c766805d00b60f9c5d78bdd0c16124c41c486580c2016c157402f839a131c76683d7015e028c030805d00b600bc36c8cd917d62eac5f8859108d6372c0b48e6f17811b6603086d910ca0fa41f28d8690cb35f41fd8d7a805f00bc0f744f380c2016c1f58de0805f07342f1836f07ae02bc05680a30b2211ac12382cd0bd613cc132802f07d6190e0e684c71d9a017402d83e7175e124c047402f898e3b34030805d00b600bc5ff8bad091a023e41f8559108500be030805d09da107c1ff8d471a6e332c62e80bf027e00bc0048e51011d13b61fb83ff1b2507be0f783eb10e507be030805b1bc107360e683eb03dd0d9e00c800f068e0d2c08c41ef839a01842a181ef10ca07345c284ed00c2017c02e84ef171635f46658d531a6e02fc09f81af0bc60d9c6b5828f00010d9e0308367048e351c017806100be354c05680a300d2180c3028e310c862e34166858f1b3e149c0644b8d83d2099413b820b1ac6))) (q (q (ReplayFast.packedGroup 6 0x31662e18dec989f029c26f445388c2114c0594c49921a12c45964c3d895212dc47e4c378b5630a623a8b8e97db17242d880c98a1603225e8c3a11cd51b962868bd0892f199423784cf092e046c18a46dd8be21b92352c6dd0d79167e35282cb05d60b9c07b859f17da1212613c1c51a7d30566d58c0f87361212604c20f043200a21e2c5cb046e142c1e2854084df0aa41374c038ca619f2234c2c908d2165a388c3350e212fee19c85dc97db0e5428c4beb8b5e381a5f4c4c116b12f961cd847e97c713045a5462d8cc618b21e0c3c107252f761d08b6097b3112426d4bd5814e137223cc4790b61011e02381a88b8311bc26485c097a70c9c2ee4bd1846215025e7c24108152efe2e583c90a812ede199816a974f07141b244f1825213c2450c50111412e8e10e85208c9319246e14b9f8106022405080ab1dfd2e7600086ee8a0f141c108851e95ef040c24248f1896e12a425988f091f702840f38eee91e723cc25884b915ed23ce47984ad11f52e265c48750819f033c2354b938b6a38425c5c3391ba1168623685a11715088e26782229723133c6594b8f8a8214f422583cc971b03dc7084b8b9c0a12125c3c4731d3d2e161d48736881317dc2044b738086025a5b0c10b090d18ee265863a963710742434b198b9614342d84b11969a13045b049db8086033404b49d5899e132c598498393aa2d14261898293ab13042628978925b277426089e6925724ac49684c313b524ae26084c51255255e52284c1147525564aa84c112ad21ce6d5847e90d70fe41f983e71b2121962678b2c907312b459648318a0e084428e47e98b9216c23e0c04d0f370124242470d8be21c32367c2a90d9d179e26685e68ecb0b242cd46f788be181a372c2c706ed1b662e583108d27172c34946d7840e1a3e3478dac8da317a43a146cf837a0d92309c2c90c251b3622d85928d83076c27c46a985a20b9a34fc5e90b251a661028e208a8b08dc2a24693846e1502348c40500821032347c2d11c1d10ee21d846a8d0b070c0df890c89af0d0c26b45f98bf2174a33fc5530aae275232dc5530aae25a2208c41112b119163218b0909722432321c4b3096e23d231dc4cd164918ae18f830a8c430004413461f80021fa230ecb2116fe152c5bc461b82da1a3a308c5eb0bc5183623c80288c171b042e946078bde13d2301c3a30e6d180606c846a8bf3338c35f45db88f616c2228c67f06c9031e06384508b2300140b445438d1e1b3c72544f386a22a12276c3511549135e15e828889a7046c24b449b974636b2238c0010ec910e64b5855312d110460e088e687d302e473e43b584321b321b9c29706e50e1e01a8e4287070fac321436987d613b2196c5491631096e14a825a86370d04196431386563af2182c5eb1cf10426084831a85470a8c6da4045808a087a157c7cf053301f403f868e84e7081c13942938672177a13fc5a70bb5088e2de85e6844316b42a0420b8a061472001c0c1000500160998e7f02d5000e001800483df154c2a68aa083d316fc2dc85bd170107362aa854f0ab22dca0dcc0cd04fe0b320cfcde107d6150a0c2c5470aaa154c58d4183962a3b445884069805601a20bfc49b1c3503ce0f48297044502f605e842d0bf90326286802881170e243684069816e022c03440c581e63872047c44509b5023628784150ac501462f785e2801307c411d4001801200041f5805d00b60f9c5d740398c221914105403381ee3aea017c6010bcd000600483eb0012000407b802f091e00cc75d88310966023c1eb8051184d00ce004802f07c200cc000813d091e03dc75d80f700ba016c378882d02c6074c38f879b0f8100ce000802f027a0024247808f01ee00cc01c808d09de074c766871f098620b2046cebb106212cc028c339108500e6030805d0de2127c26384ef00a100ce09e848f01ee017402d81630066107c656803880a31bdc19184b30e0900e607b805b170e068c36d40338de203dc75f402f8002037c004805b02fe00bc5e581af006610ac1da842f180a048460186230832183c5fc8039030a106c5ca403382fe016c00080f700ba00bc0b18bcb00be2f740478009060e1b5c0d7805b01be014437280331c6a031405c8c0503062e52019c05f00b62f74147829917ce30240f7858f0e020c9c2ac8704805f0024279817f011e002400083d7015e028c017846b006617c41b485e280670f5c05780a3000200240bf802f08d6017c02d8bdd01be023c0f2817d033e2e5401981b90c4618a43078e2b011a02ec5f3858f1812182c12380c917a906e602d805f1d2a2f720cfc05b0307107c31d402f81be016c00c84e109de3b3460381b9086a124c01786f10c56074c34f871f09a605e45de8183097a2e5420d8c0282ff000407b817f090d064e2d385af062905fe1eb800900b60004047813702722f2c279805b01461064601817f09de372c7668c070872124c0ef8193055e2ef20bfc0af014605fa047c00100b6023c0cf813b027a2fc20cfc00900ba016c5d583e9197d05fe672846a811f1b6402d808f001205fc0e68bf082ff000402d805d011e2eac02f8bd900120f5c05780a300a2107c5c7841917da10bc1c2817f08d6067c5e082930c4608840d98bb710723332149c69108210886047805b000201745d5800901be04842478bf0833f00cc03d80df035e) (ReplayFast.packedGroup 6 0x1244352876b01ee00640078173023205e409b8d130366038471986230c62384c0b84173902a12a402e8cd3066e042c0b9813f183905ce2de88150952017c6ab805d19a601846ce84910d4a03dc0518d3f03ce063c1b08d130366038426081730c6e0df4709829706b5173e2628814877f0efc2e2849f87b60c8a1dfc815077e127c2548c811dfd127e40a8d550b9e127c1df85a7115e1b9c42185cd06a61eba373c815095637d438243bf8b9e0efc3738761015e122426e8323102a127c2d380a3098a1cac6fa870503ce309a3b0c5cf077e127c3738323108617343acc7af06a622ba373c5cf077e127c40a84c70dce1d642e385c51dc20d4c42247599d9a210a373c3bf102a12243738ee48de7018402e8d7d092632fa373c815099a173c1df849f00c2017c2e1889f0dce0ce46398d7c8dcf171c40a84cd0f661224051805d03ce3bd40e2811d1949127e40a88050646171437943bf8b9e1b9c26383bf093e3b343f5449f8b9e0efc373849f10291bce3f5849f899a202a1dfc81509821b9c40a849f0ec20efc3ac85b30b9e169c02e805b0fba1e5a1dfc3bf0de51d8637387590b66205424f85d30d8e1a0c2e885cf00be016c09b81c506ca0aa419d8c8501ee33642fc47598b9a0f6a24fc6e70f06131c40a806100ba133424f87688dcf1b9c3ac805f00ba0c9418547598ec21fbc3c183530eb11fbe40a85b3098a1b9c2e785a700ba016c6fa8dcd0e26058c1688b8c8ec31b9c2e785b30b4e017402d87610f1a1f761688df51b9a385470847878f660d443c346ed86a60d3c3f146e7902a173c2d980af0146018402f805b03ce1f7437380010fde302c2e687eb09ba1bb2605c7ef102a1f742e786e70146079c2e8805f0676302c64385c91a5a07143fc8c738a52352a5f9ccc118e62fca3f7c7dd0dce173c05181e70b66205400080af09121374030805f00b61bb426087ee8ddb00bc14d81c51a3634e45e6860b086e14a400146e78fba173c37683510dcd1f762e885cf1e0a3c1c19d87dd190a1c223eec0f70b66174c35f86630fba1e0a783c5cd10893c162e780a303ce2054057806100be122478285cb113e202c26e8709038a346c2948d389e0b12242e780a303ce174440a80af0676202c26e8709038a34ba2e7c8150b9e3b5e260885e8fbb19ec3f145cf8b9e3b5c3ee8f01902a12a44164efb80be01746ab830719a5173e3ee8f011df600bc2b6805f0fba174476b85cf00c214fa780c05f00ba18aa77fc00110223bf62d38e06905b13044164efb9dae0f6a77cc3a109091dae40a84c10ed51a9618386a500ad0f6e40a83db099a132c4164ef58e12133437847dd8e4e3bd418f87af115e0d643ee4ef59dae210c40a80af00c2017426e8ee51aff35fc660848f1b153bce1d2851a9dcb22bc26688429dc31e5426687b29daf3b5c2e286790c413b5e2e480011dae19e440e4ed78b4e11fc33c80010752152440c4ed180c2016c22d840c8bf70b4c2fd4ec58cc60b4c2d085fa902b018402d80011932205275fc06100be01742e58e1b0b5a0c525ddc5cb17753af6030805f0a7d1ab6356851e9d3b0254213438781760e1a0a9c0e302a536be2e38dae88a3114433d4e95807a01da746c3470bc53a0606c8e469cfb0b4c737c0fb1c2136861508e5e992332445f8813b197d33b65de8ced1b423272735c3a91d110ebe1d7883117460ea41ce85210a3616ac2d685a5090a040c72a802900ba38c470b4e5581060224213464786d2191a728c12b1c19390e09584a31c0a128271ac5e10b3538c6187823f0629176e6dd85da824b04941884e29857215dc2cb4ba38be236da282c5cb046e2e3a1cec50507390ebe1d78ba29c4f16b42d2830e9c4b14d42d848c386a2230a70dc5cb0a81385e30f80011c0720ac6bcc3530f25275605281e690f3275443c8b449a07380c57a44798b9a11e20f4c1e91a05356e08581d3034603142404c5181d6059a080c3490356069c0808c509a8b0edc59e4d438ae61592628c085005130ee1518c8a84d717840d542699aee17946bc414581120512133c2671ab631441358d4484cf09a4133826d189509a661d82691a8533a621f84dc991714fc6748dd498f30a74150856497430a74131438b809a146a0a2c38b005104e609c8c8b18f22e8209cc139175e05146524139827204ec5e54e0f825e0c42640cc811d99381622483ce9c072acc1a78a5e9b33362c2f28d8c9a13172c6dd85b0940734246cc48f386a2280a478c8f111e537be1888deb81de16c22edc5cd0bb53786080802885bb0b6c16e80289b770b7c170802895db0d44576402f8b6a00ba6dac2a7047536665378359144121e62668b2887b721e41ed885e88f7173423d82e10b6136566d58029020612026c7c5cd1c2d35ae04a84249ac704a41854d5997e201a462b4d518b5e0c32502c35106a628126a3cd6906c634b246fc34f11bd34261a983511421341e05381e69a0b0b841864d038b6e2ce2678c449081933ae2368e0299d3172429e4ce7825a128a672c5b50b722cea671c5b50b7629724fbc5490aa627da3a0c0010e81336e2f5874299b308141264cd780ee0932666c22f062133261c483d093af27ec2aa89d699870954769824e96fb152c5be44978b7a125a656c465081932562678c949937302417c4c9588de37ba644c9af040e27ea636c4591d59)) (q (ReplayFast.packedGroup 6 0x18c38181a7096212e442086791049069e21182e510ae02a405080830022021c00f808509861ca419e81a71caa1d3c16683a9043e099a211c0630f221eb421187b1104a15445c2889688471e443d6885700c6221c2ab88250112020c1d0842308b21e2a3d6c79100c61e8604480830aa615642a687a10e7a206c1d0842308b2130443447a18f622e14410473d8e7a018a3c8c0a1186a079c5d181e08dc70d2408a86e28f17130443846ff80c6155c2a488208d73130c394428d802e020c0108011003e0402031c0630156008400e8011003e1c54419867907a905c62f088fa825b0b1c35c406380c61c543b0889d196a346a031c06305062ee403182831ded018e0968063015602a43c587910dfe202414687a10b9608dc0b8853f058e00e23d0c12d0f160a343c886ff10120c7c0318011003e1e841638257196a087a3d0c78b113a229c2a38cb511190a363c8812d0f161bfc404831f00c6020c15e8877051a0954453888d046e151c44e46ff8f161bfa0b8c011003e172c11b887d02e10a16041808705091e463c587ac8dff1bfc3f0478b8f6e1e2c3db87a10f211ede05580a90112021c368886e8f171e2c3db834f0fcd1e2e1a883530f151e463c8880f0f751e8670087a08faf170c73847b18746395237fc35111610cf61a58eee825b32d4096833d0dfe1eb63d887e10f420d3c40442218b52088237fc7ad0dfe37fa3e8c11d18e11eb63d687d1067200440508efd00ed1f4604480831bc6109472a8403173d1eb605480ab0112021c2ee82450072159a19ec76106791e9e43484c1109d0cf6446833d114e151c44e85cb046e39c219ec12d111a22c40448087175215a444e85ab0a9620a43d682c70be238fc2cd412d825a1c5419e889d11461f5c70083510ff90cf6096833d0a96151c3d38d128f5b1eb43f047a79c021b44456880306a21f6a19ec88d11261f4470083510fed04b638a812d067a14a45d688a30f4e02a4055858119660d4c3fe433d8152007c11d80ab010e02145eb8bb5175a1604659833d17731eec76e878a975b02240438566907b02240438568838f06040e347ad86a220223d0c083010e0de41a18eec8d170d0c3454373846e15042d6830c825b1c5405480a1003a007c41e8d1b18021e8419a8339064e04b411d8bad17b60dcc3d68bc5186a079a3d6c14117fd0dce0438be103d600740968bad010a0dcc5dc47a1980202a400e801f0f5a0ce4193812d047634fc3d047ad980202a400e801f0a8e0ce4193812d04761eb469fcbad060e2f6a68dc88d0a96151c689c829114e3366044808308b61092600c087011202ac05486ff0bb217a4437ce830acd20f6055889d114633642ee8de30b8a21bc26e883d099a300266cc8a3066a0c9c3fe83530f4d2a2e2f082c10b3521b64368e930849049e07f812702cd1ab61d486ac928f251c54584c51289251e26184c1128d2b364bd84c5168d25564aa84c509862b32669c1d102161e9265ac087011239ea07cc2d701f20ba2659c87706f1328e4fb89f10a9a27ca64bc23b04990ae615c823304a931ee63d8592990f172c18a4c85862237bc3a3812e851b085c1464c7d81a207822edc5db005131ee2268da098e7093c128807506750166029805500b22eb2613c4730b9a04a42514c23899632ca60ec4731d7611fc0258796981711cc7574be79d762f4e025847e975314246a14a2786323a3a457c5731d350a5e2d38d50845314a414b822890b32bbc5358359143902de05b806a908b10f41e944f3863e08dc12740d989ea036427c426d958e13cc59d40399ce2160201ac03504da00e41c3482d98fa052c09f8cbe824304840a5813f196904865d4814117cd0386070812084c315fc1308564834f0d140d347ef9db6098a3f1c1fb19d91f761f383eb17791ece200808a8f2f038c745478380fe01f4611476b860e35223b0c5c717a51bce1a586108dcf17ac27e46a581a2079a1c6c443071a0f520abc1570d1b038c0984629825205a2311c31f06190ac606082b100d5181e15380088b430f2c6dd8d8e893f013410f44918b8a177221bc4650c0d0f2e28583cb0a810f6e08a8850877b08dc2e583b98a1214f2147c341051d0e161a0821b051d0d6e18b8e0a851f0c5c7474003851e000a19bc08501b238e2115ca250982289a100c42f070a0ee20f6c2630402158a0b9c3071a9505c610f825082770e842d0411f8b72384a079c0f3015e137440a806100be01740b881730b6a0d6c6fe86bd077a133419b8d9d1aae334c63d8efb052e124429480df036e04ec08f81ed04550ef60b9817106b603cc05784dd07b60004030805f00ba016c6ce8d5719a6301c64b802f0a5210dc1de80df036e04ec3468dd702410d6e780817382e205cc24f884282e720542668323098221620b8ced7102903ce07b80f30f0621140b8817306b6127c457435b908a16e470987e282e72054030805d095212ac457870906460574246848b09ca328a0b8c0f3108a0efc40a805d00b605c425484ab115e1c24763810b1b9a05a20b8c0f3108a02bc26e86f302e103ce40a882d07b60c8c05784dd01e62164260881482e3018402e8d7e81e71dac2de881501ee018402f805d0032003c2548d9d1aae334c24886a502e205f408c8179026e344c71986291c5603cc2fc41718b7a2054254805f1aae017466980611b3a) (q (ReplayFast.packedGroup 6 0xd44727895e87cb12244a0867719c20f94652467786c60d4c09089331cca173414f8314898f0d2c2d985e106860d1c17486770142028c27785e108e623cc75d80f70232379407384c711d63b3c2e688a11cc5131e23984c70bc212746e38869114225044a7894d06a600bc2b789330a62252a450c2d306a22e4c4af45b38bc20d2c06c867709f10f961a983e485d32544169847311e63aec07b811905d2038c07386690d8e16cc7678dc7133236b4708893f0b6e264c1e488a112da155c4c645b38b6617142e98998916711cc6e1847e884722cc45e835111690b961728422973715244f349d7869e29323d6c7ad1d7524a62628948924f249c1a889288cff19fc4eb4b7d86a20d3c49f4b778bc2371a5b8cb711a42161c69e4b718b1616146924b198b5a0c3a55fc3271cf114c62988314951315b415485948127024c08c4a698ac216c2475c5c51cf2307425141c3921e23ac0e188b88e7b000460647298e521cf232dc65b131128de23784cf0929286643c8b5a941b03fc0868028838f06b40e3429b83760a6a2f3c5bd0bcd203e0ed8bb6844f036c11346c18be61b02233c467101d280e2708690865b036c19642618a1a098205bc02b016d05660ac86a4879717241e541e98ba207a23c1c07b0f0523ce2398be691df0b846f748df8b8614f2381c5bd192907a62da81e887f70b7c58c408b9baa022c21243f58e0609521efc0491bf5071e05c81c681c306cc070435d82be0a3214dc29b06b90e0e1c183df07f60fd41f68bfc87f736441fd8bf487bf0f7c6c948d18226040c06448cf9d321642462c10f1d75230e1938dd08d93103c364840c89a711b426987b6915b04341d38482914f04bc0718e6c91470e6423f489d821605aa44bc31f07e118ae11b862a91270ce46f1488d98163aec239864908fd1106153825487bf0f7c6cd42278882089a443c5c9094522061a186dc90ef140c77983ae90e315a42b182a50b0121be2f98eb690d331ec2cd464989ea192427c485f8946038c67348598b8a2fea0a7c05500a6053a42bc4b71bf9214e63f8dfc909f12cc6fe484b8f2214f2420c4a900ad068e06281a285770aec2f8837a8b7f15542a98b22827f04fc0a08b948b4713fc2df85a290670e8c290439187220f32344c0a503bd193e0ac830a84b70d3c1ac8abe84031a2410041eb83d6193c12d482d81420792306c22f1b1d03a6074860c8c2b18543154829864a20a2031c32f021e12042d7847508ee018a316c0fb029a18b46f8431d863a382a414c2371ac5206e5028a14883b15a420e8286839b21e45b741838306073440d85570aa22dc240dc1cd10362dda410c07504ad206e28981cd16f902360138263054a0232149c5e9052515de23984750a0915d62bb8574902f0eac242435b86820a3c024835a807f012401f81668d2316e42db85bb0b6a16cc42f8b471656290c5aa8863102e1a447108737009a08dc10883cb005236ec0958e308d2316d45a785b510c616dc5aa85bb148616e4595885f0b6608dc1e58557160e0f2423286e50a821a447288028902f16d45ac85b716aa16ec52182370b6a16dc5aa85b9165616cc2a98559169e2c1c1e4887c90270d1c1098a26901f076427b4803804a005408c47fd88b210a23fbc7b71df11fa62c285871add1f6e3db84808f930e84214414999221f2463a814917551f260a1813d17351eee6ee84dc8f6f169c2d7830e87e317cc1a28eb087bf0f7c1f88bfe8dff20b437f47b185a239ba3d6c0f71c251e9e1a48ea48f43305401447918b5a16941864721842e388219ec33d0e420d4c1ac88d086f70d141bd432d8542163c166418586820d6a0c1c183065a061458f44478b02111c2b4478b802202ca3bdc32506e9147e281851e8c9b036c32645318a6214e42d8452f8a5e3892326c2a11c8d08a600a8076844f163c235400b860e14a41f584930452002c113461584860dd2063c589018d03b60768dea852b01fc14a8614844b193411243e58f92394c76442c98592166c06a825687bf0f7c5fc83e51b2d0f7e1ec83df18091dd6038840e8edf26342618b4e89db13b4573474f90b22ab41a78a588e7b2954574834f154d1ca63948a1b06b229a2394c3530e4b0d44505472390b20d4c1a88a0c8e430cf446f88ee8e07002412b433d867a233a37fcd2d1782050c65046b99406340a211ca1906b2299a0a5c1430292052c63743e99b763b0a1dcc57307710cf646188c485cb0d441a98a08851b035474a426786a623ca0d3ca89146e0d3c565416383020fa2031cc0905f900861f78d9a802332d4008401788e61fa2008c011010e2ea466c80208023018c3d0801700221ae2042c16b1d2e058a008c011002e020c04281a70346074c3c541a782160042080c23704a9008603186ff103615444404017802e018c0448cb517a2213c2ab8812802f018c39e88570ab21534409860310a5004665a826700c61cf400885530d72069c211828c8023069c211801701060084008801f05ca040439242e584ce130c39e41a784ce069c031877b0aa61dd2133c423034e005c04180210022007c13382e502021c84260833c85cb1dbc2608c350ee1069e0d38cd905c90cf661a872285cb069c1728813098230d440b42e5834e018c2ab8c35196a1e9a133c4c5098630d442541a7996a018c0d385590aa6206c1d08e54834f) (ReplayFast.packedGroup 6 0x15bc3c687f905b2321a23cc49319a902fe30f805b08b202fa235c7ff08d6116c30f446b80b602fa023c04b008d059e1998166886716e42dd8794885b2c342aa8b6a82cf016c02e81668637043c751831a88570e947444423804a006410083b5144d0fa62c2858b1ae10f96557855514f500861ee8020879f01ec0408c2a86cf11e42ed430f88ca1012184caaf15e20d445c1430595462b941a88b7885d339f44f940bd9b521592034c0bd00d2254214ac86516c5031e21680c6851736942c38d6c84fb2e045c1854716f5099606d846a841b12244788b0d095623da100c31910a107ae2d7847508ee30243d341d991e2240c57e84b51661071e2d485ad0a7906d61028e4a8367097c101416f88ee046209fc95f129e0d444cc409388ee024a06ec4c313c1016626189dc806700cc02c834b16ee260a019c05906860d2c019895481b311cc23f8c2702c6302a019c0d902de0374262834f00b2154401984b906a22934489882916d100ce019813f01b203742628e1309861a4206ec16f00b20d2c06e813f0066036433d86690d8e05bc02c834b109e1304566416f869605bc26286790982258a0b7c16f00b20d2c0d984c31dd225920d9c16f00b23ba457f416f80b20d2c0b781af92fa130c59f41818ae61b320b7c059069615240b7897f09862d020b7c01102de25942618afe82df11cc2e488151d223aec1cc83a707921b9425180e30051058e1c48e0482bb11cc75d8c271d9628320aac26714f904fe02c834b068e24aa073cdbb005214443a340dd8aae15444be872112fd03661a5894700b301640aa834f00b205541a58353035d01660aa805906960374073405980b2117c06c40ff82822e5a06cca8b00b102d62f0843d1c3101662f080591d222234613838909aa02d433c83ce816b20a402cc0b502aa01641a5834701b20d444798ebb02320b8407185cd1d9e03fc21188bc81ff11cc2e680ff133212e433c896c81ff130c5ad8b590a6215345aa40d98bc22afa05ac5e1157e0d2c385815d064a03642f080b509fa05742e6834b068e11cc4798ebb1d2230744018ecf1b7614c46e040d98b9a2f7a05ac34b0686036405180b503bd03d62d685ab025603d206cc16303b20d0c06c834b1d0a05742e683470bc211cc4798ebb1d223074251880301fe36ec4348531027e05bc0f78180835f2a54261895083032aa42a48aa282df2abc55585471549058e1a5834303be0c940ae40d9869605741a185e1064a03620aec15d0b9a0d2c1a38c1111e63aec40181191b76038c187415d86960d1c09485cd11e63aec7488bdf163203fe23d8747023203fc6dd415586860d2c727815502ba19e45c389530aae25620aec4c30cf22e1c55a8557159d05564af84c315a904fe2d28bdf08e63ba475380e30942381470640ff8712309a070c57f1d3502fe030840d0c3d02d609485cd00be018425185af09e1016605a85e100b213d427e84d5017e04a42e681d911e63aec7488bdf184e05741c4878b019702a41f440bf816a178402c84fd06960d1c1a180bf19620c1205fc5e109fa05dc05f80e1140226ec0658a6e81c30384073ca07098624ca070c353138a2acc065c2d10b76032a05fc0bf069e02fc06ec3511486130c49f40bf817e288c51089b50b6a1eb2065c0331c2102fe6588d0100d20d640b78ad6817b01a473140b9841a0854014406996fa01a44b04059816a04dc1a583470bc2099475d888d1d221f54277841f00b230740aa8d011a5a315c0c08d5880b33a4420c85e1111a13bc75d87d511e6138402c815f1a023a4427088f31d76178444684ef083201640af841f18ae178475d815f111a13bc09b84e1091232fc07086250c7e071c696406986b224d202cc41f08e604dc24480b9017a221c6138059017e03845d78ca5030201a205fc6251bae18fc30481c71d0e2f2a02cc1b500b230e460c8c63172a317407080bf085e189413e8295188636a462540bd81fe11cc2448061093a37041c480cb02d203fc09b80dd141a07ec76d80bc81bb007c04382e3061202f605e8c19189607ac62140bd836a02f45d78ca50056058a05ec0e10c4a18fc0e38d1d03d6346205cc169083e1f5407f8473026e32746708d0d185e2ef40d780b9005602f424e8dc10712018406e80e7003e0b8c1848cec81cf04dc3f18a0c81bb11cc065c01117d902f65de84891a161f7410040b586960d1c1a185e104ca0ba44798ebb1d2204641b388030046007407180e701ca037464e80b5083e04fc617818919c102d602a88f308e613d427e8d0f09aa1a2439780cb1cbe02d40688c2f19f22ef414881b7005619e42fe80bd08563454685852d079d03761a1834b04ca0d1c1748ebb06ce03742f088f30232038c09f84f5003a039c6e388690cf22e1c0c181ad8a12005a09fcdbf1165037675d88f30232039c07180dd003a3a4423984890bc213f420c8dbd083e131c6e0852d08a60a2c09f8ca51a762f2c61c805503660f94375413f80fa06040d68c1918c631a45ca813f086602fc71b44c79d2213f420f8ebb11e60464071847311d63b3c2e6833b1dcd108e261890a87cb10bc2198d371a8214b46e042e986960d1c1a182e9124e24c206cc0d903be13e2174c34b0b6605dc2f08343068e0ba421184c709fa11cc23f88f31d7636f407b83670232007407180e707ca19ec33486c71bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x3782015c5ef1be5006e071812e800703b409740018006000419a80031ba6000600d85db0001006e1d08000803317cc34a400f8be636da000c003001e0d146e28003003610c4310801b00060b1c07980010e02156437740018002205431084b700ba017c185879300be017424e400f81e6003c14086da801f00ac007800308e6006400d82c700c2017425185a90b9237a40c140198006003c195802b01e6028c030805d00b63b3437f81e109de1032007c00f003203cc08c8ebb005703cc01580bf001e006408c80ff016e03cc00d8003058e1c0409e8b9c817f003c00c80f30056046405f869b173902fe05b8003063e10cc00d836d001e0064079802b023202fc0a48794817f017402d81490e3e1da43d880fb017d05262588166816f003c00c80f30056046400d8003057a0174382872b10861df407d80b702920c7c31088330f5e32343e8414981e61c1407fc05d00b6052205bc01b0006091c1b58c768057006c00182c700c2017c195802b06263acc11080b70036000c195834100560c0402f80611d66088407f402b80060cac00d802b070a0a3c5dd80ff0036000c16380b7914a14c4444402b81e6003c001832b0146006c15e809700c2017402d800102e61c1442187af0c42047465d8bab182600ac05b86050d0e0e8465c8381072d05ce079800300360b1c0b983bb039e1c0409ec13d0aa61bea0e7c0f30776006c00182c7096220fc09e8553106905ce21980010ba61b142ff81730f261c4c26385ce82e703cc001832b02e61bc402e8307197d05ce07b80030656017402d86ff00be06f40b9814c82cf000c02e805b02920db409c40ff8436000c163816701fe15fc0b3c5490aa62252079c0f3021e059a07fc003058e086c44140f38b660efc07f401b8036000c02f805b0666095200dc0f306f6016c02f825100c2102c00d83a3039e127a079c37b01e6000c02f805b0032003c1288255040a0c7c000862108e21e4c34783bb19023b3475d8119068a37221dfc333000503ce20380f286f7000c02f805b065609520e7c0031bbe16ca090c20509e103ce07981cf0c423aec02d8003101e0efc1dd800300be016c0008b9d08e220440908793063e093441587bd040a214a090c5b90002000c2f987b1023a1c74090837a877f000c2f9834106560dda0e7c0f3000617cc02f805b09fa075c0e7825487770eec25c84ad0de10eee37784b11021073e0018019001e1d7a079c003102a073c000862106660c7c1958b9d0f2603cc23884b70b7611cc1688b8d0002000c18f87930b760ccc5ce84b7065611c43d8871d090a0eec1d484f110321b5c3a043bb80060ccc5ce84b700020c7c3c9832b08e2081434743a586820e5675182fa82cf059c00141cf80be016c12a41c9815a0bfa0a5c4cd1b1502660e78099039104f6030805b0dc1048600181bd03ae18b438e40ff8006017402d81db02d102fe0a580ff027902be3cc8dec815b16bc242400b838a13aa001c0030016017c030853f017e02bc056803908d6172c3ac858b091e11ac056806100be14fc05780390b960cec2e4839511521c0441f84b102410e562e480610002016c1ca83bb1022102c2a983a510690eee2c5806100b612c464c8b9c872b17242e581210aa6223c191c21b0415048602f80610a7e15b405f805b005e0d4c1df8ee10645002e00181210016048444f80bf07760d4c3d1400b80b60184000881d081622541d1856f10fd000e090858b091e0004030805b072a002c415889f0e12102c206861f1d7a163c20c800280170484000800b0c3e20741dfc001017e0d4c75f8792801704842c580010146018402f805d00b620540f38ed10c422e7439e881d096e14fc6418ca5179634dc2b6802f086a002a001c58b0146079c40a8121000202fc0e28003096e12ac6a6400380c2016c6418bcb1a6e34ec691842f00050e560008e77103a187c1df4121891e000409083950bd2175c2e284ff1056187c19880f289ff04841ca85e90bae171c2478001017e0efc30f8d78872b048431f80bf072a223c1dd83530f390e560908395064e123a1cac0bf0a8e22a41a987a8824318fc2fe858b000202fc05680a300ba016c4138705111213fc1ca81c5102a187c1668b89024113fe02d8001104e148c02f84ff04a2084c2a388a50c3e16ca27fc2c10ade22921cac88909fe016c0308001104e103405680a300be0e5434e8250872b22243a8805b00c20004413840d08160e5405f82050a321aac341827708b6229209ec05d00b6052c5d2813d173118fe030805b0dc218fa1dfcdff06620efa31fc5fd000202fc31083bb1c0517f62a4863f0a9a17f231fc549000218fc2ed8e89103118fe2a4858b0c7e2e741d286fa8c7f162c05f80a300c219dc30f881503ce12dc0e2863f190519de00083a9103118fe2948d368c3f018402d8cac8bfb0004030805b10461b8444145db80c2016c20545b3990203ca2c5c48f064a327c70b457f8a9a21fa2b7c5530a63151c44c41a3834637d2191c323081913c61a5881e898f1164203c06100b60e84203449d82e632fa247c48f0dda02fa247c0bf18221e1a244c5ef1d1911ee08a8349090a16bc17d430780c2017c3b58307091e352a235c06100be1f5a05fc0bf10150c8e22c8814817f11ac05f8815015e017c02e8c810fd603cc26e84cd06462014254802f1df6) (ReplayFast.packedGroup 6 0x39f42ed89d280b30c7c11b85cb00220f142c581c700b20b3c2588494859f0c7c11b85b90b960c341678e6f0929071e2e5898d116e25cc25884cf038d01be08d855903de01bc24c816b8b9608dc18f812503b600441e2816100ea16ac12983df02d5046e0f7811b0a6325bc2618b24823715640f7811b093313fc4b3446792b2130c567411b83de01bc2118467023612c445b84958986241208dc3c5046e16e42e5801100ae1af433283730236120423f83a7048e1e5c18a411b8b9611b42d585af1c360c541d8811b0931119e11b85cb05b20c641864423878a08dc2e58011064a01d4092810104a602e411c82cd189e119a11cc5cb04710c1618c837284730a84425412585c204920f7c23900de07bc44b830483df15345ba88970a9a2b8c1a881ee847301bc44b830500de225c2ac85d1047218b21dfc35114e908e60378107047208dc2e583bf15862ba42dc84b11b621af42118ace877f01bc0838239077e08dc24a84b109770d4454044958b6a172c6fe83510d7a2a0454684238cca125c51b83b104410efe03781070472004459a85b9096236c435e8665169e11bc1d0869b08b2381c657840f080a044c0a489ab00e60ec42148261055a0b3424a8195097633e211cc91b11ce0d4446b4107877e0c940e982370b9600441e2807502d6041c1238e6080df06bc0378b5f0b6615345ae812100de06bc5af854d16ba04244f385b3078a172c11b8011165a08e456c831f008a2d8c54b890d096236c442986bd040a094c59f8071048e125a11cc06f16c608061a88a96839f08e470d41098b9604241a482d9002208042118319144e08dc0e78311079604ba037c06f17c50efe0858453090104860088612823f0d44551406f835e11ac2a6806f09822d22037c11f063e1564037812109822c02090c2370c0901be11b811f063e01bc2ac81af0ba2048412d81ab15f1048609084c1164904862ac8531024224b20d5c5cb03561682090c2370b960c7c0908aa7099a071e01781ab8ada212a090c5b9078a08dc2e58011063e174c35f86631c9608141298071048e0c32037c11f0a9a15640d781210952187c0e8832100de011457c41218ba204845ee818282430744190806f0241011611b85cb068a074419080750202094c15e81610b5614343618045020e06aa0b0c32100ea15f2090c559024213044ee406f846e172c0088129077e041c0378160824308dc2e585d1038e0814129807504b6048457c41c7838e2cd44298a80838f08dc2e588410d7e198c7258aa7024316842b681c71cc1047e2a681af0c4207bc4f88ae3023e245425b81c502422ccc33bc5d10c9b19e40c141218a9a16e4420860b0d7e0aa41568663024226a208fc54d064a37dc59984a90ba2060c03a85b91082047c35f80f70cc6392c10282570552182c0de816a8c870f7c242463f89822b3a310c559035e1884192863f0c86130456784c106a22a32321c5590a622a9c4fa8ae91236071432186791669190e2dc88410c161afc15482ad0cc626ac090c1211c9518862ac862106e618fe2e8862d81fe096c1a88ab686e708dc18585cb1a0a0dcc1e4812e8c4308dc0d782971be914c62e880110a6212dc25488fd0c27184c2df461f9bee2cca309c40d1d7518163c885be8bfb08dc2e585db85b20c322c5c2d9030a162c07183108b9f23bc70745bf846e2efa2bec5cb046e040429e82b70afa004412a82c5016516ce584857f8ab22d7a0d7c57f035d168626684a9005d162e106828e8aff131426089728a3305245f2437f86660fc215fc33306fd075e2b98ec0819b03340eb82bf0a31102e20587808aef17c42bac2c71cb50afe1ac82be8a33033458384c312d908ae0ed878083af1464066c0cd03ae08ac1ac8a73098229c20ebcb0f09822c1a066c155019a17c40eb87488adf29ec51783591645033606680ff06b2096a263c6e3022a15ba221c095098d0dfe2f9837e819b0334514425b962e16fc590415582aa284c0aa825b14c1099e2be882f08863a6a0aac155069e099c518456f83d61202299c149090114c658a86431611148e2618b028a3324dc2618a24857f250c2618a70856b0ad415f80b289ff130c58044ef814a0792263c48108ee38740d444a3962a23d42588af8893b3b6c076448f8f4a1b3c27840ed869603b2069c25301a6093a238c253049e0104069c0d300ed03fe07f8a7a88d7045410044418542110222bc40d0a79114e2d585768867356c08581d3090e107c27e436d858a0db2218c1dd09f90006000884886cf00041b3415d80020572073c00101cd0f7e00083de83d700040f540b9800202e2217c0011419032e00080ca881b0004468440b800221a2203c0010c25018e000806281d3000407440c9800203221dfc0010b410aee00082ba877700042ba43b5800238ea1cbc0010c990e1600087a087030004684437b80023a9a1b6c00114c90cde000887286270004740414580020512183c0011b290b7600082dc850300042294247800236ea106c001181107660008e5e839f00041da417380023992059c0010165059e0008456805300040144149800236aa09ec001012a1e946578e9d066e06a207fca750aa629e2079c1d30f4903b604a8286819b28b42a98a2e817f02540d440b798f2033416640a38b620186000853280bf000464d405d841a076202dc0010222)) (q (ReplayFast.packedGroup 6 0x80456c402f827600bc2608b4e805f00bc0f485510276016404284bb0952133402b83510b421b1436387cf0f9a235c1aa83570d461a0c0e2800b018e0d92042c05903d2154409d8679077d016609d82b90c7d00be01781e90b6e04ec02c808501b20c9425d84cd00ae1af46fa866509a5036625484ba810b00bc09d83511251016615c808500b20362017c1e90aa204ec15c802f07722ada0f4c13b010a2a8409d808516ea021415c835115c5068e1cc83068277152415c808502762a6456d835116d104ee1e182cf0a9202140d1891f155a12dc33c81e90ba61afc09d89f906320f6c26289928277198c09d83728347152404281a3096e12a433c88fe8347068c2da80850a9212fc2ab802f06a237f43e988d908b619e41d086c5038a0c845418caf0d46182c26685a1133a13ac1558357018d068e2a482b9010a23a453581a313960c641ed84c512b5068e25b85b510a6215c28a81a2878700bc16783b988b60e84756432186420d4454c432186a213144a5431386a22a0a167c0850a92155c15c8ab9163a0d4453b42b9805e17c42ba82b9005e0c7c16386dd06ea0b3c1a286b685730ee401782c706420dd418982b9054e193a189c011059e0c4c1ba43b99d8200ba14ac295167d0c460a9830a860b14442b242e98be216520f6c1ed0acd0b3e2f88e3506ed0b162b9859285630e9c3ba425b80860a2211cc5ab0a1612040e3c117038d08260ec848108fe0e6c21741d988ea052421783ab090d05ae28685ab0a16059e2178480824f2f4c240411b805e043600881078bde117c20586f68193137c27a404586320112042c02f0b9608dc1dc4045846e172c682812f061500be0228677005d01662398011064a01d46138df7024e22b431483c7078600a427781d9045e0952022c5d1005e01642ab8553046e046c1628523087100be02c85490aa60324017810d131d00be0648059010a01642a980c90a92339459b802f123a12c40228aa8805f01642a980c90a9217440c1802f064a01d4083898f0a92154c086c4c316a1041e0e9889c808b011402b40ff82ce10c405940458d7e1af433180448193041c06480ff046e172c02c855301ba0b6418c88a70621041e064802f00b21744008810702d6018c33f4107846e172c211867f05b23982064c0ff00b2154c08380ff00b2154c67280c9096203ec2a98e130213130c54840c9819201642a9810901fd0326064802f01fe01642a9855702d6148a064c0ff00b203242a9810789862c9a064c0590aa600bc07f80c9020e12c4084410780b2154c01780ff0192041c2618ad2820f03fc02c855319ca155c02b86c50bfe042407d81bf020d04262618906820f17e430581510412081c14882b0819308dc2e58011064a04942118453090211fc08680c90a0a0e2470d40ff846e172c01780590aa6004407f831f0212041c44b865b125e0f142c54109912e25c2083c10701fe0c7c01780590aa6042425883f11171042607f80590aa600bc6728897129a25dc23783730d7e37f44cb410781fe00bc02c85570ba205ac21c837f005d03fe02c80ff0aa609b207fc0590aa6041c07f865b117236c435f86bd0cc60424182892e8213154c45c84b10b7201144a640ff846e172c02c85530ba2004408480ff0cfe23041e284b11b621af417489e1092e27f207fc0590aa6155c2e8823904b62aec1a880fe847316e42a9823909620b3c483856d08de0f2c5c8892287971b4c46d83738cc60b4c72585150d6908e61e2823700220ba42dc85cb0aa6015c35f86bd0cc601145488497156101167098ceb008905860a98480820f00bc083802f00b2154c211865a808b392c28a85fa805f01642a48553005e01145b2408588d627da022c0590a92154c2608b50805f01642a985570ba200bc585825b15f60114262865a808b08dc2e580110b42114c2b68457090100be02c8553008a047c01785cb002208dc1e28085165e243c2dc8161063e162c54d8e7d13d505862dc8553121e155c56e8db1037e1b1430585ff05220dcc18c89eb01f617e40a88209040e0ac2042c4c5005d01162e58011046e0f141928075024a040412982390172011425282cd01b60214756847d07bd01162e5823702c216b4311402f808a06ac01742e98b5e091c1d38ea883570c7c001c5cb046e18ac3c88002805f06ac02c8553008a00bc4ae8351129900be02c8553023e37f435e8db3059e15b40178add0bce2b1a167c2370b96004429e81ef8b5606e62068480805f047c01783511536133454241ab80b2154c5f48b6c83471afc35e83a11d89047e08f8b2f0962243a08fc4b709522402022c23700b2154c1928045130225c40d58996808b172c11b8325024a00441e2807504a602e40808239008a06e4252810b034501162e58237064a049400883c500ea094c106804480b301642e8864d059e01642e6801103de2c4c11b83cb092a2624414891709722de42da82e9023e2b92174c237063e162c1748aa2892b08dc1628058859f12540f7855909fe0b3c24ac67700b10b3e02c855903de259c11b82c5879600442398ebb11e610341c041ef80b2046e28485be80b307bc02c811b1311071e08280288237130c5a540598a9a01640f789870a9a130c5a4406f83ba0c7c162837480b307bc29885b90236172c2ac81ef0ba208dc18f806f00b2259c07f88f50946) (q (ReplayFast.packedGroup 6 0x86410782f70a650dde1bb82fd173e12a202cc0590c0110de21d842686ef10dc0878117020a0ddc069445798f21102146c5f7051a10a21bbcda906ee159c1538604886f01b42f084371c42017c06683210d7111064ed82cd01b610a21d2c2ef035902a603080a9010e159a0fcc0b1014e181416681f904990e561508db5049d0e4e09382a107260a9c1264341851a13f2155c50f011b02341a0406d80da0aac23d806c86372a7c4eb8ae0824f02940538580815301842ae80a9024d0a8615082cc843b11042c0821d07e9069e0d3881b06b22814531402190d600846cb83e31b250bee1f7802b8ae600aa14fc257053e094a152c569054a158a036c06d021e0e5213ec31b04f90be626f84f6852b1ca41e386b883bf0a545a784c116c501b60ef8219041e01b4178c011029101b603681df05e20bec10780111146071a178c5af05e212020efc06d17d60be2036c1df0bb201b40508457041e0e921f4c4970c29077e1f4805f0142077c77584998dfe0cf224bc5590aae245a055ceeb0156078c26d849717e63bdc3e58edf0fcd125e37c84c10de9115e27782f887d30fa417c87330b5e0b6c5f2849887ff02c410e43f3878a152c39443ef97521424457857318750fa61078219074b14642dd4393859a325a1b3c5f50bc50c6e733854d0aa62dd202fc31b00bd0cae28783408623098c302405f8656017c1d2428386220dd20f2c83d06cd049e287856703ee160202fc32b00be0a0c2fe81e505e2016c1d08e07024e169c2d584750156173c1ea8bce868310542b442838cf2016a02fc28303ca083c195805b0682017c08288a30931073643c81cd1432132459e436989822d4a0f2c32b0b79016e195805b1dc60d04755836908ae0d040f2818286ef2e7c030436988ae0b640d6805a860339cc250408381060ffc1f983f917ed09e6323836904f10b766688cc5175d0aae3718115092d020e2fd83ef07ee301202dc05b0656020a11dcaa316f20d6452841eb8b5e11d40e382fe81070c6c1a080830bb20284093408386823aac1a0808303d608ec1478de705060e6c16e423b8106083c11d8283030a21bc309423b8682020c10781eb073616ea041c3e90682020c1478de70602095c12982830b5e0b6c08b82b70b7614e411d408386360d0410c820f0c3e0aac1bb80830112017c23f437786ee0fd42f981e0810709541c98083084d0e4e0c281050682017c2dd8061072614dc2b142ab8c3e0954107821907d20c6c1a0810105560a0c02f85bb0a73105428483930a7214dc3f7856a8c3f083c10c83410c3e022420a85ba8c3f390421343e984260fa22dec28f0b7918564908555123116f6141812680bb16f402e41e183c20dd22ddc2dd0b75184e1cd8b9f038d16f647885bc8a53184c29385291b01184e6a485251a9d18162238564854b0a9413145678aca159c04480608bf7365c1fe8bf88a6f14dc76a45db9b961ada0f0c0a503c1099621e82648bb33b4c03b81170601125e1cd84968b7b16f425a84a7120516f648884af1661049e1a081268b77071c17d45b98a9e24522dbc11d149510de2e183310bb10ba665a83a905d10c3e62784f682ff11fc21b817f061d1186711809708c213f22dac93b098628e22d9c08701060a1a079c10b01e5037606e892e8a0f028405482cc83b332d41d48e9f0a0e07622d0c5e10865125e24b82fa8b172e1c53f457d837e13fa1bdc11302060dea05cc10301710a7e14f823a830f061c13b44ff92ba07144c0441189fe1a142088ad8871f0f441c7847e892f16bc24b45758b7a28da1e7c07d079d14c62dd87b08a2b0c7c30a450b8d1a04c4282c477090913fe4ac88b7038a25f202dc1150dc60cac02d44f597ca071a277c5af17ca0b72275c5a71851134e61a8062841b16bc23b8475041a0bf225dc4c500d112de51f84c11491115e1a0832b0506049e02f847f024e1204082839b08ad12c656684c1098626120f5c21900960c0202dc1eb00b512a62d78c0f092d128e49e84c3147512660e3820d0601016e607805a892f0b6c0e3881705b9017e19583410b5e11dc23a805e87d30af412b428b87d20a2a24ac231049e094c101829d00e60b32237cc3d1891118e48684c5116d115e16e805e88ab00bc528854914ad0afe1a182bd057d10e62628972886326042618b42884713042628976881b16e42dd8a32881716e42dd8a34881300442d386e502910b461688a0e87b714fc29e87b310750f2e0248486879305241e4811900520e6400043c98902228c21743c78a920f1214ac63b05290f16391874e85d316ac57b837a80af116c33c83a100ae2f42004c2c704ae095400482a705d10f0e6fb81118b920f24239885f1d75016e0888219041e016a088c3490c4e0c0408882dc80b70d2402d82dd05f50ee6199882082370ea408d439f873a0c1a11cc0170a1a08e21b9c5d101990d5e572835714a10d9662784fa86af0d3c551415b82b612021aac47317ca10bc75d43218aae1ca2167cb6306b22a5a15cc93d098a2912155c0a5046a330a10ec0a7059900be735802e82373ae429081030235080623b816683d30e7c23f41e58436289a0b3c21d042200a209dc14902cd046e1ce80110a3616ac2d2864281b3173472140c789922da2042c46308aa02ca02cc0a703c900be08d802e80af0e342048428805f04ec0178b630572) (ReplayFast.packedGroup 6 0xdcc03480610a9204f40a2834f151e130454c413d8a92130c568406980ae01a2030c55300ae018450f8a5d06a2283a030c5570a260dcc0a2813c80af154c2ab80570a2605946ef806082cb17c416186b306e5015e0b285530a26155c03085f106e6060402b41658aae144c2f9837308b20e8424387fd056211820a2c3a102fd04f62da84c5098224e2066c5ef0e0e033445785730a1208f4645413985a60b42090c5490aa6328c22a86d7135903fe4d886d714b9032e2f985cd1d2223cc75d83990232008c00e80e3015a032c26a80fe822f0b1c279410f869604f2082c47517c903d60008c7281d30d2c22140d980021b0a069c1210785033623282c4815316ac1bd8484811b1414097406d9d7623cc239880301b20462031c1db0ef5017e0ee83ba808b097c20e40418d362e7c0a44001808201142e4800105b20c6411b830c808b010402283311ba10116000846b00be01147818062808b0004022804180021d840204061884610c2020c4c7011a045c082806d118a00042e6804105b20c6402f8061186a1d52046cebb00db0004409804100ae0c640668105022e043c036820f0119010e6a28b2280830004020804305b21d1c082811704c1010e00082d906323ad4107821903ca02a40bb80f48083033400083191026043c082811700860984036820f00810336000831905b63ad205eccf10d9101860308c850b6208bc17840b589da2dea056c02901d2038c250406d808601b2046c22f01a501b6030828c80bf00bc0004043907a04bc71340419d6a043c08b82d9011a071c1178c851dfa034a000c3230086000424480408087017c000804100da0cc435c872905f60f1a020c05f0002010c10982c10082012c04a84ba80970b9418d4043898e0004021805700da0cc44c1805f00da0cc419080cc8087000445785730e2a0fbc209845b08d238a405940018646017c03683310d7201b41988001008615342a4823a808709f40218aa906b2295a021c553149e0d64550403d8096010c3fe4001807a1a6c00040978a121594151853c80e7036c116403d822a01b417982ed05ea0004198807300be0e8401e842108521c5420a85f7012e071a039c06d066201cc02f82f3007a0002039c001074201ca050c34f128d01ce2078000807b11641b3400180da0cc40c1806d065e01cc000824b0492091401d803d00830d1c144403d807a01042d485091d7602345c7404185fe178405080411b7a01dc75d80d106c902862848ebb09d6121201ec03d1bb20bb41ae8077014e028411c82f8812f142411881b2809f08c41284001812e3a8c036833100e6025c75d80cd0002013c75d87b30a12120405585a7083208fc11a853b105e0bfc1a382a31d05013e0368ebb090202ac0cf85a70b5e08fc1c880b505fd000628484850b4e11d45c78231047e08d40e483470e2a099c1518001079a1594741804f08360e0a04bc05f0a1201b419880cd05ea0bb41798117020a06b4056847d0b6202f40cf841f02721c54143825f012d04e60a2813904a105162848231054614d40a2856a82730cb429f40bd9baa14b474d40ad80da0bb40d68331019a020c13c847f087a169c1c8409783d613d2039c06d0662060c0368073048a025c17980ab89023aec2d38c3680e7131c02f806d06620cbc0f18073012f017c036833106cd01ce1798ebb0902017423b833d026204e2036c09700e6134c0368097021e017c1a480ab1dd620b40b240ab812e043c1064097815a0e840398097015630d410640ab80be01b40398097015a0d242f080bd01560832056c487012f07e41d080730d5e01b42f08073015a0bdc0fc804b03fa043404b41fd90620b2403b829e812f07e4025806d05ee01cc2f08097059201da04bc1f900da033402582f7015a01cc1a383490bc20b2414f825708e2025c0138da903fa21b40cf82270ac907e60368073015a0d1c1a4805700be01b417b8521015a0fcc0aa40ad80da17841a38073015a0444284857317520b1415183da8193010403b40bd808236f43b28076815b01b41a383ef00e701cc1d080c880e701b403982f7015901ce10e820300e6032403683470692093c03682ef043a0d1c1a4805f022e041423f80bd0b5607e2127c5f70ff901ce03980ac8407098c17e40ad815a1214107821905e101ce03682f705de0874064805f068e0d247488117021e11fc0f1868d0b560bc424c85f700e6093c1018426817b02a405e424f845a1594151824e84c31444054421d8e2a0874130820f04320002130c21d015908b663c82cc843b01b41a382f700be03241778509092a1c5404681c683f307e4438822d04c102f61888c790179086e05a83d28193087410d806d05ee03242f0818304fe120216dc20f043211ea05ec393017a0932146c08d005109862b282a308ae0932116c55b0726080e2af8447045a080a10ec0c906ee01b41a3805f04c60bf408b810f04c2034c14f821d1b520c12131c06d068e017c2d682db0622029463c8395017a093a130c5e1021e37641a040ad815a0bf2064c715019208361068480819301b42f08349068e0ddc17782f7074a1c54031811704c6098411881170e2a018c02f828d08fa10ec74d841308320322146c441051a0932131c5090e2a052421d85650546098c5d080a519ad10ee29780d286ef01b421d837688f70bc4240443b973e)))) (q (q (ReplayFast.packedGroup 6 0x1dc40e181c7136e0c9c09c41c793de06244f681c30e220d4c4e441c393d2062c4f5854f085627420c5c1bd031227b436889b706b227ba0c4c18913d239ac5cd4189970a03bc4f34187830e081c15682750312062c17541898cc619f40c48276830f081c32a865705961a040c382ea83830e8433c845908522dcc711830e837b06f40e0842b152d07060e0802f0ec22a720dec1c7153a06f40e18a73039228240ea8551153107560008173137d07260e3802f1539071e0e18b8503921b440e341bd838629cc0de88d5095e162a0dec1d5153a070c5c58293037a2a6a0eac1c314e612b42c541c3952e070c54e855714e507361c381750319070e0e388c303862a5a0e4ca991536151c2a78a97085629ca0e0c1c1038f1c9c5338a0906a62a7a0e1ca730a962a620e0c061153906f62158a730a9e2a620ddc5ed009506ce46e8351124906ae102820710662d320d4c5b71661068e2608908830300bc02b417f871614720b6c99f13660d444d040dd81ba00bc08d806113e503b61a5809502da03b200ac027002a087a0bbc1cd00c2077a0b9c6990d1d05b60d482590c3505a633d86611c8a0b4c1a580ed09e20964154833f08a205b40de8e7481ff03fc0e1412f95562e040978aec82cf17c46dc412f825e0da45b3412f801e26442618b5282531ae4030872881970a9c6d4860480a70f5c0298cc907a22114012813105b901be4f5854713cd018e01482471999007e2f9831f00de1a2c065801f03b6018c15b801106da04a40f683b502cd04a61cb844d09f5007e18f80010006007c00e8089025e389c15240cb81960c7c09481db0a2a05a2065c31f07e2032a059c2bb03aa02ca0b0c113029105160a28b1f005e0dcc1ce820b1d1201342918969104a08441834153875a147a0a2cb21028a28b41ac8a78828b29e45908e0106a22aea093c19d0699047e5918abd06a229ea080cd53091a32aa07fc4ff038215f456e40ef805e0182071c0831d2609e203bc07707ba0fdc5e240c183e6000410f40bb88b21f22050c12703cd024e48988cb06a6239203bcd3107d62f0a02acd070c01014e1e983d1014e08a2009c6a504d5000e0a2831f0006014c18f800300260fc402a8071012501560098003046e0c7c1f8805510060e8435d40558902121c2d38477074e02841e440138006004c18f80550486014a02ac077063e000c009828300a901de0018013045e01c404b831f18fa0dd202ac0710a6608bc03b84808027000c18f80130b9608dc08080a1057a094c07f821e8027000c009831f00a701dc7034013802608bc001805500a5004e009800300a60d141b581a5018a3be2029ce0100a501de2d3811e80ab044c04b4013863e0dd4009829702c20c2a029c02f1305004e001805306860c7c0098e270f6e08cc117837504ae085402a807703aa040c05980e303ed01de6ee85db0d91015618f80130fed014e18f80130f6e08bc090825680270c7c1ba812f01de054c77c400380a617cc18f800306ea0adc27e817309f1000e18f800300a601bc18f80551bb201dc009812f0fb501560298e0100aa0b1c0c140558be60c7c345805506160934097805d8046004c10f4055863e08bc12b821f093e0f2a029ce0100a60d1418f81ab0dba060a029ce0100a60c7c02e803b18ae06ac0c18583058e35a41ba80bb1b9e05dc02a8cbe80a7380402e831f17e2014c0d581830b060b1c6b480c102ef35a41b0830306ea0a446ee87bb05660f4c6c586590cbe35f40dd86731db210d414d8d850c3236342af8d5e82df172c2a24167888a13ea0b2c13b029207a20a2c1050416080474f413d8b7223d209cc5c70e6e3884280823710fa23bc1c481668243087c24f879a808f044c023848481c7105c1cc83c0819700040658ebb11e6038c08c403d8d3600f404940cb87e2032c036411f8b5616bc2e7410f820a0c1c1d58113090d03fe11b85cb002601c41d38e0f04a616bc3cd40e385c2038c07f408b9baa022c2134109824e0a82021c043170103fe11b86d88093012410f40f585be183205cc32b0736105413d84268143008c16f822f1c1d025e0d183368127381c0b7869a812300041d08e070d361ff4636809280c30184289809708b6024204bc09700c200ac16087191ad6157c2cb409780c2015c2e885130aae0dcc14a85731dfa025a030c0610a26028422c80908143028401580610cf20e8434d87fd0842066c20982f88143144c048c55706e501a610f81f30d95018603085d10056015c05c40618a26155c1b9855300c201a402b85130ba200ac00081210a12018419d855706e6154c00886790742102c04885d3045a1afc33180f5040a000405089c1139a0d444fe40f5874203d412b823100e20cda069c415005102e62fa8db8814304e417340578002015a048c45d0121015e01583451b8a155c008802b0a26015c1b98095057a135c38c825d07423a7408784150171015e02b85f11b6e00aa02bc0610aae154c289837300ae01a633c811e80af155c289837300c2154c0158ce30242174c35e866501a6015c46089eb137227642e089e080af338c2e986bd0cca03fc02b86d7096d018601585570a262f741b94057917e266c4d28703134500ae015806100ae154c03480a1069e154c08440a194da0d64579402b80c2155c289837300ae04f401580a112a904f602b85570a26) (ReplayFast.packedGroup 6 0x153430184be80df1dcc00385d101ba156474483a30ecd01b635f8e6b000219b403680ef000d009e336800700da015c2f88db70bc619b4329807b00fe0d0c0378273004d01f610587ce80f300bc003406f8a2601f403d807f0e760a6439a835b062e0a3c0c280c1188e3924677406d855e1dca023c007005e01e2016c6b10d51009e3b684c30e1d001e003802710c2130c3984027804e130c03687f106a21f1a013c00700da1c5c1a8871a800f001c3ef806d000e201c000877f004e1d4c03e807f053201bc2a1866d01ee081433e848e804f001c03e807f00021dfc3ef8543040a081c105888a800f01b40168085064e011c042800700fa020403d8c5519fa06640ca831d004d011e04285c7000e011c040807b00fe021c1938c551aba06441518d29061a0d8c0ff8ba11acd021e03e8081064e33f2042c079010a028c3f2408580f201cc1a880798f7202244064027808e1cfc3dc876300fa01fc0378543040e03dc10286ad0fe9001e047808700fe009c03c800700f63134023808500fe009c03c800700f631340c88d1f01361ee40e286e9013a028e1a98788813b0ca46b0409b80f201fc013835101120c9c6b0408986b21e3a03cc079014602240694085833206540424089899a021a03cc027000e022404d80b700f2027205bc35306b21ee204ec78f06a21e2203cc07b00fe01e2044c0890137065475d40898fca203403d807f069e01e43da408580f601fc40687570fca0d3c3da831d0f0a0a6433886571d421ddc05d4073869e1ed2013c007008e157c2b08085004e1a7c0438073032202dc05d87e916e20a2c2748da680e7157c04280270d3e01ec6358c670b0a02ea013c0850ac2011c2af807b083631ac013807b18d6011c05d80730b0e314a042c007010a03142b080f10b62171408c40278bd239dc25f859505462e84013845b10da149c2928c3e810b001c04285c5018a05ec2504085808e02142b0855f0546237c0bd838d024d0216043855f0322106c04284e709ca3692042cd3d09c63502003c0bf0abe02fc023807d00f615840038c311a2e106c688869f016e33ec2c480ba800f02fc02382a300fa01ec0428007053a036c1668e77097e106c61085271865001e20d8007013a026c03e807b184230cc61285710a4e0892042c07d00f6021461680870112337c0cd8b1a811301f42728d0e810b011c0958087010a164c044412b8bd2021c044808589ce04ac042880d09961fc2095c75709961d12042c07b00fe021205fc07d00fe33dc3c1841b19e6021c2718cf4810f1fcc43d8351037901e61938c46808f020403c807b012a0f3c0bd8c17017e31942128e9d008e028c3d9849318b501e6209808700f20ad438c4087817e025403d855f02ce17142e385c3097e0e346d4812b010e05ec09341678abe04ac07880c514d104ae05f809500fa01ec6188c33008e0462093c0a300f604646308493183504662f280a301a721ec2648860817f025472684da8177200445583510fb1028e3f6884706a21f0a044c4c110a900b6379802c810f3114635852b18bd00b603680010bd6021c778802d0175021e04387630eba0d3c66d875a810f18442f58433010e17ac75d8e91024e06840cb84fd08320f3a043c0870112028c3e184af0f7d028e0448c590f7e1f0c03e807b097e086c1db8c5d0332342a044c06f01ee02ba043c07b00fe1b7c37482990ce2195c1398e6b0df902167508c0304ed01b6393806d0e5a130c42d406d801e01b439384c110b501be337829880db1c9c43a405f810201ec7178c40808b0b1c022801f08be32cc2f8859900be0dd2022cba3058e17c409b81e10b360044042403383d601ba014c033008a02fc33c8047022a11cc23f806d02062e1c0c1801d006611cc2e481ad00520b8a036c679008e00741d781670251011e7488df71d76007423985c510be0e2408187271bf200cc022804700da17ac0b880a307be1272022cebb02063872014c1f50a22011200ec001003a16b416f82e1023223cc0448569010e00a41aa880307363a72044c08901a504662398817003a0b7c1708033023216cc1c24119803a16b441e801d05be0b8405cc0b90051007600e8eba814700a447d8118803b173400087470a22143c00e80a30582070c2398bd2814700cc2398285085e028c089812a803b11cc081801d08fd04ae142880307be096c08c401d87420072036c0330bc5007600e812b05c21734000806d046e0c52012c3e9039d0076011801d004a10ba0cfcd6506c6349a041c19f1992020a029c137023a0edc257805319961a3464941ed831212cc0f641d383a616846fa810b018a06920f6c839031107ae33d81bc83d3154c09741e588e6217a026c04d01b10776000833a83ab23740178e6b11ae015c19e41cf831607740ea81cf11c1077607788f683ab03bc47b836103aa0514368833c83ab075447b81dd0aa606220eac1d5039f17b40e78743118d073e0e788f883bb144c0c541d591f223841a888d2839f0d6446941bb8bd606ea0e4c50d039d03d619280f481bb03744fd41c78922233a020c0410901070e2848260831739ac0c4c189162a062c0178a288313062c51481891c022ada0c5cb1706b229d20c4c3bf162d04e65238b6906a62b6a037c06f136e27bc1ac81bc80df062c0c489e9027201ba0c4c189118627b209cc18913da)) (q (ReplayFast.packedGroup 6 0x7446fb837f021607b40d280eb0666001c0ef84d900ce3304697868f093600dc06f80fd1c5a18f4260809880cf015c047405b80b6015c6ef805300ce1914036806f94aa2634298891a80db015c6fe86bf0cc60ae4231835900fd019e19980571bbe020400688810afd016e0298ddf00ae0af466984f10c8a081402d8dfd0d7e198c03e405b80ae1a3c52a405380ae016c04080530ab227ca02fc4c3000d014e02d80570102075c2a889f0801b1304003c0070e4e00343254035896a0202015c54f010100363b0800780da00d4015800700a6003443b8acf06a628ea006c0ef0019014e017800c804f19b43318e4b0cf608140134035801a00bc0298035169601840064053801a00d4015802f0aa62b3c32e8a3a806b00ac006803501462b4a01ac00d0cba00d40178a3e806b028c006402b805600d4546800d00da00bc1ac8a3a806b0604006402b8a0605fc0038cb510620e7a006c007001a00ac5d18b56805700ac5a683a9000e00ac5a6885d015200ac28d8b4c80572a4c032802b0cc6014c4d3800113c606d4003809500da135c01a40538056198c00089e305a606ac173402b80da1b4c042855501022a4c015803586a22b52015c0070a12003c5a28035165216fc01540358bce0d642b683bd148100ae1ac8a40803f01cc0b44007806a00ac02f8b5712f2014c00f800700de07645a68187134e0244032c5550101017e036801f000e01bc6d78e570cba007a029c001000e01bc015889313c500d6015806f000e0a4c42e8106803f007c003806f0056224c56a4007800e007c471806d006a0d4c4644035800e00ac0378cdb0059001e0378001026e001c01e8080800f014c00f8007001b2b5405b8a92800f027402f80fb00de138434884b90aae02ec0df85f90c16174c2988e7d1cde0a4435f86bd0d8a0b5416b86390cca17fc0a78151029a00d40328067036e06340ba86330c6e18d4312800d06fa001c09183b306be13442ce40bb803e39ac567405f800226f4000801f138e014c4f1835100bd027604e805312f201bc2ab855912e625dc066820a813b014c4bc855112e9014e029809d1cd625ca04ec053013a152c4ba409d98b201ba029c05300de316466d806d06a628f42a58e6b1475014e037809d01f6007c62c8ad11c9e1d845608053142d0276000809d1cd639dc4ee854b13bd027600089e1000201bc2f585d70b86153c4ef402b9cd600bc00f809d005628ea037c01f12aa01bc2628945016f0d44036406f8c2e007e393801f005e01ba00fc06f003e260a037c06f0e4e29040368359152501be03780b701471564051406f816e00ac05d806f0ab20202037c973013e01ba05dc9731bbe01ba05bc7271cd602dc5ab802b169502de73580b7005602ec21c8b3e817702dc735802b025a075c0408551169102de2bb87271305028e2158080813f070434d409d860602740158466813b0d4c181802b0edd026e1a98ae2811f1304522408987da0202042c54703d102060428761010101ce07b8072810b0204042871102a902160408727010a2c74515835315710216042815501021b440a285470315021e2d28e1e810b1c9c040ce6b03120204030802f0103047c040896b09862c12040c081161a13045824081912e15ba03fca0b0f8a252203ece4b0d1e282a03dc48b08f1013603d804d158901ee393807b1cd62cca03dc0ef025d011619a8044809b0c4c59c404983ea01340248482800f001c04f400d800e003203cc50d171d01ce076866b091d01be2628b3e80db017c5ad872715ae01bc02f876116b5017e02f8b0701de10ac5a7405f80da2d6c039829316b2153c02f406d80022794036802f0aa2155c5218b5502e62d3a039c07915ae01cc5ad85590aa22d640eb8b5480f301cc5ad800113ca01b403d84b100f20814347802f148501e603c8557169d01ee00089e500e62d6c485806d1406174c35f86c50c72198c2ff807b12f61f140df80fb01f239f4305814d0bf206dc148835f0cea18c430781cc80f701cc5ad800100da280c2e986bf0cc6279403d8b4f00f208147258a9480f701cc2ab8b5a80f3054c17487fa80e701cc48583350e2201145aa854f16b101ce56b876100df290c1a78a9480db01b448584b9096a12bc5ad8b471c9e2caa036c06d16b60ce442c8de31656129c5a3406d80da2d3c43184ad1656082c479821102c901b61eb806d121612e425a84af16b62d1c59585eb18b2171475d84731d222afc0f281630c9101b6037806d067237441498b550a8e2d62037c06f008e2d6a037c863095a2cac07a815c80db01845ad405f97162d52023c5c71c1100b601688bb09862422016c1b311da003c0d18910804f03dc0764007800e00bc01687e500e6009a016c02d06a2009a016c0a3004f00b4023800700f2015c448804700be00b400080270da601e40038057109a075c25f855103123b04096856d1846219a02fc06d000e011c0168181110900b6036805f00021de4003802f04161eac1028217005a1d3202fc047000e1c34760820b005e3a240eb84191b82107c25f860700bd01b6003804700da00bc02b85830a9a156425f800100de02043cf884d06e6021403d874b057e1304433407b80f601fc016820507720aa4138865100fa391414c4085800e1bf46d88111106d00b603d807f005902060238007005e015c2ac818b000e) (q (ReplayFast.packedGroup 6 0x740228011170e009400c806500c200a45c38019003a0fbc07d404580522e1c00c801d01f6009403283ef01860d6403f4029803a00a402f401d9d7611cc00885c510b20c0472780110b8a21645ec81e480231d8475d805f0206044c00e82ab0022039a020c09500c60262006c00d1b05003e393800f00bd005e00b8d3501de2f2200bc0f901e22f12006cd89097a33fa005c3a9002e002c00683ab008200242e180531bda00443d984011cee37e4014810f04ca01240274017801a0eac0208009002206e4005800d0756010400485c3002215040fd80168083002400585c3002211cc0a487b30dc9003600c800d087e002c00485c31bda136a006c3ab001600242e18011001a0e243d9849108e63aec0568dc307f638f2006c00b0012170c6f6800d0e4e39dc02c400d8082002c00485c3001a002c5c58008801b1ce400580090b8637b400680308083010400580090b86014c00384190089014e5fd8dbc808b011402980ef1a6612f466e4053976612f45e34041801600242e18ded001a0eac0bc802301ca0102022cbcd01de34e2018c41100ca03fa006c00b1cee0022005c3ab0752106401280310032002c00080dd004a0024006808f019e01146de80530a120a92029c0250a1a08c406180011c96199c32b856900d209641378250808b0e6c008813b02d608c4055847d070200de030807f06b201b2006c00d0016377c062400d801600641d48025001a0332005c05f07560044004800b0462005e1cd8306801700dc004800b0b4e16ac2398c28801700447358037001610f41c487b31bb600a46fb8dbd00a6101c128400b806e002429f858d0bc636dc0048221002207bc0558df51c36005c081819d005a36f4098800a806f00240088403074e1004204805f012e37d411881c90a7e163c2c682551b6e0772005c1dd0dfd0026004801901f9002601b845b006e39ac0058303052636f4004804506061ca2022c05b06060f1201bc72701360ea400c801b00160d4c30e401b95d6016c572400b813600dc3b083a914a2006c00540378da21c9c01b4009866a002201bce6b008a00dc50d40458016116c02d400b813604043b08a4714ae29642f48dc7009a13342278293119a01142558a1d00161a843538db30d06179c5448ba6813700c400c809b00560ea43b08a4e813700641d4806500561c9c04d8b748203006407e889308be03f43938de31c9e02bc6f685c702ae0d746e08101009a04540838a590222247a083c10706a62332083c04d1b820364083811d14ae01941d48a4e822b23a450e811181b20474083cccb01de2eba080c0fd0e4e37b42e3802b00b60ea41ab40fd875203ee069805b004902061ec808081f30f8c04040f587c20202078c3fd010103be1f5808081db0fe404040df87ce020206cc4af010102fe1db8080813b129c0404047808e071a019c0190102046c019405f80be037c04e80bf0aee036206fce6b01bd03ae2f7845f0589038e00c808101a639ac2a5802480f701ec29280e280f701ec667848d1b3d038e293810080ef01dc0404021880a008404040838106020200dc54b003501461a18051174602fa070c00d0379018e1a8806280e3003403840a3801a028a06fc019010200ce2aa8025804a00ca016c0250059036e012816c81b3009409f40d3804a04ba021c0250085033e0128c88819b009421640c5804a0c22061c02507c9030601286b8817f00944c140bb804a202205bc025116102d60128a868153009453740a3804a2b7a04fc02515e102760128994813300944e74095804a270a048c0251441023e01289ae811b00944d04085804a2bd203fc025170501f60128ab280e7009459e4071804a2dba037c02514bd01b60128aae80d700945084067804a1f82031c02513fd01860128a5a80b7152c040403d81c60202019caa516f62c4401e805b00660d64529405b80be262a01ec361016900ce44b8ae6805f00cc563802f14c62b2c3688359142900ce7358ac300630064032402f9592009600c802f0049006e04080198032381c2d3801b0bae001c26081ba803300c400c801b006610ac01e40338032260c018c0190122027a00cc01b0062116400c842b025100c61d084870036046c094811501ee0e845b08007003619e40188061006500c61d08679003605dc1a28b610a16001c1eb85e300b60d8426c8cc1198e0dbc1b88cb7194e00c45d88063162100c60d880c302fa00c403586090c8200340e540638492145c654403388de10342e980330d7d016e01684c1035100ce2608663006500f603081ae803700bc1d0803d16c2006c23f403d8002018c01e805a80c70e8472a8325041211fc117829680b71d844c140038002000a00dc6790742006c2d3847508ee019c038805b0022018a033c4750cf20e8400d86bb046e064a02dc67907420c9400d82450325006e00d808c80af022c21e80ce804b39ac030802480a71f0406c40378e4a2952012c729006e015c2e8808100a612e42a8802503ae2452029c067006e016c0298057001e01ba033c053006e016c02b8dfd00ce126c07b80070d7a199475d85d106b22a0438181d480cf17cc02b8db70945016e02b895700ae001c26082ce806f00dc2f981db09fa1b0472c80370456076c2f984fd00b61744748841906f20a040708182806f015c0d7813700a6015c1b0817d068a) (ReplayFast.packedGroup 6 0x378019000e1384001801100c2169c0298481005239fc0028083003a00540008e95014a029c5ea859b0b0200c2003c04b000e001403440078032012c001806100fa169c009847e800b000c03085a7001611fa001c01900be0144002800300760024012800680130014001803b0022022a003c003000a0004008806f0266017c00d80510042032405280a717aa00e400780308007007c0378011000a017c0828003000e39a4006804b011a00d42648c0701e2368a001c01f00a2017c5cf8009170a0014001801b002e1b940878022803f00245c28011000a000c02f801b00a2015c5cf86e5021e002c01180768013004404181050011003626080928007017c0288011001a001402a8003010500061228000803b057c000401b80b6000200ac24b0001004e008800d1bb2002c041400f80a639c2006c001004e014c030805f000e1304025400580860002001c05f009a00ec6ec80128003006403780110002000c0068037005e01946748005009e011c04e814a800b00ac00a40018022000c0068037108a0004002819f01be351a002c003001a00141218065044e000c0068007006e21140074005802a000401e80370b22001437f801e802b02140328015006e0044014801b14ae28d400e8a488037021401b801b06a600b459d801d813a02fc6be401b86a62dfa00ac03d006e021400d4003802201bc0328001006e001c26c8003012e00746c584e91a5d000e037803d002a001c001806f089e00cc032808509b201b4038804b099212ac6c540158a8e01e2001c0ed006e000c66480f91af9000e2278001006e000c6ba8d2d010235f41e9889b0896362c27b8d9909ce00b2001c44f000200dc04480f51ae60f4c44d84f701ea35cc22584491aee09a4271802c80030214032801500ce000400c86008003019400a8067000600dc000808307a603440648020800300dc032800300c6005403384dd009a01bc0998085012a178400086c91ad601bc1c680310482090c40f40158092169c0018065006e021400a8019010637d402c40158092169c0ad400f80ca01bc01b85290982025a000c001008201242d285a700de00dc0428091019601ea000c04100de000c032803d006e0214000803f008a035c0478e5d09ba003c01883d307aa01d400a8252801f0004035800f026900fe0378003007a0004039805d026a000401e80410092169c01f821f03e201ee0ad825480e7010402485a702b6095a020c065006e0264037808500fe0fd40688040807b021c024403180e6023403d8c1e8013002401e4023804600c200dc0230035026601189d480b3008c02c4097804604e202ac02300a9000e2488002812b008c05040938046024a009c023002502460118108811f008c283404b8046012a046c023034d0216357800280ff008c252407d815e000a03cc0230e5101ce01183c480e3008c19e406f8ec2000a036c02304d901ae011815880d31b9c00140678046341a032cde30005018e2ef800280c3175c001405f8bd6000a02dc5d50005014e2e1800280a317a4001404f80462b6a017c023005d013601181e280931774001404780462bba022c02307fd010e19c80028083008c0f3403380061abc24880230006374403a862f0d920e3405880a707ea011c6b582cc801b000c3b08023001a00cc19e400d8006010424880751ba218bc3b086c9017a0e3405380070b22011c006818f18a101066c3804101be35ea020c029006f37440014033800600cc5f781370922229c65e81431b0d00ce00180331a5604dc6c38141028e32f464780110ec21a32019c0031bc6008c09b86a4805b000c0168e6b16c6016c73b8b68805b2db4735806516c500a60088cc9071d009e1938002804b36f406a843680471c9c001401f80ca04f2007c02300ba0a7a001ce6b00be003c012801f00060d44070402580e2007e00c802501f603ac00f4025804a0d440014025821a00640618024803f00cc03f40038032007c0018011005e02140548029008203cc013802d0d2e036401b40418052000c05482d3010a00440178019003e009404681d3040e00b417380d90cc2199401bc575000d00a600180a2803f0114240805f005200dc0208003010a0044007834f00de044c08180b70762006400f8043039202e2022c01100be00dc03980b700060214007804105a60ec4012846d008a03dc0b0867b0cd2168c1a780d3039201ba022c05f01d200a201bc04100be0ec4001801100320d4405d802f06b202fc048803701a501060228041002202d40698019017d011600180c08083017c03383b1006f072408740298762004401b807d016a006405f80d3009200a42d58692805300dc00780250052081c03e8011016a006405f80d30762167c02086d5008a001a024c00301520d4c0354045800602a400880b504460d4c2b6816f00d5010601b8019002202d405f850901a500de00c803700820094032807e8083004401b83ef008500de1a88019004a000c008802f017e034c001806507de027a014c00301b5003e00180010081000e007805f000600a40198036800700a400c8b9f063e038c11b85cb0022017c1a2800303a2042c0928e1d034900a60718001002201445c280190052172c08b823708a6005403c81208053038c6598ec10af215ec059805e803b013426780c68023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20717 : (runProg 6 (evenMask 217) (s20717,get4 s20717 0) p20717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h79 h84 h93 h102 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s20717 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4459,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5418 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1845,Z6866,Z1845,Z1845⟩,Z3341⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4676,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R Z5553 u93 93),Z1119,Z1119⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z7057,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3617⟩,⟨⟨Z472,Z4873,Z472,Z472⟩,⟨(R Z1340 u122 122),(R Z5681 u109 109),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2535 121),(R (R Z7358 u28 28) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4038⟩,⟨⟨Z654,Z5039,Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5868 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2876 u127 127),(R Z7753 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4496,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z928,Z5441,Z928,Z928⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z6919,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,Z3422⟩,⟨⟨(R u71 Z318 71),(R Z4707 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z5572 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2238 u108 108),(R Z7192 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3758⟩,⟨⟨Z515,Z4901,Z515,Z515⟩,⟨Z1426,(R Z5706 u127 127),Z1426,Z1426⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7439,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,(R Z4092 u109 109)⟩,⟨⟨Z695,Z5245,Z695,Z695⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z6744 u108 108),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u57 Z2947 57),Z7831,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4612,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z999 84),(R Z5486 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2013 71),Z6965,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3472⟩,⟨⟨(R u7 Z340 7),Z4796,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1221 84),(R Z5617 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7254 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3860⟩,⟨⟨Z553,(R Z4966 u93 93),Z553,Z553⟩,⟨(R u126 Z1539 126),(R Z5818 u109 109),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2663 u116 116),(R Z7485 u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4206⟩,⟨⟨Z771,(R Z5337 u93 93),Z771,Z771⟩,⟨Z1792,(R Z6783 u28 28),Z1792,Z1792⟩,(R u57 Z3034 57),(R Z4386 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4647 u109 109) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1062 117),(R Z5509 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z2071 102),Z7021,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3563⟩,⟨⟨(R u1 Z398 1),Z4826,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5637 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2454,(R Z7303 u108 108),Z2454,Z2454⟩,Z3984⟩,⟨⟨Z593,(R Z4990 u127 127),Z593,Z593⟩,⟨Z1606,Z5841,Z1606,Z1606⟩,⟨(R u117 Z2764 117),(R Z7649 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4262⟩,⟨⟨(R Z806 u79 79),(R Z5394 u109 109),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1823,Z6822,Z1823,Z1823⟩,(R u126 Z3203 126),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4464,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,(R Z5424 u93 93),Z884,Z884⟩,⟨(R Z1867 u116 116),(R Z6880 u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3355⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4686,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u118 118),(R (R Z5558 u93 93) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2189,Z7075,Z2189,Z2189⟩,Z3642⟩,⟨⟨Z478,(R Z4881 u109 109),Z478,Z478⟩,⟨Z1369,Z5687,Z1369,Z1369⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7378,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z4046 u127 127)⟩,⟨⟨(R u46 Z667 46),Z5044,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u65 Z1689 65),Z6716,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2888,(R Z7760 u28 28),Z2888,Z2888⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4508,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),Z5448,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z6925,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,Z3428⟩,⟨⟨(R u71 Z325 71),(R Z4726 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R Z5578 u93 93),Z1182,Z1182⟩,⟨Z2248,Z7212,Z2248,Z2248⟩,Z3778⟩,⟨⟨Z529,Z4939,Z529,Z529⟩,⟨Z1430,(R Z5794 u109 109),Z1430,Z1430⟩,⟨(R u52 Z2623 52),(R Z7447 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z4112⟩,⟨⟨(R Z703 u110 110),Z5298,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6753,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u121 Z2957 121),Z4358⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4620 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),Z5491,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2021 71),Z6975,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3503⟩,⟨⟨(R u71 Z361 71),(R Z4805 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1227 84),Z5623,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2402,Z7273,Z2402,Z2402⟩,Z3866⟩,⟨⟨Z561,(R Z4973 u93 93),Z561,Z561⟩,⟨(R u126 Z1545 126),(R Z5823 u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u52 Z2668 52),(R Z7590 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z4228⟩,⟨⟨Z781,Z5345,Z781,Z781⟩,⟨Z1799,Z6788,Z1799,Z1799⟩,(R u121 Z3058 121),(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4652,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1079,(R Z5515 u93 93),Z1079,Z1079⟩,⟨Z2075,(R Z7033 u108 108),Z2075,Z2075⟩,Z3570⟩,⟨⟨(R u65 Z422 65),Z4833,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5642 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2472,Z7313,Z2472,Z2472⟩,(R Z3995 u93 93)⟩,⟨⟨(R Z597 u108 108),Z4999,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1644,(R Z5846 u127 127),Z1644,Z1644⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7693 u28 28) u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4278⟩,⟨⟨(R u1 Z814 1),Z5398,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,(R Z6840 u28 28),Z1827,Z1827⟩,(R u126 Z3301 126),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4478,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z894 84),(R Z5429 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6901,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,Z3375⟩,⟨⟨(R u102 Z288 102),(R Z4691 u127 127),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5563 u93 93) u109 109),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2204,(R (R Z7133 u28 28) u108 108),Z2204,Z2204⟩,Z3663⟩,⟨⟨Z483,Z4887,Z483,Z483⟩,⟨Z1391,Z5693,Z1391,Z1391⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7389,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4060⟩,⟨⟨Z680,Z5049,Z680,Z680⟩,⟨(R u65 Z1701 65),Z6724,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2924,Z7798,Z2924,Z2924⟩,Z4320⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4594,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),(R Z5453 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1992 7),Z6929,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3443⟩,⟨⟨(R u71 Z332 71),(R Z4732 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1205 u20 20),(R (R Z5585 u93 93) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2252,(R Z7234 u108 108),Z2252,Z2252⟩,Z3830⟩,⟨⟨Z543,(R Z4951 u127 127),Z543,Z543⟩,⟨(R u84 Z1435 84),Z5800,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2655,Z7461,Z2655,Z2655⟩,(R Z4119 u127 127)⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5311 u127 127),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1765,Z6761,Z1765,Z1765⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4364⟩⟩,⟨⟨⟨Z88,(R Z4631 u109 109),Z88,Z88⟩,⟨(R (R u84 Z1019 84) u116 116),Z5496,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z2053 u38 38),(R Z6988 u108 108),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3527⟩,⟨⟨(R u71 Z365 71),(R Z4813 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),(R Z5627 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2418,(R Z7283 u108 108),Z2418,Z2418⟩,Z3881⟩,⟨⟨(R Z572 u28 28),(R (R Z4978 u93 93) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u31 Z1557 31),(R Z5829 u109 109),(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨(R u52 Z2674 52),Z7605,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z4246⟩,⟨⟨Z796,Z5356,Z796,Z796⟩,⟨Z1815,Z6799,Z1815,Z1815⟩,Z3071,(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4664,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5524 u93 93) u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2097 57),Z7039,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3594⟩,⟨⟨(R u65 Z430 65),Z4840,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z5650,Z1322,Z1322⟩,⟨Z2490,Z7336,Z2490,Z2490⟩,Z4014⟩,⟨⟨Z620,Z5026,Z620,Z620⟩,⟨Z1651,Z5854,Z1651,Z1651⟩,⟨(R Z2848 u53 53),(R Z7729 u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4288⟩,⟨⟨(R u65 Z840 65),Z5403,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,(R (R Z6844 u28 28) u108 108),Z1831,Z1831⟩,(R u126 Z3305 126),(R Z4439 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4490,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z904 84),Z5436,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1951 102),(R Z6913 u108 108),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3388⟩,⟨⟨(R u7 Z304 7),Z4702,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z5567 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2213,Z7174,Z2213,Z2213⟩,Z3722⟩,⟨⟨Z487,Z4892,Z487,Z487⟩,⟨(R u84 Z1422 84),Z5699,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7419 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4068 u93 93)⟩,⟨⟨Z686,(R Z5056 u127 127),Z686,Z686⟩,⟨(R u106 Z1740 106),Z6733,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2928 u118 118),(R Z7819 u108 108),(R Z2928 u118 118),(R Z2928 u118 118)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4602,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z958,(R Z5481 u109 109),Z958,Z958⟩,⟨(R u7 Z1997 7),(R Z6942 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3452⟩,⟨⟨(R u7 Z336 7),Z4748,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1215 84),Z5593,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2262,(R Z7249 u28 28),Z2262,Z2262⟩,Z3841⟩,⟨⟨Z547,(R Z4958 u109 109),Z547,Z547⟩,⟨(R u84 Z1440 84),(R Z5810 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2659,Z7471,Z2659,Z2659⟩,Z4196⟩,⟨⟨(R u7 Z723 7),Z5324,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,Z6772,Z1787,Z1787⟩,(R u57 Z3021 57),(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4642 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5502 u127 127),Z1023,Z1023⟩,⟨(R u102 Z2067 102),Z7009,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3545⟩,⟨⟨(R u71 Z369 71),(R Z4821 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1265 121),Z5632,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7295,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3907⟩,⟨⟨Z577,Z4985,Z577,Z577⟩,⟨(R u31 Z1566 31),(R (R Z5836 u109 109) u127 127),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u52 Z2683 52),Z7631,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z4254⟩,⟨⟨Z802,Z5387,Z802,Z802⟩,⟨Z1819,(R Z6808 u28 28),Z1819,Z1819⟩,(R (R Z3119 u116 116) u122 122),(R Z4411 u93 93)⟩⟩,⟨⟨⟨Z194,(R Z4670 u127 127),Z194,Z194⟩,⟨Z1107,(R Z5529 u93 93),Z1107,Z1107⟩,⟨(R u121 Z2123 121),(R Z7049 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3613⟩,⟨⟨Z446,(R Z4848 u127 127),Z446,Z446⟩,⟨(R Z1336 u122 122),Z5674,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7349 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z4024⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5034 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1655 u95 95),(R Z5861 u127 127),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2857,(R Z7747 u28 28),Z2857,Z2857⟩,Z4303⟩,⟨⟨(R u65 Z849 65),(R Z5411 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1835 52),(R Z6859 u108 108),(R u52 Z1835 52),(R u52 Z1835 52)⟩,Z3319,Z4450⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4460,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z5419 u93 93),Z859,Z859⟩,⟨Z1857,(R Z6870 u108 108),Z1857,Z1857⟩,Z3351⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4682,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5554 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z7068,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3619⟩,⟨⟨(R u106 Z473 106),Z4874,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1341,(R Z5684 u109 109),Z1341,Z1341⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7359 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z4040⟩,⟨⟨Z657,Z5040,Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5872 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2878,(R Z7754 u28 28),Z2878,Z2878⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4502,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R Z5442 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6920,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3424⟩,⟨⟨(R u71 Z319 71),(R Z4708 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R Z5574 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2239 u108 108),Z7195,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3762⟩,⟨⟨Z519,(R Z4902 u127 127),Z519,Z519⟩,⟨Z1427,(R Z5707 u127 127),Z1427,Z1427⟩,⟨Z2613,(R Z7440 u108 108),Z2613,Z2613⟩,Z4096⟩,⟨⟨(R Z700 u110 110),Z5282,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u102 Z1750 102),Z6745,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7843 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1002 84),(R (R Z5487 u109 109) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2016 71),(R Z6967 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3489⟩,⟨⟨(R u7 Z342 7),(R Z4799 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,Z5619,Z1223,Z1223⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7265,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3861⟩,⟨⟨Z555,(R Z4967 u93 93),Z555,Z555⟩,⟨(R u126 Z1541 126),(R Z5820 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2664 u116 116),(R Z7508 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4220⟩,⟨⟨Z774,(R Z5338 u93 93),Z774,Z774⟩,⟨Z1793,Z6785,Z1793,Z1793⟩,(R u121 Z3046 121),(R Z4387 u93 93)⟩⟩,⟨⟨⟨Z141,(R (R Z4648 u109 109) u127 127),Z141,Z141⟩,⟨(R Z1070 u93 93),(R Z5512 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z2072 102),(R Z7023 u108 108),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3564⟩,⟨⟨(R u65 Z415 65),(R Z4830 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u93 93),Z5638,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2459,Z7308,Z2459,Z2459⟩,Z3988⟩,⟨⟨(R Z594 u108 108),(R Z4994 u109 109),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u31 Z1614 31),(R Z5842 u127 127),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7669 u108 108),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4263⟩,⟨⟨(R Z807 u79 79),(R Z5395 u109 109),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u52 Z1824 52),(R Z6825 u108 108),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R (R Z4418 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4466 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),(R Z5425 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6885,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z3357⟩,⟨⟨Z268,Z4687,Z268,Z268⟩,⟨Z1129,(R (R Z5559 u93 93) u109 109),Z1129,Z1129⟩,⟨Z2194,(R Z7078 u108 108),Z2194,Z2194⟩,Z3645⟩,⟨⟨(R u106 Z479 106),(R (R Z4882 u109 109) u127 127),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R Z1388 u95 95),Z5690,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u121 Z2547 121),(R Z7379 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4048 u127 127)⟩,⟨⟨(R u46 Z670 46),Z5045,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u65 Z1692 65),Z6717,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2897 52),(R (R Z7763 u28 28) u108 108),(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4510 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,Z5449,Z943,Z943⟩,⟨(R u7 Z1984 7),Z6926,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3430⟩,⟨⟨(R u71 Z326 71),(R Z4727 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1184,(R Z5579 u93 93),Z1184,Z1184⟩,⟨Z2249,Z7220,Z2249,Z2249⟩,Z3783⟩,⟨⟨Z535,(R Z4944 u109 109),Z535,Z535⟩,⟨(R u84 Z1431 84),(R (R Z5795 u109 109) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2632,(R Z7448 u28 28),Z2632,Z2632⟩,Z4114⟩,⟨⟨(R Z704 u110 110),(R Z5302 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6754 u28 28),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u121 Z2961 121),Z4359⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4624 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1013 84),Z5492,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2022 71),(R Z6978 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3505⟩,⟨⟨(R u71 Z362 71),Z4806,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1228,(R Z5624 u127 127),Z1228,Z1228⟩,⟨Z2404,(R Z7274 u108 108),Z2404,Z2404⟩,Z3868⟩,⟨⟨Z564,(R Z4974 u93 93),Z564,Z564⟩,⟨(R u126 Z1546 126),(R Z5825 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u52 Z2669 52),(R (R Z7593 u28 28) u108 108),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z4231⟩,⟨⟨Z782,Z5347,Z782,Z782⟩,⟨Z1805,(R Z6789 u108 108),Z1805,Z1805⟩,(R u121 Z3059 121),(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4654,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1082,(R Z5516 u93 93),Z1082,Z1082⟩,⟨Z2081,Z7035,Z2081,Z2081⟩,Z3589⟩,⟨⟨(R u65 Z424 65),Z4835,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5644,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2479 u64 64),Z7325,(R Z2479 u64 64),(R Z2479 u64 64)⟩,(R Z3996 u93 93)⟩,⟨⟨(R Z598 u108 108),Z5000,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1646,Z5850,Z1646,Z1646⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7714 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4282 u109 109)⟩,⟨⟨(R u1 Z823 1),Z5400,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1828 52),(R Z6841 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u126 Z3302 126),Z4434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4484 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),Z5431,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6907 u28 28),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,Z3382⟩,⟨⟨(R u102 Z292 102),(R Z4692 u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1141 7),(R (R Z5564 u93 93) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R Z7154 u108 108),Z2207,Z2207⟩,Z3689⟩,⟨⟨(R u106 Z484 106),(R Z4888 u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1392 u95 95),Z5695,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2560,(R Z7392 u108 108),Z2560,Z2560⟩,Z4062⟩,⟨⟨Z681,(R Z5050 u127 127),Z681,Z681⟩,⟨Z1706,Z6725,Z1706,Z1706⟩,⟨(R (R Z2925 u116 116) u118 118),(R Z7799 u108 108),(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4596,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z948 84),Z5475,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1993 7),Z6931,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3445⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4737 u93 93),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1207 u20 20),(R (R Z5586 u93 93) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2259,Z7235,Z2259,Z2259⟩,Z3833⟩,⟨⟨(R Z544 u79 79),(R Z4952 u93 93),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u84 Z1437 84),Z5802,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2656,Z7468,Z2656,Z2656⟩,(R Z4120 u127 127)⟩,⟨⟨(R u7 Z716 7),(R Z5312 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1767,Z6764,Z1767,Z1767⟩,Z3018,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4632 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5497,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z2058 102),Z6989,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3528⟩,⟨⟨(R u71 Z366 71),(R Z4814 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R Z5629 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2423,(R Z7287 u108 108),Z2423,Z2423⟩,Z3882⟩,⟨⟨Z573,Z4979,Z573,Z573⟩,⟨(R u31 Z1560 31),(R Z5830 u109 109),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨(R u52 Z2677 52),(R Z7614 u108 108),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z4247⟩,⟨⟨Z797,Z5357,Z797,Z797⟩,⟨Z1816,Z6800,Z1816,Z1816⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4401 u93 93)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4666,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5525 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7041,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3606⟩,⟨⟨(R u65 Z431 65),Z4842,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1326,(R Z5651 u127 127),Z1326,Z1326⟩,⟨Z2500,Z7338,Z2500,Z2500⟩,(R Z4018 u109 109)⟩,⟨⟨Z621,(R Z5030 u109 109),Z621,Z621⟩,⟨Z1652,Z5855,Z1652,Z1652⟩,⟨(R u117 Z2852 117),(R Z7741 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4291⟩,⟨⟨(R u65 Z843 65),Z5405,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1832 52),(R Z6845 u28 28),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u126 Z3306 126),Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4492,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z905 84),Z5437,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1954 102),Z6916,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3412⟩,⟨⟨(R u7 Z309 7),Z4703,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5569 u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2226,Z7181,Z2226,Z2226⟩,Z3735⟩,⟨⟨Z493,(R Z4893 u127 127),Z493,Z493⟩,⟨Z1423,Z5700,Z1423,Z1423⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7420,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z4071⟩,⟨⟨Z689,Z5219,Z689,Z689⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z6738 u28 28),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R (R Z2930 u116 116) u118 118),(R Z7823 u108 108),(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩,Z4344⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4603,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R Z5482 u109 109),Z969,Z969⟩,⟨(R u71 Z2007 71),(R Z6955 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3469⟩,⟨⟨(R u7 Z337 7),Z4749,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,Z5595,Z1217,Z1217⟩,⟨(R u46 Z2299 46),(R Z7250 u28 28),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3854⟩,⟨⟨Z548,Z4959,Z548,Z548⟩,⟨Z1443,(R Z5815 u127 127),Z1443,Z1443⟩,⟨(R Z2660 u116 116),(R Z7475 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5327 u93 93),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1788,Z6774,Z1788,Z1788⟩,(R u57 Z3022 57),(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4643 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,Z5506,Z1044,Z1044⟩,⟨(R u102 Z2068 102),Z7016,(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3546⟩,⟨⟨(R u71 Z370 71),(R Z4823 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),Z5633,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z7296,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3974⟩,⟨⟨Z583,Z4986,Z583,Z583⟩,⟨(R u31 Z1574 31),(R (R Z5837 u109 109) u127 127),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u117 Z2757 117),(R Z7639 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4255⟩,⟨⟨Z803,(R Z5390 u109 109),Z803,Z803⟩,⟨Z1820,Z6811,Z1820,Z1820⟩,(R (R Z3120 u108 108) u122 122),(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4671 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z5530 u93 93),Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z7050,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3614⟩,⟨⟨Z452,Z4869,Z452,Z452⟩,⟨(R Z1337 u122 122),Z5677,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2504 u110 110),Z7350,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z4026⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z5035 u109 109) u127 127),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R Z1656 u95 95),(R Z5862 u127 127),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2858,(R Z7749 u28 28),Z2858,Z2858⟩,Z4304⟩,⟨⟨(R u65 Z851 65),Z5415,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,Z6863,Z1836,Z1836⟩,Z3321,Z4451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4462,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z5422 u93 93),Z864,Z864⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6874 u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z3352⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4683,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5556 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7070,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3620⟩,⟨⟨(R u106 Z476 106),(R Z4877 u109 109),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1355,(R Z5685 u109 109),Z1355,Z1355⟩,⟨(R u121 Z2541 121),Z7370,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4042⟩,⟨⟨Z663,(R Z5041 u127 127),Z663,Z663⟩,⟨(R u1 Z1672 1),Z6714,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2884 52),(R (R Z7755 u28 28) u108 108),(R u52 Z2884 52),(R u52 Z2884 52)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4504,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R Z5446 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6921,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,Z3425⟩,⟨⟨(R u71 Z321 71),Z4722,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5575 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2240 u108 108),(R Z7198 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3763⟩,⟨⟨Z522,(R Z4903 u127 127),Z522,Z522⟩,⟨(R u84 Z1428 84),(R Z5790 u109 109),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u52 Z2619 52),Z7443,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z4100⟩,⟨⟨(R Z701 u110 110),(R Z5289 u109 109),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u106 Z1752 106),Z6749,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 Z2955 121),(R Z7845 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4351⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4618 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),Z5488,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2018 71),Z6968,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3491⟩,⟨⟨(R u7 Z343 7),Z4800,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1225 84),Z5620,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7268 u108 108),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3863⟩,⟨⟨Z557,(R (R Z4971 u93 93) u109 109),Z557,Z557⟩,⟨(R u126 Z1542 126),(R Z5821 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2665,(R Z7518 u108 108),Z2665,Z2665⟩,(R Z4223 u109 109)⟩,⟨⟨Z777,(R (R Z5339 u93 93) u127 127),Z777,Z777⟩,⟨Z1794,Z6786,Z1794,Z1794⟩,(R u121 Z3047 121),(R Z4388 u93 93)⟩⟩,⟨⟨⟨Z156,Z4650,Z156,Z156⟩,⟨Z1076,(R (R Z5513 u93 93) u109 109),Z1076,Z1076⟩,⟨Z2073,Z7024,Z2073,Z2073⟩,Z3566⟩,⟨⟨(R u65 Z418 65),Z4831,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z5640,Z1288,Z1288⟩,⟨Z2461,Z7309,Z2461,Z2461⟩,Z3990⟩,⟨⟨(R Z595 u108 108),Z4995,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5844,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7690 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z4266⟩,⟨⟨(R Z808 u79 79),(R (R Z5396 u109 109) u127 127),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1825,Z6832,Z1825,Z1825⟩,(R u31 Z3231 31),(R (R Z4419 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4467 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),(R Z5426 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6887,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z3372⟩,⟨⟨(R Z269 u38 38),Z4688,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1132 7),(R (R Z5560 u93 93) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,(R Z7114 u108 108),Z2196,Z2196⟩,Z3647⟩,⟨⟨(R u106 Z481 106),Z4883,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R Z1389 u95 95),Z5691,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u121 Z2548 121),(R Z7384 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4056⟩,⟨⟨(R Z673 u30 30),(R Z5046 u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1698 65),Z6719,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2912,(R (R Z7765 u28 28) u108 108),Z2912,Z2912⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4590 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z944 84),Z5451,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1987 7),Z6927,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3433⟩,⟨⟨(R u71 Z328 71),(R Z4728 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,(R (R Z5580 u93 93) u127 127),Z1197,Z1197⟩,⟨Z2250,(R Z7223 u108 108),Z2250,Z2250⟩,Z3823⟩,⟨⟨(R Z540 u79 79),Z4945,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1432,Z5796,Z1432,Z1432⟩,⟨Z2651,(R (R Z7449 u28 28) u108 108),Z2651,Z2651⟩,Z4115⟩,⟨⟨(R u7 Z707 7),Z5304,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1757 102),Z6757,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u121 Z2962 121),Z4360⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4627 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),(R Z5493 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2023 71),Z6979,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3506⟩,⟨⟨(R u71 Z363 71),Z4808,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1232,(R Z5625 u109 109),Z1232,Z1232⟩,⟨Z2407,Z7275,Z2407,Z2407⟩,Z3875⟩,⟨⟨(R Z569 u28 28),(R Z4976 u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1547 u93 93),(R Z5826 u109 109),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u52 Z2671 52),(R Z7594 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z4243⟩,⟨⟨Z783,Z5349,Z783,Z783⟩,⟨Z1813,Z6790,Z1813,Z1813⟩,(R u121 Z3060 121),(R Z4397 u93 93)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4655,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1088,(R Z5518 u93 93),Z1088,Z1088⟩,⟨Z2083,Z7037,Z2083,Z2083⟩,Z3591⟩,⟨⟨(R u65 Z427 65),Z4836,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,Z5645,Z1317,Z1317⟩,⟨Z2488,(R Z7328 u108 108),Z2488,Z2488⟩,Z3998⟩,⟨⟨Z599,(R Z5001 u127 127),Z599,Z599⟩,⟨Z1649,(R Z5851 u127 127),Z1649,Z1649⟩,⟨Z2825,(R Z7723 u108 108),Z2825,Z2825⟩,(R Z4283 u109 109)⟩,⟨⟨(R u1 Z825 1),Z5401,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1829,(R Z6842 u28 28),Z1829,Z1829⟩,(R u126 Z3303 126),Z4435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4486,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),Z5434,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6910,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,Z3385⟩,⟨⟨(R u102 Z293 102),Z4698,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2210,Z7155,Z2210,Z2210⟩,Z3716⟩,⟨⟨(R u106 Z485 106),Z4889,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1393 u95 95),Z5696,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u52 Z2564 52),(R Z7394 u108 108),(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z4064⟩,⟨⟨Z683,Z5054,Z683,Z683⟩,⟨Z1712,(R Z6727 u108 108),Z1712,Z1712⟩,⟨(R (R Z2926 u116 116) u118 118),Z7802,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4598,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),Z5478,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1995 7),Z6934,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3446⟩,⟨⟨Z334,Z4738,Z334,Z334⟩,⟨(R u84 Z1209 84),(R Z5590 u109 109),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2260,(R Z7244 u108 108),Z2260,Z2260⟩,Z3835⟩,⟨⟨(R Z545 u79 79),Z4953,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u84 Z1438 84),(R Z5806 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2657,Z7469,Z2657,Z2657⟩,Z4191⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z5314,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1770,Z6766,Z1770,Z1770⟩,(R u57 Z3019 57),(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4639 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5498 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u102 Z2059 102),(R Z6995 u28 28),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3530⟩,⟨⟨(R u71 Z367 71),(R Z4819 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1244 57),(R Z5630 u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2432,(R Z7289 u108 108),Z2432,Z2432⟩,Z3883⟩,⟨⟨Z574,(R Z4983 u109 109),Z574,Z574⟩,⟨(R u31 Z1562 31),(R (R Z5831 u109 109) u127 127),(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨(R u52 Z2678 52),Z7615,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z4248⟩,⟨⟨Z798,Z5360,Z798,Z798⟩,⟨Z1817,(R Z6802 u108 108),Z1817,Z1817⟩,Z3104,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4667,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5526 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7043 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3608⟩,⟨⟨Z436,Z4843,Z436,Z436⟩,⟨Z1328,(R Z5652 u127 127),Z1328,Z1328⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7339 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,(R Z4020 u109 109)⟩,⟨⟨Z625,(R Z5031 u109 109),Z625,Z625⟩,⟨(R Z1653 u95 95),(R Z5856 u127 127),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u117 Z2854 117),(R (R Z7744 u28 28) u108 108),(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z4292⟩,⟨⟨(R u65 Z845 65),(R Z5407 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,Z6856,Z1833,Z1833⟩,(R Z3315 u127 127),Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4494,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z906 84),Z5438,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1957 102),Z6917,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3413⟩,⟨⟨(R u7 Z310 7),Z4704,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),(R Z5570 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2232,(R Z7184 u108 108),Z2232,Z2232⟩,Z3756⟩,⟨⟨Z503,Z4895,Z503,Z503⟩,⟨Z1424,(R Z5701 u127 127),Z1424,Z1424⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7430 u108 108),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z4074⟩,⟨⟨Z690,(R Z5230 u93 93),Z690,Z690⟩,⟨(R u102 Z1744 102),Z6741,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2941 57),(R Z7827 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4604,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z997 84),(R Z5483 u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2010 71),Z6959,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3470⟩,⟨⟨(R u7 Z338 7),(R Z4750 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1219 84),Z5596,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2310,(R Z7252 u28 28),Z2310,Z2310⟩,Z3858⟩,⟨⟨Z550,Z4960,Z550,Z550⟩,⟨(R u31 Z1461 31),(R Z5816 u127 127),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2661 u116 116),Z7482,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4200 u93 93)⟩,⟨⟨Z758,(R (R Z5332 u93 93) u109 109),Z758,Z758⟩,⟨Z1790,(R Z6775 u108 108),Z1790,Z1790⟩,(R u57 Z3030 57),(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4644 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1053 117),(R Z5507 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z2069 102),(R Z7018 u108 108),(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3547⟩,⟨⟨Z387,(R Z4824 u93 93),Z387,Z387⟩,⟨(R u121 Z1271 121),Z5635,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7300,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3976⟩,⟨⟨Z584,Z4988,Z584,Z584⟩,⟨(R u31 Z1578 31),Z5838,(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R u117 Z2758 117),(R Z7646 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4259 u93 93)⟩,⟨⟨Z804,(R Z5391 u109 109),Z804,Z804⟩,⟨(R u52 Z1821 52),(R Z6814 u108 108),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4672 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1110,(R (R Z5531 u93 93) u127 127),Z1110,Z1110⟩,⟨(R u106 Z2171 106),Z7054,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3615⟩,⟨⟨(R Z462 u42 42),Z4870,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1338 u122 122),Z5678,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7356 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z4027⟩,⟨⟨Z652,Z5036,Z652,Z652⟩,⟨(R Z1657 u95 95),Z5866,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨(R u117 Z2863 117),(R (R Z7750 u28 28) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4306⟩,⟨⟨(R u65 Z853 65),(R Z5416 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1837 52),Z6864,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z3326,Z4452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4463,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,(R (R Z5423 u93 93) u109 109),Z882,Z882⟩,⟨(R Z1866 u108 108),(R Z6878 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3353⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4684,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5557 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z7072 u28 28),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3633⟩,⟨⟨Z477,(R Z4880 u109 109),Z477,Z477⟩,⟨(R u31 Z1358 31),(R (R Z5686 u109 109) u127 127),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u121 Z2542 121),Z7377,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4044⟩,⟨⟨(R u46 Z665 46),Z5042,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u1 Z1678 1),Z6715,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u52 Z2885 52),(R (R Z7759 u28 28) u108 108),(R u52 Z2885 52),(R u52 Z2885 52)⟩,(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4506,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u20 20),Z5447,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6922 u28 28),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3427⟩,⟨⟨(R u71 Z322 71),Z4724,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R Z5576 u93 93) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,Z7199,Z2247,Z2247⟩,Z3764⟩,⟨⟨Z523,(R Z4938 u93 93),Z523,Z523⟩,⟨(R u84 Z1429 84),(R Z5793 u109 109),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u52 Z2620 52),(R Z7446 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z4103⟩,⟨⟨(R Z702 u110 110),(R Z5290 u109 109),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u106 Z1753 106),Z6750,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u121 Z2956 121),Z7847,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4619 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),Z5489,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2019 71),(R Z6972 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3498⟩,⟨⟨(R u7 Z344 7),Z4801,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1226 84),Z5622,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2401,Z7269,Z2401,Z2401⟩,Z3864⟩,⟨⟨Z559,(R Z4972 u93 93),Z559,Z559⟩,⟨(R u126 Z1544 126),(R (R Z5822 u109 109) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u52 Z2667 52),(R Z7548 u108 108),(R u52 Z2667 52),(R u52 Z2667 52)⟩,(R Z4224 u109 109)⟩,⟨⟨Z780,(R Z5344 u109 109),Z780,Z780⟩,⟨Z1796,Z6787,Z1796,Z1796⟩,(R u121 Z3048 121),(R (R Z4391 u93 93) u109 109)⟩⟩,⟨⟨⟨Z159,Z4651,Z159,Z159⟩,⟨Z1077,(R Z5514 u93 93),Z1077,Z1077⟩,⟨Z2074,Z7028,Z2074,Z2074⟩,Z3568⟩,⟨⟨(R u65 Z421 65),Z4832,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5641,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2463,(R Z7310 u28 28),Z2463,Z2463⟩,(R Z3994 u93 93)⟩,⟨⟨(R Z596 u108 108),Z4996,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1643,Z5845,Z1643,Z1643⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7691 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4267⟩,⟨⟨(R Z809 u79 79),Z5397,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u52 Z1826 52),(R Z6835 u108 108),(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4420 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4468 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z892 84),(R Z5428 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6889,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z3373⟩,⟨⟨(R Z270 u38 38),(R Z4690 u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1135 7),(R (R Z5561 u93 93) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,(R Z7132 u28 28),Z2198,Z2198⟩,Z3649⟩,⟨⟨(R u106 Z482 106),Z4886,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1390 u95 95),(R Z5692 u127 127),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7388 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4059⟩,⟨⟨Z679,Z5048,Z679,Z679⟩,⟨(R u65 Z1700 65),(R Z6721 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2914,Z7797,Z2914,Z2914⟩,Z4319⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4592 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),Z5452,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1990 7),(R Z6928 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3437⟩,⟨⟨(R u71 Z329 71),(R Z4730 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1203 u20 20),(R Z5584 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2251,Z7224,Z2251,Z2251⟩,Z3825⟩,⟨⟨(R Z541 u79 79),Z4949,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u84 Z1434 84),Z5799,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2652,(R Z7450 u28 28),Z2652,Z2652⟩,Z4116⟩,⟨⟨(R u7 Z710 7),Z5310,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u106 Z1758 106),(R Z6760 u108 108),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u121 Z2963 121),Z4362⟩⟩,⟨⟨⟨Z87,(R Z4628 u109 109),Z87,Z87⟩,⟨(R (R u84 Z1018 84) u116 116),Z5494,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2030,Z6985,Z2030,Z2030⟩,Z3521⟩,⟨⟨(R u71 Z364 71),(R Z4812 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R Z5626 u109 109),Z1235,Z1235⟩,⟨Z2413,Z7277,Z2413,Z2413⟩,Z3880⟩,⟨⟨(R Z571 u28 28),(R Z4977 u93 93),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u31 Z1554 31),(R (R Z5827 u109 109) u127 127),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u52 Z2672 52),(R Z7596 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z4244⟩,⟨⟨Z784,Z5350,Z784,Z784⟩,⟨Z1814,Z6794,Z1814,Z1814⟩,(R Z3069 u127 127),(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4656,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5519 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z7038,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3593⟩,⟨⟨(R u65 Z428 65),(R Z4837 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1320,(R Z5646 u127 127),Z1320,Z1320⟩,⟨Z2489,(R Z7333 u28 28),Z2489,Z2489⟩,Z4002⟩,⟨⟨Z609,Z5023,Z609,Z609⟩,⟨Z1650,(R Z5852 u127 127),Z1650,Z1650⟩,⟨Z2830,Z7724,Z2830,Z2830⟩,(R Z4284 u109 109)⟩,⟨⟨(R u1 Z827 1),(R Z5402 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u52 Z1830 52),(R Z6843 u28 28),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u126 Z3304 126),(R Z4438 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4488,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z903 84),(R Z5435 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u117 Z1909 117),Z6911,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3386⟩,⟨⟨Z294,Z4700,Z294,Z294⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5566 u93 93),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2212,(R Z7167 u108 108),Z2212,Z2212⟩,Z3718⟩,⟨⟨(R u106 Z486 106),Z4891,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1421,(R Z5697 u127 127),Z1421,Z1421⟩,⟨(R u52 Z2576 52),Z7396,(R u52 Z2576 52),(R u52 Z2576 52)⟩,(R Z4067 u93 93)⟩,⟨⟨Z684,(R Z5055 u127 127),Z684,Z684⟩,⟨(R (R Z1734 u38 38) u42 42),Z6731,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7808 u108 108),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,(R Z4338 u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4599,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z952 84),(R Z5480 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1996 7),Z6939,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3447⟩,⟨⟨(R u7 Z335 7),Z4745,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1213 84),Z5592,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2261,Z7245,Z2261,Z2261⟩,Z3840⟩,⟨⟨Z546,Z4954,Z546,Z546⟩,⟨Z1439,Z5808,Z1439,Z1439⟩,⟨Z2658,(R Z7470 u108 108),Z2658,Z2658⟩,Z4192⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5320,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1773,(R Z6769 u28 28),Z1773,Z1773⟩,(R u57 Z3020 57),(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4640 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5500,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2061,(R (R Z6997 u28 28) u108 108),Z2061,Z2061⟩,Z3531⟩,⟨⟨(R u71 Z368 71),(R Z4820 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1245 57),(R (R Z5631 u109 109) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2449 u79 79) u109 109),Z7293,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3895⟩,⟨⟨Z575,Z4984,Z575,Z575⟩,⟨(R u31 Z1563 31),(R Z5835 u109 109),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨(R u52 Z2680 52),(R Z7627 u108 108),(R u52 Z2680 52),(R u52 Z2680 52)⟩,(R Z4251 u127 127)⟩,⟨⟨Z800,Z5361,Z800,Z800⟩,⟨Z1818,Z6806,Z1818,Z1818⟩,(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z4404 u93 93)⟩⟩,⟨⟨⟨Z189,Z4668,Z189,Z189⟩,⟨Z1104,(R Z5527 u93 93),Z1104,Z1104⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7047,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3611⟩,⟨⟨Z440,Z4847,Z440,Z440⟩,⟨Z1331,Z5673,Z1331,Z1331⟩,⟨(R (R Z2502 u108 108) u110 110),Z7340,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z4022⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z5033 u109 109),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R Z1654 u95 95),Z5860,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u117 Z2855 117),(R Z7745 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4295⟩,⟨⟨(R u65 Z847 65),Z5409,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1834 52),Z6858,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z3318,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4495,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,Z5440,Z915,Z915⟩,⟨(R u102 Z1963 102),Z6918,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3415⟩,⟨⟨(R u7 Z317 7),(R Z4706 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R (R Z5571 u93 93) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2237 u108 108),Z7190,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3757⟩,⟨⟨Z514,(R Z4897 u127 127),Z514,Z514⟩,⟨(R u84 Z1425 84),Z5705,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7431,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z4086⟩,⟨⟨Z692,(R Z5233 u93 93),Z692,Z692⟩,⟨(R u106 Z1746 106),Z6743,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 Z2946 57),(R Z7829 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4610,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z998 84),(R Z5485 u109 109),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2012 71),Z6964,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3471⟩,⟨⟨(R u7 Z339 7),Z4781,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1220 84),(R Z5597 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2321 u61 61),(R (R Z7253 u28 28) u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3859⟩,⟨⟨Z551,(R Z4965 u127 127),Z551,Z551⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5817 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2662 u116 116),(R Z7483 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4203⟩,⟨⟨Z770,(R Z5333 u93 93),Z770,Z770⟩,⟨Z1791,Z6779,Z1791,Z1791⟩,(R u57 Z3032 57),(R Z4375 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4646 u109 109) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5508 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z2070 102),Z7019,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3550⟩,⟨⟨(R u1 Z389 1),(R (R Z4825 u93 93) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z5636,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z7302,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3983⟩,⟨⟨Z586,Z4989,Z586,Z586⟩,⟨(R u31 Z1579 31),Z5840,(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u117 Z2761 117),(R (R Z7648 u28 28) u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4260 u93 93)⟩,⟨⟨(R Z805 u79 79),(R Z5392 u109 109),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1822,Z6815,Z1822,Z1822⟩,(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4674,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z5552 u93 93),Z1114,Z1114⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z7056,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3616⟩,⟨⟨(R u106 Z470 106),Z4871,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1339 u122 122),(R Z5680 u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u57 Z2509 57),(R Z7357 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4028⟩,⟨⟨Z653,Z5037,Z653,Z653⟩,⟨Z1658,(R Z5867 u127 127),Z1658,Z1658⟩,⟨(R u117 Z2864 117),(R Z7751 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4307⟩,⟨⟨(R u65 Z854 65),(R Z5417 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1838 52),(R Z6865 u108 108),(R u52 Z1838 52),(R u52 Z1838 52)⟩,Z3337,Z4458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20717 ok20717)
