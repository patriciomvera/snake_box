import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s17616 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 6494001592850987663380) (lf 548883) (lf 548883)) (lf 12282388627) (lf 61029942616135) (lf 3506547)) (node (node (lf 10403094675) (lf 936849888703545382) (lf 10403094675) (lf 10403094675)) (lf 14161584323) (lf 62129856897071) (lf 139650191573046)) (node (lf 6375596059) (lf 131956429430928) (lf 8523800679) (lf 136354072559706)) (node (lf 1417261) (lf 121510733373595) (lf 3309867) (lf 8191102041038283653128))) (node (node (node (lf 10000375941) (lf 7969786155846221561878) (lf 10000375941) (lf 10000375941)) (lf 136902151184567) (lf 135805726941383) (lf 3506559)) (node (node (lf 116558232961156) (lf 1044949475108126800) (lf 116558232961156) (lf 116558232961156)) (lf 1468229558850871362) (lf 140203773485231) (lf 2080894)) (node (lf 1335331) (lf 119311307530389) (lf 206716307161176) (lf 9150666053121420951658)) (node (lf 97318390243469) (lf 1826911) (lf 3490125) (lf 6272559594774731063308))) (node (node (node (lf 85771571798148) (lf 882802288551657504) (lf 85771571798148) (lf 85771571798148)) (lf 368669) (lf 925801) (lf 139648446742556)) (node (lf 5972959241) (lf 5436383245) (lf 132507192074449) (lf 131956428636256)) (node (lf 11074289796) (lf 16577667223) (lf 140203773386943) (lf 666607513789169672)) (node (lf 7449468971) (lf 14967070879) (lf 3244383) (lf 7969687071156861091852))) (node (node (node (lf 3288473613) (lf 882806693040783396) (lf 3288473613) (lf 3288473613)) (lf 17114325167) (lf 131407411962059) (lf 100067101294636)) (node (lf 1946378253) (lf 14966989007) (lf 2023669) (lf 136351656640566)) (node (lf 3288653833) (lf 8120967257) (lf 3260687) (lf 792708304429383688)) (node (lf 62126769446959) (lf 123709823844560) (lf 3391851) (lf 6051225691885624573972)))) (node (node (node (node (lf 1597573) (lf 7674593213570546450452) (lf 1597573) (lf 1597573)) (lf 34638307581975) (lf 131407277777123) (lf 3424633)) (node (node (lf 12013723795) (lf 1071957877524906022) (lf 12013723795) (lf 12013723795)) (lf 15235342531) (lf 110620845065368920025317422) (lf 123158187999296)) (node (lf 10671579287) (lf 1745107) (lf 16712130791) (lf 136354475212896)) (node (lf 3020251173) (lf 120410684874907) (lf 3162439) (lf 8560081958509419560968))) (node (node (node (lf 13221666949) (lf 747682203089240090) (lf 13221666949) (lf 13221666949)) (lf 16644571321) (lf 9076870068535266394278) (lf 1277980)) (node (node (lf 12282159251) (lf 8781695118660283990078) (lf 12282159251) (lf 12282159251)) (lf 126457663250626) (lf 9372026984762365821102) (lf 128657088397396)) (node (lf 11476967587) (lf 119311307415701) (lf 1121531563521933496) (lf 1103463281961631756)) (node (lf 792728653582860428) (lf 105785658228184424664121374) (lf 3342673) (lf 7231790286609372577804))) (node (node (node (lf 385055) (lf 1071984262045827104) (lf 385055) (lf 385055)) (lf 11732696719620923834398) (lf 136355549880550) (lf 9371999917527620468764)) (node (lf 1270064574955216914) (lf 1695823) (lf 132507057660081) (lf 136354877866086)) (node (lf 6912663591) (lf 14966907031) (lf 140203706269886) (lf 828743704423596040)) (node (lf 11879702699) (lf 1843297) (lf 3440993) (lf 936825693675978764))) (node (node (node (lf 5436088337) (lf 8560172045895129923620) (lf 5436088337) (lf 5436088337)) (lf 4362592305) (lf 1071986469458690218) (lf 123156845821996)) (node (lf 86322065875085) (lf 16040714443) (lf 2023651) (lf 123158187999296)) (node (lf 7046832165) (lf 136904298930389) (lf 3162395) (lf 6125057697579801018376)) (node (lf 132503030849709) (lf 7181492323) (lf 3244399) (lf 8191048004439824875540)))) (node (node (node (node (lf 106663500726404) (lf 8560226080294565445652) (lf 106663500726404) (lf 106663500726404)) (lf 105015777091735) (lf 131407277777095) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 7969786166841337839658) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1613893) (lf 140203907735787) (lf 139650862661696)) (node (lf 14966579351) (lf 1794259) (lf 2089207) (lf 131957099724906)) (node (lf 26941055082509) (lf 990912328639266970) (lf 3293511) (lf 8560226073697495678984))) (node (node (node (lf 1122436) (lf 8781695098869074690074) (lf 1122436) (lf 1122436)) (lf 12013887643) (lf 9076870067985174806694) (lf 126454307012636)) (node (node (lf 1543675913) (lf 8781695121958818873412) (lf 1543675913) (lf 1543675913)) (lf 119860593516738) (lf 62129856913489) (lf 123159932829786)) (node (lf 12013854883) (lf 9003002017000365523092) (lf 16376496348) (lf 1103509463195516966)) (node (lf 1062946280693858444) (lf 140202833862875) (lf 3473749) (lf 7969660049559096819724))) (node (node (node (lf 1433745) (lf 7969741127546529169444) (lf 1433745) (lf 1433745)) (lf 17114341567) (lf 16644964585) (lf 116559775957036)) (node (lf 14698143899) (lf 7449747535) (lf 1085498367919390896) (lf 139654083887216)) (node (lf 100067236438178) (lf 1108007568621060246) (lf 3350935) (lf 6051207670890045292552)) (node (lf 11745452199) (lf 1585320401457315920) (lf 3391845) (lf 828753600296828940))) (node (node (node (lf 14026940557) (lf 828755801064947750) (lf 14026940557) (lf 14026940557)) (lf 12953567416) (lf 16175177963) (lf 139649520484396)) (node (lf 120956816359564) (lf 1712209) (lf 1859763) (lf 9150593972437638709312)) (node (lf 1400875) (lf 52232909840411) (lf 3326235) (lf 7969732104954111623176)) (node (lf 132503030833297) (lf 15772442819) (lf 3375473) (lf 882786895388737556)))) (node (node (node (node (lf 9463472261) (lf 8560027923010472411158) (lf 9463472261) (lf 9463472261)) (lf 9076653869361651925158) (lf 128108608413863) (lf 3383707)) (node (node (lf 117108525670533) (lf 1044942878038360132) (lf 117108525670533) (lf 117108525670533)) (lf 13222035588) (lf 140203907735727) (lf 1884262)) (node (lf 6509830173) (lf 1531272257522516036) (lf 2023607) (lf 139654083887216)) (node (lf 97318390292621) (lf 15101305045) (lf 3342667) (lf 5682263784414951669772))) (node (node (node (lf 9887652997286160605188) (lf 1044925280483049504) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 11946770586) (lf 860263) (lf 105563585773596)) (node (node (lf 5972877321) (lf 8781695132953935151192) (lf 5972877321) (lf 5972877321)) (lf 1053962173398212802) (lf 1657386792662138928) (lf 136354072559706)) (node (lf 1351717) (lf 14967054535) (lf 1720444884563640382) (lf 5682227753418909384712)) (node (lf 4228259887) (lf 140202833862863) (lf 3440987) (lf 6493929530858903093260))) (node (node (node (lf 1695919) (lf 828759099465662500) (lf 1695919) (lf 1695919)) (lf 140200686117023) (lf 1630363545429098538) (lf 128654404042796)) (node (lf 18143888236565) (lf 7449731143) (lf 974931) (lf 123157516910646)) (node (lf 1035927981531652258) (lf 1777753) (lf 3244301) (lf 7969669054559328321544)) (node (lf 16040452263) (lf 1013431976714764496) (lf 3408231) (lf 675621310113693716))) (node (node (node (lf 1204243) (lf 855785095410728998) (lf 1204243) (lf 1204243)) (lf 4765294659) (lf 1957999) (lf 116560447045686)) (node (lf 4228128799) (lf 132506252353681) (lf 2007253) (lf 136353669906516)) (node (lf 11745468587) (lf 1558297154224209946) (lf 3309863) (lf 6494001586253917896712)) (node (lf 1080969475564880016) (lf 195720049868836) (lf 3482023) (lf 6493992585651732906004))))) (node (node (node (node (node (lf 1161964990027153412) (lf 828753600833699860) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 1466531) (lf 57731273252903) (lf 3252619)) (node (node (lf 12013707411) (lf 972878685722574886) (lf 12013707411) (lf 12013707411)) (lf 15235326147) (lf 69826572574767) (lf 1572928)) (node (lf 4228112407) (lf 1728595) (lf 8523800631) (lf 126458870415456)) (node (lf 26941055131685) (lf 122610245066955) (lf 3326251) (lf 8560036922513145774088))) (node (node (node (lf 11074117765) (lf 8560226081394077073430) (lf 11074117765) (lf 11074117765)) (lf 12886417590) (lf 135805726941351) (lf 94568469331996)) (node (node (lf 954848892909928580) (lf 1071971072872398928) (lf 954848892909928580) (lf 954848892909928580)) (lf 179227241070663) (lf 9372026984762366017742) (lf 119860995244116)) (node (lf 2617548835) (lf 117112149942421) (lf 206716307046488) (lf 9372063010803357253738)) (node (lf 130304007577765) (lf 69825498701915) (lf 3178833) (lf 6493920523659648335884))) (node (node (node (lf 94567664820356) (lf 936845484885409824) (lf 94567664820356) (lf 94567664820356)) (lf 1564735) (lf 991337) (lf 8634058096983858167836)) (node (lf 1269787) (lf 182524299526212) (lf 132507192074417) (lf 136354475212896)) (node (lf 94569074278532) (lf 14967005383) (lf 140204243271902) (lf 6051198663690790535176)) (node (lf 4228243495) (lf 17114587343) (lf 3318163) (lf 738667307118886924))) (node (node (node (lf 2214731785) (lf 1044936279626416164) (lf 2214731785) (lf 2214731785)) (lf 17114325151) (lf 131407411962027) (lf 105564659515436)) (node (lf 18143888187405) (lf 16040730831) (lf 2007267) (lf 139650191573046)) (node (lf 7046832167) (lf 15101272277) (lf 3293455) (lf 101164196823048)) (node (lf 7583703085) (lf 1859683) (lf 3441003) (lf 6125012668180596998164)))) (node (node (node (node (lf 1335443) (lf 7969741118750436147220) (lf 1335443) (lf 1335443)) (lf 101717107957927) (lf 128108608643271) (lf 3449251)) (node (node (lf 14161207443) (lf 8560226090190170095654) (lf 14161207443) (lf 14161207443)) (lf 14161633475) (lf 110621361578709332299202606) (lf 126456722931776)) (node (lf 12819095707) (lf 14698586323) (lf 2040055) (lf 128658296356966)) (node (lf 24741897609229) (lf 999920078253867210) (lf 3211591) (lf 8781442887394336833544))) (node (node (node (lf 13221798021) (lf 936833390257373210) (lf 13221798021) (lf 13221798021)) (lf 12819259563) (lf 8781695141208057757862) (lf 116558702215196)) (node (node (lf 12282224791) (lf 7969930296323065118788) (lf 12282224791) (lf 12282224791)) (lf 1663051) (lf 9372026984762097385646) (lf 131955623329876)) (node (lf 12013838499) (lf 9003002018649834406084) (lf 1121531563521802424) (lf 134703328296992)) (node (lf 1062946280693907620) (lf 12913288357932668928030) (lf 3375445) (lf 7305577262904345001996))) (node (node (node (lf 647215) (lf 6494001601647080685604) (lf 647215) (lf 647215)) (lf 12953575607) (lf 136355549880550) (lf 100067101294636)) (node (lf 10671595675) (lf 5436465227) (lf 132506789224625) (lf 139653412798566)) (node (lf 10847144912193109418018) (lf 16577716375) (lf 1148553160883421374) (lf 7969660047360073564168)) (node (lf 11879702695) (lf 53332690018385) (lf 3490145) (lf 972854491231813644))) (node (node (node (lf 5436219409) (lf 8560226089090658467876) (lf 5436219409) (lf 5436219409)) (lf 35738356162593) (lf 1071986469458493610) (lf 126455380754476)) (node (lf 120956816408724) (lf 14966972615) (lf 2023635) (lf 126456722931776)) (node (lf 7046733833) (lf 136354476007636) (lf 3195163) (lf 6493992579054663139336)) (node (lf 132504104607919) (lf 15772475619) (lf 3285391) (lf 738671705165398036)))) (node (node (node (node (lf 872488965) (lf 101165136347158) (lf 872488965) (lf 872488965)) (lf 101717107859607) (lf 131407277777063) (lf 3219847)) (node (node (lf 1220629) (lf 1044936280431722544) (lf 1220629) (lf 1220629)) (lf 696389) (lf 132507192090799) (lf 1736788)) (node (lf 14966841503) (lf 1728707) (lf 17114783927) (lf 136355146301546)) (node (lf 3288702989) (lf 15101305051) (lf 3342663) (lf 8560289124092278980616))) (node (node (node (lf 1179785) (lf 747687700647411744) (lf 1179785) (lf 1179785)) (lf 12752142506) (lf 1908841) (lf 128653330300956)) (node (node (lf 5972877333) (lf 8781695123058330501190) (lf 5972877333) (lf 5972877333)) (lf 128656686538946) (lf 62129856716849) (lf 126458467762266)) (node (lf 15235080355) (lf 9003002018649834291348) (lf 2089087) (lf 134703329247300)) (node (lf 1433647) (lf 15101321423) (lf 3490133) (lf 8191020978444014092300))) (node (node (node (lf 1695889) (lf 8191102056431446442020) (lf 1695889) (lf 1695889)) (lf 106115691372703) (lf 1925227) (lf 119858310889516)) (node (lf 14698111123) (lf 5302214727) (lf 1085498367650955440) (lf 139654620758136)) (node (lf 126455515504802) (lf 1108004269683425430) (lf 3482023) (lf 6124994647185017716744)) (node (lf 12819226795) (lf 1585320401457315872) (lf 3424613) (lf 7969759128750899150860))) (node (node (node (lf 11879456905) (lf 828759099599880230) (lf 11879456905) (lf 11879456905)) (lf 12953567408) (lf 15906726061) (lf 9371954890327439704108)) (node (lf 1302559) (lf 7584096337) (lf 1728691) (lf 123159530176596)) (node (lf 1342097980676988962) (lf 50033349713947) (lf 3178785) (lf 8191093033839028895752)) (node (lf 132504104607889) (lf 15772442787) (lf 3408241) (lf 936830091722489876)))) (node (node (node (node (lf 10000343173) (lf 828753600967917590) (lf 10000343173) (lf 10000343173)) (lf 9076653869361651925142) (lf 131407143526599) (lf 3408255)) (node (node (lf 85771907383428) (lf 1071964475802632260) (lf 85771907383428) (lf 85771907383428)) (lf 116561454579844) (lf 140203773485287) (lf 1917034)) (node (lf 6509830161) (lf 1531272257522515988) (lf 2039929) (lf 9150639029324633423974)) (node (lf 130304007577771) (lf 15101304989) (lf 3391821) (lf 666609712812425228))) (node (node (node (lf 95118293082253) (lf 792724797103849504) (lf 95118293082253) (lf 95118293082253)) (lf 104465551409306) (lf 7584161895) (lf 9150449837458353291292)) (node (node (lf 2214764553) (lf 8781695136252470034526) (lf 2214764553) (lf 2214764553)) (lf 5436432453) (lf 1657386792259289136) (lf 139652607492186)) (node (lf 368677) (lf 14967054487) (lf 1720444884563509310) (lf 630578716770140168)) (node (lf 7449485359) (lf 140202833862815) (lf 3473755) (lf 6051225687487578062860))) (node (node (node (lf 113261375897744) (lf 7969786163542802956324) (lf 113261375897744) (lf 113261375897744)) (lf 12819292335) (lf 1630361895557480490) (lf 131952938975276)) (node (lf 18143888236557) (lf 7449862223) (lf 811091) (lf 126456051843126)) (node (lf 3288653861) (lf 66526963769429) (lf 3162383) (lf 693629111553441800)) (node (lf 16040583343) (lf 123709958095064) (lf 3424615) (lf 6051207677487115059220))) (node (node (node (lf 1812111379) (lf 882806693175001126) (lf 1812111379) (lf 1812111379)) (lf 5033746499) (lf 62129856929895) (lf 126456051843126)) (node (lf 6375612447) (lf 131956429430990) (lf 8523817079) (lf 123159932829786)) (node (lf 11611234467) (lf 1558295504352788506) (lf 3457321) (lf 828753600028393480)) (node (lf 1466419) (lf 195719646969892) (lf 3359091) (lf 7969732111551181389844))))) (node (node (node (node (node (lf 1204357) (lf 7231871355800711905300) (lf 1204357) (lf 1204357)) (lf 1466515) (lf 61029808136231) (lf 3375481)) (node (node (lf 14161191059) (lf 999900283486847014) (lf 14161191059) (lf 14161191059)) (lf 13624729795) (lf 69826438324327) (lf 116561118134336)) (node (lf 6375596055) (lf 6107603027) (lf 7986798647) (lf 128657893703776)) (node (lf 3288703019) (lf 122610245066907) (lf 3277119) (lf 828759097586614280))) (node (node (node (lf 13221601413) (lf 8781695096670051434518) (lf 13221601413) (lf 13221601413)) (lf 136352328261814) (lf 135805189808295) (lf 100066027552796)) (node (node (lf 116558702747780) (lf 1044953873154637912) (lf 116558702747780) (lf 116558702747780)) (lf 1468229558850871362) (lf 9372026984762366017710) (lf 123159530176596)) (node (lf 2886000675) (lf 121510599237829) (lf 136904835801273) (lf 9372063014101892137072)) (node (lf 130304007577741) (lf 69825364451359) (lf 3244369) (lf 828743704692031500))) (node (node (node (lf 94568470151309) (lf 972874282441244704) (lf 94568470151309) (lf 94568470151309)) (lf 69823350956087) (lf 8121098345) (lf 9150593952646429409308)) (node (lf 1270031589472165906) (lf 182524299526156) (lf 132507057856721) (lf 139653010145376)) (node (lf 11544076420) (lf 14161600663) (lf 140204243271870) (lf 6124985639985762959368)) (node (lf 7449468967) (lf 17114587295) (lf 3342687) (lf 747674506507845644))) (node (node (node (lf 5435957257) (lf 8560145024297365651492) (lf 5435957257) (lf 5435957257)) (lf 9371810785588483047582) (lf 131407411765419) (lf 116559775957036)) (node (lf 2214830093) (lf 13893198023) (lf 2007251) (lf 116561118134336)) (node (lf 7046750217) (lf 16711885013) (lf 3326223) (lf 972852292208558088)) (node (lf 7583834161) (lf 843875) (lf 3457387) (lf 7674539170375017906196)))) (node (node (node (node (lf 1597587) (lf 8191102047635353419796) (lf 1597587) (lf 1597587)) (lf 101717107957911) (lf 128108608643239) (lf 3473785)) (node (node (lf 12013756563) (lf 8560289140584953397286) (lf 12013756563) (lf 12013756563)) (lf 15235375299) (lf 110621361574202983892762670) (lf 128655746220096)) (node (lf 14966579355) (lf 14295916739) (lf 16712130743) (lf 131956831289446)) (node (lf 3020251149) (lf 999920078253867162) (lf 3227975) (lf 891813890416492552))) (node (node (node (lf 1122313) (lf 972862187813208090) (lf 1122313) (lf 1122313)) (lf 12819259547) (lf 9076843046387410583718) (lf 119857237147676)) (node (node (lf 100066162565266) (lf 8560226106682844512324) (lf 100066162565266) (lf 100066162565266)) (lf 7181393995) (lf 9372022478413690945710) (lf 136353669906516)) (node (lf 15235063971) (lf 9003002018649834406036) (lf 2007277) (lf 1103509463061299236)) (node (lf 1062946280693907596) (lf 15101321435) (lf 3391829) (lf 7453151215494289850380))) (node (node (node (lf 1216014783430770704) (lf 828753601907441700) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 12953575599) (lf 16108036326) (lf 105564659515436)) (node (lf 10537361555) (lf 5436465223) (lf 1085498367919587536) (lf 136355146301546)) (node (lf 127005338427555) (lf 1108007568621060294) (lf 3227907) (lf 8191020976244990836744)) (node (lf 12819243183) (lf 53332689952801) (lf 3514795) (lf 7231862344203410636812))) (node (node (node (lf 9731940489) (lf 8560289139485441769508) (lf 9731940489) (lf 9731940489)) (lf 106115691389105) (lf 1062978719843958954) (lf 131952938975276)) (node (lf 120956816408716) (lf 16040714439) (lf 2023603) (lf 128655746220096)) (node (lf 7046832137) (lf 1794139) (lf 3244315) (lf 828752500516749320)) (node (lf 106114751766673) (lf 15504007363) (lf 3309935) (lf 747678904554356756)))) (node (node (node (node (lf 2483101701) (lf 972859988789952534) (lf 2483101701) (lf 2483101701)) (lf 105015642841239) (lf 135805324288199) (lf 3416479)) (node (node (lf 5704491029) (lf 8560226095687728234544) (lf 5704491029) (lf 5704491029)) (lf 14228693186) (lf 140203907735783) (lf 1785946)) (node (lf 6509830175) (lf 1728659) (lf 2023655) (lf 139653681234026)) (node (lf 3020201997) (lf 14832853205) (lf 3195211) (lf 8781695088973470040072))) (node (node (node (lf 9664798852) (lf 792723697592205344) (lf 9664798852) (lf 9664798852)) (lf 12752142490) (lf 7584161895) (lf 136349911810076)) (node (node (lf 2214780937) (lf 8781695125257353756746) (lf 2214780937) (lf 2214780937)) (lf 128657491869899) (lf 62129454063665) (lf 128657491050586)) (node (lf 12013887651) (lf 14564352199) (lf 69826438225983) (lf 1103512766159634536)) (node (lf 3288719403) (lf 17114603743) (lf 3359067) (lf 8559955859918876213260))) (node (node (node (lf 1433759) (lf 8560036937906308562980) (lf 1433759) (lf 1433759)) (lf 140200686117047) (lf 61030076604459) (lf 123156845821996)) (node (lf 981871590655615122) (lf 7449731147) (lf 1085497268139327664) (lf 105565330604086)) (node (lf 126456052375714) (lf 1108007568620961942) (lf 3514795) (lf 6493929528659879837704)) (node (lf 16040452267) (lf 1585320401054597152) (lf 3457381) (lf 7969786150348663422988))) (node (node (node (lf 14026940553) (lf 7969786164642314584102) (lf 14026940553) (lf 14026940553)) (lf 12953518256) (lf 16175177901) (lf 105565330604086)) (node (lf 2214846491) (lf 12396716473473078771728) (lf 1108019663920054450) (lf 126458065109076)) (node (lf 10994736874783114616866) (lf 1558297154224275530) (lf 3326241) (lf 8560027915313891016712)) (node (lf 864788446912544912) (lf 1053968771877191842) (lf 3441009) (lf 972858889278324756)))) (node (node (node (node (lf 11074084997) (lf 7231916392896497319958) (lf 11074084997) (lf 11074084997)) (lf 9076626847213796245654) (lf 131407143526567) (lf 3441023)) (node (node (lf 954848892909928580) (lf 936857586492899398) (lf 954848892909928580) (lf 954848892909928580)) (lf 14228693124) (lf 131407411994831) (lf 1966192)) (node (lf 6510092321) (lf 1531270608053633044) (lf 1693419988264484952) (lf 9150666050922397696102)) (node (lf 95119232770189) (lf 14832803997) (lf 3440973) (lf 6051198665889813790732))) (node (node (node (lf 95118293049477) (lf 101166210138144) (lf 95118293049477) (lf 95118293049477)) (lf 532525) (lf 8121032807) (lf 119857237147676)) (node (lf 5972959253) (lf 5436432397) (lf 132507192107241) (lf 126458870415456)) (node (lf 94569074278532) (lf 16577667271) (lf 1720444884026638398) (lf 5534689829625983565832)) (node (lf 3154468903) (lf 14967070927) (lf 3490139) (lf 6125012663782550487052))) (node (node (node (lf 1187857) (lf 8560081973902582349860) (lf 1187857) (lf 1187857)) (lf 12819292319) (lf 13355938164155175485482) (lf 136350985551916)) (node (lf 15944730714125) (lf 14027448523) (lf 679987) (lf 128655075131446)) (node (lf 2617548809) (lf 6510288981) (lf 3211535) (lf 738665108095631368)) (node (lf 1450033) (lf 123709958095056) (lf 3457383) (lf 828744804740546580))) (node (node (node (lf 1812127763) (lf 891813892429758502) (lf 1812127763) (lf 1812127763)) (lf 13356277955) (lf 69826572574827) (lf 131953610063926)) (node (lf 2080595991) (lf 123159329751184) (lf 8121147495) (lf 128657491050586)) (node (lf 15772000427) (lf 122610379350219) (lf 3195179) (lf 7674593206973476683784)) (node (lf 1499315) (lf 195720049623076) (lf 3391859) (lf 8191093040436098662420))))) (node (node (node (node (node (lf 1335429) (lf 7453232284685629177876) (lf 1335429) (lf 1335429)) (lf 1499191) (lf 108203214782563847118798886) (lf 3408249)) (node (node (lf 10403111059) (lf 1044936279760633894) (lf 10403111059) (lf 10403111059)) (lf 14161600707) (lf 69826438291503) (lf 119859653066816)) (node (lf 6375858207) (lf 6107586579) (lf 17114800375) (lf 131956428636256)) (node (lf 26941055131661) (lf 122610245001371) (lf 3350935) (lf 7969786148149640167432))) (node (node (node (lf 11074183301) (lf 738675003700281370) (lf 11074183301) (lf 11074183301)) (lf 16644513974) (lf 9076870068535266394310) (lf 105563585773596)) (node (node (lf 1252030385236402194) (lf 1071984267011932264) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 15503777987) (lf 8855513644349823500462) (lf 126458065109076)) (node (lf 11208532131) (lf 121510599237781) (lf 1121531563521933528) (lf 1103509461182251016)) (node (lf 130303739076749) (lf 12913153249393756454942) (lf 3293521) (lf 7010429357724455305228))) (node (node (node (lf 94568470126724) (lf 127555697704992) (lf 94568470126724) (lf 94568470126724)) (lf 11732417495893667069982) (lf 136905372803303) (lf 9150638988642703196188)) (node (lf 10404368998033204142098) (lf 182523896823820) (lf 132507057856689) (lf 128658296356966)) (node (lf 1368103) (lf 16577716423) (lf 140204243140798) (lf 6493920521460625080328)) (node (lf 7449600047) (lf 9371954918371161129118) (lf 3408225) (lf 792710503452639244))) (node (node (node (lf 3288604689) (lf 8191237164420267802660) (lf 3288604689) (lf 3288604689)) (lf 1581121) (lf 1071986469458690250) (lf 119858310889516)) (node (lf 1946329101) (lf 14966972619) (lf 2007219) (lf 119859653066816)) (node (lf 3288637449) (lf 16711950553) (lf 3277079) (lf 1044909887320227848)) (node (lf 106114751783085) (lf 876643) (lf 3506539) (lf 7969687075554907602964)))) (node (node (node (node (lf 1597603) (lf 7969786154746709934100) (lf 1597603) (lf 1597603)) (lf 105015777091751) (lf 135805726957799) (lf 3506553)) (node (node (lf 14161240211) (lf 8781695105466144456742) (lf 14161240211) (lf 14161240211)) (lf 8338874188302428700867) (lf 132507192090855) (lf 136352327729216)) (node (lf 12819095703) (lf 14295916691) (lf 17114783975) (lf 139653412798566)) (node (lf 3288703013) (lf 999920078253801626) (lf 3260743) (lf 1044936277747367944))) (node (node (node (lf 9664798852) (lf 828753601236353050) (lf 9664798852) (lf 9664798852)) (lf 12819194011) (lf 9076870068535266164902) (lf 123155772080156)) (node (node (lf 2214780949) (lf 8560262135479863541828) (lf 2214780949) (lf 2214780949)) (lf 12175328519692063694914) (lf 1974385) (lf 139652204838996)) (node (lf 11476983971) (lf 9002984002601856041108) (lf 1941725) (lf 134702523793446)) (node (lf 1062944631225090188) (lf 123710025195727) (lf 3424597) (lf 7674512144379207122956))) (node (node (node (lf 1302673) (lf 7674593222366639472676) (lf 1302673) (lf 1302673)) (lf 12953575583) (lf 16644907238) (lf 1409068)) (node (lf 14698127515) (lf 6376005711) (lf 1085498367919587504) (lf 139653681234026)) (node (lf 127005875298467) (lf 999917878626533526) (lf 3318163) (lf 675614713043927048)) (node (lf 16040468655) (lf 53332287299617) (lf 3375461) (lf 7969732107153134878732))) (node (node (node (lf 11879456909) (lf 8781695104366632828964) (lf 11879456909) (lf 11879456909)) (lf 106115624272048) (lf 1071985919098699946) (lf 136350985551916)) (node (lf 990878240020267148) (lf 16040845519) (lf 1859795) (lf 136352327729216)) (node (lf 1333122667527847972) (lf 52232909905995) (lf 3277083) (lf 7674584199774221926408)) (node (lf 132504104607917) (lf 15504007331) (lf 3342703) (lf 101165002129428)))) (node (node (node (node (lf 1409392645) (lf 7969732112650693017622) (lf 1409392645) (lf 1409392645)) (lf 105015642742935) (lf 135805324288167) (lf 3359103)) (node (node (lf 117108525670547) (lf 8781695110963702595632) (lf 117108525670547) (lf 117108525670547)) (lf 116561454579844) (lf 140203907735759) (lf 1835104)) (node (lf 4362346525) (lf 14698569923) (lf 16577781943) (lf 136355548954736)) (node (lf 97318390292645) (lf 14832853149) (lf 3244363) (lf 5534689831825006821388))) (node (node (node (lf 1155085) (lf 101166075904032) (lf 1155085) (lf 1155085)) (lf 12752076954) (lf 8121032807) (lf 139648446742556)) (node (node (lf 5972959255) (lf 8781695128555888640080) (lf 5972959255) (lf 5972959255)) (lf 128657491845314) (lf 1657386792662138960) (lf 131956025983066)) (node (lf 15235113123) (lf 14564352151) (lf 1720444884563640414) (lf 5460866824533992112136)) (node (lf 3288719399) (lf 15101321375) (lf 3391835) (lf 8781316788803793485836))) (node (node (node (lf 1695903) (lf 7969759141945038684196) (lf 1695903) (lf 1695903)) (lf 140200686117039) (lf 1630363545429098570) (lf 126455380754476)) (node (lf 1286173) (lf 6375989319) (lf 974947) (lf 119858981978166)) (node (lf 126456052433063) (lf 1108007568218308758) (lf 3195149) (lf 828744803935240200)) (node (lf 12819226791) (lf 123710025179345) (lf 3506533) (lf 8781695091172493295628))) (node (node (node (lf 14027202705) (lf 8560081975002093977638) (lf 14027202705) (lf 14027202705)) (lf 1597507) (lf 131957302050988) (lf 1490998)) (node (lf 2214846487) (lf 132506252353743) (lf 2040053) (lf 131955623329876)) (node (lf 1342130966160048171) (lf 1558297154224275482) (lf 3227943) (lf 8781388844198808289288)) (node (lf 1080961229026328720) (lf 195720049868868) (lf 3457393) (lf 6125057704176870785044)))) (node (node (node (node (lf 13221568645) (lf 7674638250666331865110) (lf 13221568645) (lf 13221568645)) (lf 9076653868811560468630) (lf 127008828350631) (lf 3473791)) (node (node (lf 116558702747794) (lf 972888582535184458) (lf 116558702747794) (lf 116558702747794)) (lf 179225630400578) (lf 131407411994799) (lf 2031736)) (node (lf 87046201075363972919820304) (lf 1531272257522401300) (lf 206716307161192) (lf 9372063008604333998182)) (node (lf 130303739125901) (lf 1008927827197329564) (lf 3457357) (lf 6124985642184786214924))) (node (node (node (lf 774704907479523460) (lf 1044926379994693664) (lf 774704907479523460) (lf 774704907479523460)) (lf 532509) (lf 8121098345) (lf 123155772080156)) (node (lf 5972860937) (lf 5033730061) (lf 132507192107185) (lf 128657893703776)) (node (lf 11544076450) (lf 14564253847) (lf 140204310388927) (lf 5682263782215928414216)) (node (lf 4228243499) (lf 17114587355) (lf 3162463) (lf 7674539165976971395084))) (node (node (node (lf 2214731789) (lf 8781442902787499622436) (lf 2214731789) (lf 2214731789)) (lf 17114325175) (lf 131407546245323) (lf 139649520484396)) (node (lf 1946378261) (lf 14027448519) (lf 1666396739890462770) (lf 131953610063926)) (node (lf 7046750245) (lf 8120901717) (lf 3244303) (lf 747672307484590088)) (node (lf 7583703087) (lf 123709958062288) (lf 3359083) (lf 7969669061156398088212))) (node (node (node (lf 10134659219) (lf 909828290939273254) (lf 10134659219) (lf 10134659219)) (lf 13624713411) (lf 69826572574823) (lf 136351656640566)) (node (lf 4228112411) (lf 131955422773392) (lf 8121147447) (lf 131956025983066)) (node (lf 1053937981860438178) (lf 121510733439179) (lf 3244331) (lf 7969741112153366380552)) (node (lf 12282388643) (lf 1892455) (lf 3424627) (lf 8560027921910960783380))))))
set_option maxRecDepth 524288 in
private def p17616 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf415d87a8940712e4500c5530c1927fe3d880b90f2d27f6111852a8b07161c2c149fb804e02824fcc02b028127de015801093eb0fb428b84f493e7014c02885410951100616c84010549275e17289d693e311644f7c24302e208ca4f6c5bd0c4216ec2ef847d08ae135c29b49eb834a01bc02149e98496279e0fe823293cb0f941fc49e38b9618824f0c5af0c39277e1cc8530814b0e64195409f814a001404f49dd88fa14e24edc30b06552766238853093af0a1415449d587ee274e2e685e293a311cc298429d80520a6214ac29500120a7214bc27f052d273e1d183d2939b0e54185832c939716b42e883f709b60c624e4c30b0661271e28c8356938b0c2419749c38bbe116a4e0c309065926fe0be8238937b0d641ec49bb89ce14c24dcc3a306f126de3038520936b0e5c4d9c0cf071926c6185838a83e307a40f849af89c214c24d6c05b05f20f7224cc49900b526ae0f78272935305f423449a782fa08ca4d2c1ef09a1268e30485e2858b0bcc16249a18b72267e3048520933b0f9c22d437b860a0dea09ec0050279266e01280409333038c01c4247837209ac123499787d6119a4cac39b01e1006600c8040870b0ef4188838a811f0e1404744b18962100424449938a2215124c8c0730069263e19b838a931b0424056496986220e4c1d6838a88430fcc4b4441b8836108427a498b87ea13d24c4c0210081261e27c8530930b0e74298428785120a1c27a456b837e15aa4c1c2df05512606184832a92ff125c2a1494f80ee253a4bec2cf0ab525ee28883b50a8d25e608880ac92ef0014017497588e212442354973839e130c0fb44c9899214c24b8c05905f925be13281fd047125b60fc8475035d25ae0e6811312b9234608988d092b309e414f48d788e606ba468c1db11a11866238846c8c2b003c0a0461191a60502305c2df05f9131626285308c07003c14c460189ee14c20d3c1a70a6117fe2da837485030a0c14084f48bf314441da85428bdf006c01745ed85a625622f5c2cf0bd5179601388d685430b3415045db8c1617fa2e9c60b0bb5173630585d28b3718542cd40038c06000a2adc6110ab5172e2e685ca8b7b17342de45b38b9a16ca2d0c5cd0b41177e2fc85e48bbb17e42ee459f8bf2167a2eac5f90ba9171630c85de8b0f161c2f745c38b0e17122d4c5870b5115362e185ec89bf180426f40038a9a000a487c50b121d149e27b8526865b13e4196433389f20cca197c4f9065d0cae27c832a866313e4198452989ee14a2295c4f70a5523ce28488f292d30fc40084967801a0aa24b2c473035916662c385988ad318442b4456183aa12b2026c5610099245600c8914919b00744664963809e00ca4b0c07712bf0b7c02d495d80ee0b8402d495b80e600ca01ac01f0069256649689268c2701dc4ab45958c2616524abc1c900b507c60f8805a92ab072c02d49278596249a4a9c4c1085915962b2804c92a30f34275455b8ab601322fec6150bfa137a4a7c4cb03f117ae1e682f48b0b17ac2c2494d830207d22c0c5c30b01252e09481ac929301fc0a245938b0e164a0cec19d025204f22aec55d009915ae026856b018913ae02682f509d6156a48fc127123d15ee03f810f01590686182831882df250c0b7857b0c1900fe03781a1007d15462a885a8928f072c0a8457b8bf215ea4a2c1cb1231250e27d851e8b6f18542db494188f210a249fc3d306021482304c60b0c11158e2b1804c8b5b18542d6493d886e231230bc6190c2e242249dc2e300b524e617783c6828b043c0a24937803a00c249ac075006524ce0928405029515de30185769263006c01845578c26155a497c8bd0b9d15e626f85790b9d00fe011803e8afb184c2be492d8b26154602685510ac9157e2af804c925709e4494c04d0542157c2c6c6030b19249e13d82a4924b0074017492385ba016a490c4850cad247e0eb820f02a115be2f5856e8ad715ac309855c8bf701fc05645798c3217ea2a7c54f0af1247622b891b8c36178630a85e0828b0844056413f827e001c0a24919824e05422fbc61f0972154e2a985f6917f22fc28e49178012003c09e491580da00ba489c35106a60bac46548c189f62302488c4950a89243e27c83650a552436098813309e915562d985210aaa183a485c11907a5242627d853a920f143427b82210a5523ce27b88f2920b13ec290490391a60042480c5030a7523fe2d686150b8d23f6182831a8bff17fc26f45af8c1616ba47dc5070a8923e61dc88ec91ef16ac2dac6190b6923d62da86190c0923ce223852691e308d411b820302fd23be13988ed83e607ac02d48eb801600341fa48e9826e07540bf48e783a205fa2e4c537096e185c30c85f08603182430585c885f70bec029830091cb00140068296825704ac094823891c708d411c812911c3074c0bf48df84a208d246ec08301350d56142835491b70b9414282b891b301fc04d48d78136002c0a045678bd6159a46ac2a9082b102c20a84f491a704ac09684f491a30bbc02d48cf89d213bc1a845bf8c2216fa466c073005d16262c484eb8c22168a1aac2e505610d3e1aa84eb069d232e13e82a891930b841e348c789fe0d8429048c58a3e0fe4461c6070ba318542e848c18a3e14e445fc605117b186430b408f811e0352187c4ff0a410c36186830f0021056609781d102b1) (ReplayFast.packedGroup 6 0xaac4db8b438b3616b45a14b4b83de05c4155899d0bc6179c2e685a105260fec1638139006e06c2385c4370a3d118626a82e908c205443854b49852629325a3c25f0a26151a584c44716112d161c68aec88b70a4c22d4b43863e039c1634b418a2a109a59fc1fd13e92cf614282e505650e361cb80cf071925be06a896e96772b3c2a348f591ea0dea54acb3b0216043c54a8238967708cc11b84ed02120d5a59cc23302160352186c30d06560cb413f809700212cde21f869c966b0d641a64b338b8a17c2598c503048a14e24e1c6d313861b0a597c00d00120282596c51506992cae1b38b298a160d322d9c5b30bad268627d835b1342294a593c631047e1a2a585cb0b0c592c9627784e906992c8e10d8b218212021c06a4b1f887e12e258ec635047e1a3a58dc26504692c661258a8095972b2c2f149c39386294a58bc6070a452c5612180c304692c4e2f08b118be612da587c50108fe14da586c81302a210aa585c23f0d0d2c2628484268e1b11f4242870c960f0a2c00684f70a160d5c53881fd0159294e1828a52960b1a1c34286890d1e1a4457bc30514a613ec57b4b0380220814580c31509e92bfe283897e91ef0c141bd88f70631116e1f3845b07ed26be4d7897e95fb0c5405489c695f7272c3034af98012050257bc8f50a3d270e1f389c30b75274e17484d092a707b40d843018602148a22dc9d308b5185e30b852088bb0fa4242845c917f11f421f88be8e17254c2b044e58e161c421c6c38d09ca14c257ac637047e1a42579c47f14292bc64d785469347268c5324aef93a60fe2576c629047e1a0a575c6070a392ba6315823f0d092b9e319823f0d192b96113827095c7141c2a34ab589f62aa627f8680954b00ac14c456b81fe15aa53ac2e91569293621b8aa4887b10f452644b185b212c22f6c0650bd9298e2398aa889b711f426d4101820229d2507c4f914c5266603b8a0e802f005c4cc45eb80d217aa499c1c112650e3e1cb838e95930e545644ac182622b02559c1cb15652ac60868ab0954304345504ae1886a2792553c2451201281e1cb8a06931b021c4c648e9881a2a9a047c10d011d011e23188e8808b11d42388ad3008e014c022804315b2002415b404788ea11c456982b505662b64004804695a72b4c56e804295bf0ad4159830b04fe0cc24d9c2b505660a2c4d94add800e002456dc17f00b20aca1c7c0cf071d2b662978ad7819e2b561c684f304712b4e028805302fe003c1594ad185e60f42567c4ed04652b360ee82729597182428f4ac9819e2aea53cc1fd0431095612a8a78958f10e409d89e4958b072c0ab4ac3801600140a04ac18416055255fc12702a920b617481d508ca129a2a0c2ef022615041e3414b824a052a1fdc29307f51f2e120865c8f831f043e5882c8e1f1c2c387847b0e291c2e23f847d0e15238e11c819711c52af61e782f4803301b400c4abb86160e3255cc3ef002122fe27d88bf0a6d2ade2088a7c956b119415948e7825e239a559c41302ad2ac61738387078d2abe09d8622955b07d423a81f895570e6c54744a580fe083405644a3894601642524aa982fa06aa553c4e909c613bc48681cb02a513ae0dc806b096a13aa552c4fd07ca29a428f4aa38a4a1142550c38701a91f0607180d90f812a7e29884c703ed2a7630685229537159454cc5c3074d2a5e23f824514292a5627683569527132c17f4a918c2e250a547c4750a611e2628385268f0711d4228475b89de13a41a9442f8f121e0a215c42f09d210aa39fc4fb0a6d1cee1ca85308e731ce43a0873701b61cfa39cc7390e7603743ad473981c6036439c4a1d925a2872546c5070a512a2e0f782749027143411085288fdf056c0ae87868eaf02bc3ab47dd8fde02d405d87dc8fdf1fbc0588812864f0c9c298478982b61e22544c19703e92a1e1288272909f0e5c298476f909e05943b7485982c2057442c4a8582ba1e42541c3810561091e07c8246950307f411a4a7f803e00c253ec2ed055129ee13f82b094f3144c2a24061837601842af4a77921a054253ac371019129ce082856294e30c4c14684f494df001c04d414b837a052a230c2e908c20a341594a6d86c628b2535c5df0b7529a630385d107ed12f628388fb097a149a533c4950a1e150a532c4fd0a39298e184851909e92986226852694bf0f9c1fb4a5d87360f724f6c51304aa151a26dc3a313da136c26c8a5b88ae246c29b49ed874627b45294a5989f6147252bc5a10bad295628c834c93ab0f9c4ea845694a70e8c1ba4a5187ce173c2e28456949f077425c4a4d8292221a488c50f1221292e09d83fc949322f429c4a478526137e26f8a458b660c62521c0a101dd29061498318947f11e429c4a3d8a5e06b251dc39906c6270251cc7eb01b61e7251bc13b146b0f9c1fc4a3386160e42518c52f01d9102620484f4945f05040d74a2d876a0f6a295c50b0a551efe07180d90f7d1f2e06e87ca945724b414f4a2983a204bc0a94a278396288209bc135026e13d2512c4f5026e08e2511c1b50ac528860938152943f0b5413d84050549287620282a2943705b44434a198386041c2af4a17804201bc0cc8042942b140429c4a13839205fc0fb8a1188e2119a507c4cb05be0bfa30bc6170c0928361f388c494170c141bb4a099186147a503c31113650fee1f383fa940b)) (q (ReplayFast.packedGroup 6 0x19652e8636806f00dc16380df01a2236c15582b5056e0164029805705920b74174800d001209dc4d284cd086601ec1cd83d906b2019435c8305058501961e484af00ca117203dc17902e2116a032c30509f6296430385ad0b6e038418d837506f601ec1d280c50ada15c42c685a9054a00bc114878d113a019417a445d8c5a0f9c1cd89bd169100de16380df01a218dc1cd86bb060a0aac15a82dd137a00da070c3e9060a16dc2f085fd06f6038422e46b182e208e2344c8df0d11167e24285010a6d0b1e06882c70b3e25ba310c5fd136d16f614989ca8b3f26b415586b10d721b0c4e183e7060a294c1d181710b7216f44f486210cfe240428182430b3e176a2ddc30507ce13ec52983a30b7216ec2de85db0bbe18840fd899d13de24224d9c3e714b2181c2e885e107f206244ce46b189f60aac15a82dd05d2133421983e70d622bdc32a89af82762312358c6b106b60a4c59649ad85561aec36986c5060a0d6c161c293058616c418c496f858e034415586910d8e25bc58284430d1d25be46f89a1127b08f432e48df847a1952363c687047a194a348c65f0bcf08f434842c781a20b1c0f786c705691686121859f83f608ca163c2c701a2236c15582b5056e0164145859f0d720c144e1803702e20d6454a459f8b3e1ac4182835f006d167e1ad8b4a858f034415586bb0da61b14182835b006f0a4c18c85b10baa167c2ef83fb058e267409c803702e206ba06fc5a101be237a2d0c0df01ae034415a82dd05d22694573438d89da2c6a070c1710bcd037e06880e101ae236c15582b5056e016402b82dd05d20034004828d01aa028c06f89a5163223c412185a081bf035c15a8053056e0024020827f001a015c02c82ab01bd0386068838d01c1179e06181fb04710e3606b82ab056a0adc02c805705ba0ba4007800d099a26940bf80d5086608dc121838d07be0d641f3829304822cb432f40e181a2035c15582b5056e01640298057001a002413f80410146037e06f817102f1037e06b899d0bce2c2c2de837b01be038414987a882f303540bc47cb8c2a1acc52986bc82f325bc11b40d181a211d40bc87cb0c571944120862a924305c44ce47cb81a211d40bc87cb0c6611d446f491d83fa27a4125850d0442239c10c47cb85561f2c1498195133a06340c48b0c832b0a4c0ca47cb8d1a03420bcc52f02f22b62395c2410c611c2e286822104311a3623a864e82f711d41f3817b0cae115c2f185cd08720fda2cec3e509fa24f22a1c23d0d190e0611e864e82f7248432f40e78a0e150a068c0d101ce0e042ce817b0c4f188c11e86268b3b0e5c4d789b2870303441c080e685870f9c2ea859f0bbe297c1618b4508ad0e060bd81e886ff150c23c8456863f13f438540e781ce1cac1bf862b06fe034418f437f81ce1cac068859d0c460aac31987e90c6a13dc59e823d0f961804313843306fe0e044f48239046e13b4278824d0a5209b453b86c7099e10b425647e988861f2e14983e708b60fdc0c68a568e570e5c56b459d81a2167446f461587d2121422b459d81ce2cf406882ab0b3a18541c082370472090c27881fd0b430f9c12087cb0cbe192c28185a108f2121458486568c2b167406886010f95167607380d1055616741c98381046e090c1c6c3e70526090432f865509f60e341ad82c316862cb4178861b086628fc266459d855614c41f38293071a0b1c072859c8b43247429c459d852a1caa1c6c59d0b9a110c1fb41e9847e07a20bcc17915ba2b4c2d040e781ce0e34068817915ba2b4c31583970b43033c521438d81a2039c18fc2410ca1039e06881710556039c1c68633071a188c149899d032b178c2f385cd0b420fec0ca82c681cf03440bc8add02e2035c051861511be0aac12087cb0c02267414983930702178c2f386550b5e168416382c301c2039c3f483cb063d18560b882ab0c2a237e12086588c2b0a4c4ce85e30b9a110c52f41e9848219320bcc00b001a2b6a068c38d02f203443008381046e08e410181fd11be07a457f82b3001207c40a081aa83d307a430a826491bf013c02b82b30012010451740d181a20e340bc861515d103460bc838d03d2034459d8263135a237c5338af10c6926b61c989af1359237e068817b14ce08fc34786890d160d6c317c293086e2bec5324389886e2992068c0d1071a05e430a8ae681a32d441c6817907122cf4068862f11be138431a8b3516a52a5652a8a9481a30e340bc861503d20e2459e823f159e0e4c46f8ad509ce034411982650d1e2d3c1ac8a54959f08fc5a881790c2a1a2254aca95069a09945674b5182f218545a841e980a201640f482b3035a0024020461583de1b1c0d581ad0566008c30a438989e60e2411c4b51871a2b9c1c68b1d071a0d6c5a88b53969618da5a8c35b047e2d3e3488b4b87ce2d26149844316592d1623c82f108661332596c3f711862962586c3fb14af295c1634af1969218c24e9c28d07e9237e1c985308d8f0b744e94179968a05ec0bc4461848609ca0bdc25115e2151c1c084ed11bd05e65a2869303de05ec0bc8b3d071a2d2c31986cf05262cb4366860106fe0e0458c8b51169e1b1c223850908c22c325a8c50b16692d3e31981ef05562d0c30d82730d9e2cf4121824f142a11e44d28b07169b0b741594b2d852613ec52686c7169a0d641888b2c969b) (ReplayFast.packedGroup 6 0x16b4288835b0ca61964182865d0c9605ec03280c302e20ddc30383890a46195c21f89110cb519761f384ff061e181c2fe81fb046a08cc061817106ed16b612f835b0ca6192c18786070b5a0a4c0d044cd8d921334354837b11b6144426d899307420f0c2ed80cb01860d6c32e829313e1197623c86b511de1adc0c2c43f0309133611e82510d050dee161865d06f608f4347437b8d52133449f82c30bb6264c06184790d9a0f9c1bd468f85861a3a49fc2c311b61ae2266c2c30cba0b0c11e82510d1d125624a8a67099e25ac26648c38baa2a72354c511127e1fa42ed825109b6032c2a283c30ca211e4461843f0d5206160c285f30ba2178451a818983121162461c8ef0d55152e461852286ef16dc2f0837708b20e8423c854a923b110c48e493f85861ab248ec51d1187230c51a45298a12111c29445ff8bfe173a2f8ca490be10b0e161869686f70ab41bd464383fa190c53c48f7872e24fa161c8f7144a1b2448e82c30d36290434942c38a160e74184836505860cb40148299012e09f4022897906a5290634a835d060a0f9c33b8a410526140c0fd84de948b0e8c34a48f791ee1a82521c365138129061ae8920946717cc30d84b904d214f2517c1e5145d06161f384b9030a063c5778458945f110425c445987ce1162512c4f7019e0e5c2858a0706220ef41c88a2505660814004827f01d60b0c0504a25944a18ca505c149080d282647d82ef15c50dee1bd8a6b08ad23de36485db04a2030c0678a090d3623dc3494a0989ee0e741b28531097a11da4f8c5af141523de34a8293055a0d7447b49ef873a033c5194921855a0a4c0d088f70b62030c2ef89210471270e1408298937b0a4c0d085b38b660ff206fc29301bd24fe003800b127d26e607580ed136f008405049b380ae0bf24d6c4790742039a336c4b90be619b42f849a583c612e24d1c31309e919b62f088bd071916e6179866c8b5f16e42d781a081df009407749a188fa2cc24b7c2b3001224fe05080ea927b11f428185368bb709442ed491b84ca23c247ac2e70565239e11e86748aab13fc2aa81a091c30bcc46fc47d096d236e1df8a06913b0d74384486783c60c2a3f4c651047a1a123e6c69706ba1a4a3e5c62d04651e36173845a8e570b9c17480e68e2308f432546c98c9e1a3611e86828d170e741614649839201bc0fb4647846a18b610182050021176e11a84ed0bb5187612882708bb70944478823703ab07542a240478466011c27a44db84a2151a22dc27f05650fee15684da87bb0bcc388438d87d212144f88a148617280c4a142c386120d9419542b580aa044c478419582e218720bdc1fd04be08d2032c1fd04be08ca022c30900c900de34d8045006e05ec46d82b7051601920bdc0370616011459e806586ca2ca2022c0370bb601141cc806507b901162ed82b5008a176c15b828d0516003c15a82e900b205ec46d803709f20aac35c86c30da60e8c0a1838d0d9105fe49e868e82f7176c15a80450bb60adc146828b0012003c15a82e905ba016446d803709f20aac0ca831b02fe27a4161839d061a14c41ac86a107f605ec22189b285870ad402c82b7001e0ba416e831b02fe27a4146800d00ae236c15580d511e218d412182c308b60c6639586568587197c1208636832b176c15a82dd006e18b42ed82b7051a0a2c004800f056a0ba402c88db006e13e415582c3073a0c341ac86a1032a0c641c6cb3f07f50c6627d868b0d7a1acc1d1811d127d0b0e15b828d0516003400782b505d2015c02c88db0556035457a8319164e2cfc1c682c28c87239c11946358c6613b421882c311ce075c11b46338472238411a462d87320f72313c1fd141d187612182368c2b13c411945db806e2b243148241006e13e41ca868d0a61171614881e882f711d40bd8657052217140ca45d78a2a13d22e2c359065516ee27c84750e7516861ca830b0a8700ac013833088bb0e8c2dc861d13722c54484445b890a185448d8a1487f71454161431b88ea269218cc4fb086e2b2c30a42c788ae246c39f41e99412297a0cac615086e268a01bc0370d25050e30a891b0b3d03862a1865881bf297c068ca450bad01ee0f48626806f00dc06882b5008b14444bf403781a200dc15a82dd0a5e0f7434d80d1006e0adc14682b505d2236c0228b0908ea0164007817f05561a8434a80e10d31011606882ab00f60aac068803708ea011415b827f0012003c0a1819501bd0b0e0a88430832b0654361865d0d72270c1d182930312219a0cac2c3052606544ce8189031a1f32161c6550b76194a06fc2ab0da61b1432f86bb05260d6c1828319032a16c44ce85d503120fea01bc0d1006e236c15a82b700ae2c1a01bc0d101be00dc1618065058e0c6c068806508b62974323445b81a2019427d83050c660e6c1ec83590a42181c2d68a408637297432142c794ba1922161c0d1006e0aac03dc6cf0d6a1b344d086be806f00dc06888db00f60adc1458b2a81c30c141f484850a02185407085e30c36176c2d0853880f7236c15582b5056e0b74174828d1612133421986a100f6173c0bcc29314bd01ee2da85c50f95019616e82b4806f00dc16380df01a20aac15a82b700a60b74174800d00121334021843300ca01ec0bc8a5d0c6905e60bc839b07b202841ac80ef14b2030c47a41798fd2188a03dca5d0c59))) (q (q (ReplayFast.packedGroup 6 0x3c4076808113f5195e28c89a28b5f16bc5294493892611a232ac7dd0ec61d5c3a443bd891e11a20c8c5151601062e1de84d2830f0f1c55881130469060e0c188910faa062c42d4183830e060c0c887d2830f1f3c0c388568c9701643254653809e26ca213c3bd084d193612188c08c97014c0fa413d801604f231ac27f0021188631087f50e9602d43ef463383de06c2310c6170eb202ec40a4617815e02c43b24609844e2a2a2fec45502e9179e14582b0851f13cc278828e83b7076c25644d585d60aa2213c42709a9172628b81ff09e90e461c8876d10b22132270c519160107fe0ff84e08b6f083427a454980ae0aa2290c33709e90ef6028805309590e461de839089c3080400844df85c20bf2266c1d902a513261af83610de5109e17e82e3099d0f4e056834e8783227437c43bd82ce056c3bd43b98f1e224c0b08886875f146418a820109e90e4643988590f09028601480a086f70e6c30040858106021427a4317862e21cc0b2878486f3073c0fc431782c605b43bd430d88e60be61cd853084d326d41c783170565093623e85c8830b09a4460417f8a2a10a2061c0430736030c27c817f0a6211dc021839b09f20d8c1f083db05ee0be426481d5049905fe0bf80c300860e6c2798185065a02640fe832b040a13b414c827d05870d4c4bc834c82ff0614061830d030a030c27c8043058605fc28d839b044a0f842628443114906160c280c2861b13e4021839b14760c2428c809913860caa0c2c363008505fe0618043073606140bf84f309da080c0fe832d013227f4112830d113e0dbc1bbc6cd055a1ae21b7c0cf072105fe06184f9008628ec04c839b030a0c24195817f0a16270a183c051009e0992161c0430736030c27c868e851f0a3c316419587ce115a0c2c04301860da40bf40c38d360f9c021830705860e6c06181fb09ce13b410281fd0a6206141bb8379032a0dbc32f84fb084e199a1b7c3b9060a0f9c1b7830507ce0ebc34041958736139c29884ed06ee0654328436f89f61882061c30705860dec0c280c306de1942061c65b01861a821dcc65b0d75065632d86ae8187065427080c2830b0b0c1dc864f0d42061434e43b980860c3c183419580860e6c0ca825104e6132447c8a5c8713090c566430781c21fa41c481fd03f60b0c18383e707720a4c11e86530c960c1427f84de87731a1c33a8305075f13fc523438981c21fa41bd868d06df248432942c784be25ea161c04307360b1c0fd84e709da08140fe82c306de14c40bf83770d5a0de4366867f0d721b4c14983e7060a140c26f43798736033c4dc437784a209cc25f854486e70ed4533436f858e139c021839b0d1d0b0e021839b0c0211dc1b384ed09ce0b0a183c20509e6010c1cd80cf136a0e441d7896e858f0b1c18386cc849b016c1268272861f09444bd430780860b1c183830f12421ae2187c2c70df10c1e1d68a06858f010c1cd84f70c020d9c28584770587149c26283e0856b174458842638a4a21a20eac0cb0569065613180cb046905ee1dc8548828709840ea8232818b0e7419640c384a2176c2a280cb02f5010e34b869b07120d8406181fd0712010c06281950586050c329865f0c960e8c1834143832a03140218389018607f416182c70a42050a183c5b7118d0b1e5228142832b010c06181fd0586094457241438d0213fc2d640c580860e24061819509e6281c1de80cf072e0e4426682ab0742236c1f383610d420b1c0a180c5117e11e446381fd0cf60f0433e419586ee030a062c6070c0a178445e899d032a2422021c3890186010c0fe8361018a1b1c183864d0cbe192c12283a30c2d0c1e32d85e6818b0f9c0fe84ed03f6031432686530c960c3c27f811d0c0e183c2f085fd0b960dbc1e940c58d8e07f447383e703fa07ec06b84ff047a231c303860f0bc217f42e583070c120f4c1bc83d1023604541b980c508ae26742b782d103820132304c3e709da0dba021c04306ed109e182862087830e74273853103fa081410184f109da026400882a70c6a109c11684c704e5010e1ce81fd1592033c46d83c101d6246c04c8051008603b2266c39d15bd117628a84f506ff0fb455c40c388ba1afc22e865506fe030c27d85ac8187117406184f90612133432c86c4899b117434440c388ba030c362437f88ba0b0c361436f87420dbc1bf445d87120d8422e418588fa061222ec4cd0712197431983a309f62414302860f0c1222f42e5845d121214dc1e983d10596071c08d81150aca161c32b46338d92197431986a90d9d197632e84cd07121ad427d82ad133e117235ac6c90c66197c354c4f90612196232ec3890cb61972290c4fb0b6e148232ec65d09f21b2418486590d411a3e23b85308cbb0e24319865b89f604ec48e45ad87ce16b22dbc605117a24241218ae486f319d446386070b6e0ab41bc461789f6185a2a5c8c307f1133626683890ca61ad41b0854a8cb3094428880471325190e12f85130c85195e17982bb149a1222319c389018618cc367865f06b6152e221813b0a9518ce06186ae8b5b110c4d744cd819e18cc067800f072e281c18883bd05660e421c4c2c30d3d0dee06788f70c650dde1cb80cf040a26e20bdc49711dd030e28880c306f605ec2ed825109b6264c06583c30caa1afc23c818511de1b020bdc6890187236c354837b099a) (ReplayFast.packedGroup 6 0x10cc23c805502ca1e7c46b8797042605440ab8133067e2d02520c2d905b61eac19c87b291af02d43cd44a780ae013c02a84c3082625cc2538a2911ad28e60cb81f6944f0b9c3d94a258396289c0ab86cd0f39288e0b5879d0f4a084c4a24a0b926a1eba503c02f0e6d28060b487a2869301dc3d782cd059e0d243d549f7816a27ce056879693e303ec3cd499587fe0a8a1a4c3490f652546167895092db24943ce48d180e6016a44ec1bf0abd184e0db81bd0f46184c3d046cd82ba165e3d282130f3d0e1614089f6859701a413d82cb12b61e8c0a783850b2e16942af80f901f603dc07a87a70f661e5c3cc86cd12fe0cec3d846cd859612bc25987b711a227cc22982af06da2c844ca8540870b1634366417394fe28120a7c1b3036a06dc0dd87a10f3e22743db414d94fe1ea201ac7ad006a2812090c12f024e06bc239852f026208e40d4814d001e002c07880d502421ebc03b8b4d070a016a090c12f03021e841ff8121059a053c3db81c102e5053e097812703521e740a78ab30f6a25b40b5873692db04bc09381a912da27c42bfc26d0f4905ce0b989a90afd27c60978131046525b60978127035201cc0e5896c93c3256c3d149b380d612d417a45e993661e7c093806b0bd216342a682d90b060ffc5148a210f42075c51187a702061e5c0aa89db84261e922c1c2d9054505d60e081750b061222480c1c903f207d40be803705ce24024e1c20f0f4926e619d8796936b056c3ce89b382c224dc39b49af8f6a130417f48f580ce1e6a275c48908a60aca07fc7290a6103f616680fd0bd21634152827704f213ac3d440fd81e606ec259806b059a122424584530a6626bc152858d0b4a0bd41e488f5156200343cc80ff01fa1e9c3cb8217015926be13b88f489d7227c1c38799154a03fc07e879d0f4e1e5c275892d82b61e7a275c217081112c60b3879c880306ec03582cd02c605a43d2879f0f3a247c3cd87a701f224b4200827704f6159427587ad0b0e0f3425887b308a623d2496c1690f3a1e943cd81630f3e247c3d380f900d606ec166892c9353163415149a385b210140e282a50b2216342a78933040e1f64204855e8fb3018c3cd4409931a1e6407a879a8783103c204434789920f0219ec33d066a13d205fc343068e243205cc0b9017e03043ec499f8582261615d87ac92ff0b3455e484d80120aa2051c02101451e3e5148a27035d10a6284848f08511db6000829e87730ee4431888702ba1e3a1dcc3b902ca057c3b643b9909a05ac3bd410b8472042c1194317862e0ee24bdc935085d25be41981650eb9212e0b5815f0ebd1de6278846304711dae27a822b08d91da609c8a62885f10bc3bc884b0ed210bc3bc884b0ed5209e03a85ee885b142c2164779885e05a40b5815f0ef11da60b187688fc727840d0437d86fa227a2ebc3090bad0f5617983d48f831f043f147e194721f823e1c7c3104e03743f5484b82ca05b40b5884a8f8b03743e2496b8b1a0a7a4a9c4750c0125060be8a63127f06bc020c06f00811cce23c83bc8af305f44f4452d8af20fda249c4e30a5a124a1e1c3c312fd089627b82250e65248623983eb08d114162828a0a923b08c40478046923700ec0d8468f83ba1a3a484c4f9130924160eb8a7692030a2c1c182b891f30944137487793962baa10ac2150159180e0038602828f051c4a041ff83fe00421e2c511078a151a42ec2ef05ce265a42ac3110bcd10be42a842f0ee9215642a816102ba217242ac85502ce21da47bc3cd023d1cee27c873a8e7f0e8c39f48e787260e6c06a45ff860a0f9c14983f7055a17fa472ca3b07320d8c46cc02906552326239817d046e08cc278808d154211b21b7c3eb06dd231e1ce83309187123c4cb47bd81c603643de47e78946129c17785468f0f1e1c3cf47e38f621f9c06d87f48f0f1f8c06d87ec8eab110c3aa46b58d6a12ea3aac43908821c723a8c751018202d441047518f0e1d5235fc75101821afa3c3c0b70f0d1d463b880b70ea122fe005809a914b021404d489f85ce29ea44ec12f0826054a449c0290135224620684f490d301dc17f4867809e015c17f445b85ba116a320c01d028118fe239837a8c7b190431f83a30c79216608888c890af04bc0e88150902f006c46c481586120d423efc47f15e610ec0f285f68fbb0b6c16883d08fab0b6c24647d388ea06aa3e7c1d902ad10b61b2852687db0fb4153842c8f0b0e5c300468785ce0ac215ac47d056a28d2185c8c10d0e0c2a0f4c47d03d2065415d84b68d0f090c343442987d610a22eec5dd0c3d1d9618a83528d1f0f9c2ea85df0d1e0fe2326c47d0c9a09cc0ee830a8eb32c4c22b4635805618d23abc647010e00423a5c0e901a91d2623280368da7106446546cf859a2562366c2d304f60a7a053c105014d1b1e24884688d870e5455d46bf816a205a35dc3eb077909262c282488d73144c11346b59402147a10ec4f109d20872356c1fd134d1aa62e885e113ca1a3e22c813902e206aa344c47503de133a343c1dd04dd1a061de817d0c2911162228866877b11cc4d4436f88e20ef202fc39706dd005e02f80168cff0e544ed4499873229b224bc2f9008507b60f681e700b5027601488e50139096624b849884af096412b805a8cf70e8c480465d8076254a270c05100a612a20ffc1ff09c1196e21184f48cb3)) (q (ReplayFast.packedGroup 6 0x91c3cf814d02ab014402981c0829b05343d5804b0f6a091c3cf840302021edc3cd80f30596058c3d18155039e08343d7805b0f5a0b34177827b0f660a942c485ea82c71e7c02581630f690b2e02587b5006a1e8c25a8a0a806b04043db80f302aa083401a424782021edc0ec84cd1442001c3ce802f00961ed40398a008203282c0a687ab009604020b9ca270f5905360a6805305be0b9401ac0350f5d053e0a68053009625b43da414d80961ed40a687a302c605a43cf879d024e19020a6c04b0f6a03cc0398955119a1e7a025c04b0f6e05343d58ab7001200c20a6c95b0f46053c49a87af10ce1e6c0a6879701ee0b3449b879d0abe16341c3892c8097256c3d1804b0f5624d43d782cb0261012e0a68797009624d43d7886705a205343cb895b0f46053c3cd80f70aca170c1e681730f5a1b341aa4173926a05cc3d7414d829a282a106c2e90ed905364f0800301e61ca40a687ab0f4a00cc056803100a60d14106800911a905360a68279059a1e943cd800301e602b40a282070f4e0a7c2c78585048d0b2e3cd82cb0f5a0b344ad803300620e1c3d1805100a6001c0048591037612cc0a9854d07fe13aa1c3c2cd006629fc01880510f52001c13c815307fe0a9205fc0bf14ad0cf656283078f360b8e3d282b98426299215bc0ad066e0d042db41b7856e01d439b81b70f461ed43d282b905c305843cf42b980a2104c0ab821314cd0ade17189ae847709f455b41b78f6a1304171886882ab01dc2b3408784161e92001c79b00061e5c00280b5010d04c64da879e82031ed44ad84010f45032617383870561022e49387ac810f00c439b406792aa1e7a025c7b306721ec405b879a8007000c02587a3010e07340e480890475012e025879f00ce1cdc005808901161ca40b687b50f4a084c0aa84171121019e001805112ed012e0018051000a0584503400380ce012c3cf808b0112003439481c10f6a000c46a87aa800703cc033805b00ba06dc3d3804b0f3e021c3cc800300f2003408087b7080a26d416c87a311a201dc39b879b0f5e03d43d2804d0ac617b4108826d0ade15343d68307019214cc1b6848d08a60ae2080c04b0f3e019c0e087b5036e1e9c04580890e520f0408087a1026212ac25684c3098211943d187af0f5a058439b82cb0f3504c6044808b07820034005853f0262262a080c08701121ac2033c0670201048e17387ac80cf019c3ec873680cf219c3d7879b00ce164c3d14101836e1e9c08087a504221022080c2c900a606dc3d3804b0f3e021c3cc8003009a158c2b7854d02461edc08082e50f5610144da87a3056e114c24484af0afe07e215bc079001a03241b682b68203021c3cc80030592012c3cf804d0ade048c3db855f0b1a01e43d681010f660bac17087ab0f5e1014493412380f20bbc17481230f650706079816302ca1e8c4688736836f021c12180890469012e4ed804a82a3107c21284f48097002c0a84003800606cc005804b02a1048e08087ac8097000c02587b7038e270a025c1b300060034002800b0e5218b418a8153002b107432d40038366003400280f30f3e070c0db81bd0f4e1e8c3d0800311a21cdc316822f002a238c024c15d0f3900563cf81bd0f42070c3d3822f001a001431681c50f6e002c3948463002a1ecc18a8b030696024200ac79f037a1e840e287b708ca1eb40e187a7045e1e643cd81330f5e012c0248079079a0dc40808a990ae1000e3cf81c50f6e0ba43d682ed0f5609ec17787b302661ebc0de87a1036e1e8c0e187a7009601e400680050c5a08bc3cc8371020215b42b88599055e0aec22987a911c61e740918003002a264439b4133838a1edc07982e30c2504c629f846309e904be083840904221e9a05fc729017e1ecc0988133067a1ec4097800f05521edc3d081c110ce0b943d6846f08aa0e961e582d10e0a17e44b4870f0e2a1bf417a83a50aa127c607d89509373112c3aa87b492c30b4416c87af12c21eaa4cac7a702061e5c204820d046524ee05a89b88edb073c46846cd86da0e9a2c9c0770065159e0e7893a814f27c443382d9038201342b285670b261b344ca84050f3e2b141038a250f2e1db4053499583820b644338a490ac91b3643385650b2626520bbc1cb03ee06040fc82e7140a1eb4493858b0afa1b343d081c108aa05da366c2e70f5a065c42b879d04961e9c36681c70f2e040c2f645fd838217f2502c3ff140a1e7c0e58ac503f2112c11087a4940b03cc20287b705de258e0e7805a919b057c0b1879d119a1e8a433c0690f35129e50287ac81e7129c3cf8a530f2e043c3d381c301e6219c3d7879b00d204443d989630e6e25442578a1d02ca1e9455187b4943b29143d84867948e29643da8a1d0f6e13044334a6b867e1e5a533c79b14cb02d43cb4a59894e05943cf49c393861e9a52bc41902a5129e5298797009e01542538737005e001c4ed8150894f294c3cb8055143a1edc3d284a704262462529c96311af235c39b496d82d225b2524c5930545129e3ce816b02ce1ed425387a2948f258c39b4a45809e1e6c06080330e6d287650e87b1148303043cd4a1d8f3629143da80550e5202d43cb87a5143a1e7c109815702a2105c19b890c943b290405a8797067e1eac03180f3021e1e9c0e38a1c948b1e6c06087a5148a1ec2520c2db14821ecc08889fe948b) (ReplayFast.packedGroup 6 0x40c0ae883f079a2232081c767079a1e4a080ca85111503fe1288a0881fb12442a240f9891e1aea079c29307ed02fe00680090135029e27b850d1026241c385821b04de23a4290408b88e624840d58479149d019e239817d08d9012e040874a809301a44be4035894612ac174846c8007000c3cb803511ad000e024805d006a1cdc00180f30f36019c02589f705c61e943cf82110f4e03e40e1855a809701241a4804a810f0f341d54067809600d439b872900ce1e7c19e8515010e1ec419b890d128e019c2cb4087806a290439b40678b461e6c01a873702ca05743da879d0f4a019c06087b080cf0124025879b00ee1ebc029800301e61ca419b83410676149415b88d30f6627e42f587a9095e267c4dc828d07d60aca025c0350e6e1e8c170800301e6276c0564049809204c402488f5006a1cdc02581b303b207440eb87b70f421e9c04387af05a212cc03387ab02ce1e7409385e901160ffc24584890a6a11543d987ad13f203f449587a8811700d4045873680cf021c3d7804b00b2019c36984190f52275c4c24067809200d40338736810f012401a873700ce012439480870f5610644c18289014e2afc32b8ac10f49029e01a84b10e6d021e01a8737010e022e024808b157e12c2045c035060e1cda043c04b03b21edc0e881d70f4e06cc02c8049081a022c3d680a70f5209e404340a785fe0dbc22d408b8f6e09ec043c3ff05b223d401a8737000603cc39487a514820a943d8858d056e157c08187968097012447a80350e6e03cc02587af12461eb404387ab05a609ec0b68167036e1e743d287b71442247c48c821303760ffc3d38797020624a2043c04b0f5e03cc4af404b809200d439b804b00cf05b43da404b809200d439b80f300961eac166806707fe104c3db81bb0966059c3ce87a50bd2247c48c821309161e9c3cb853502061ecc2f687ad05ce016a033c049006a1cdc51084b08097106405f80f305da016a024c0350e6e1e8c02587b500ce01243cf84190679012604387af0f4603cc053804905a2048a024c7a30092022c3d081bd010e1ebc43380ff0abe15dc0a58207014e000c079805b039a1e9c10489f281ff029c04587a50f4603cc4ca81cd00b5029e04587a1024a06f43d280870f5e219c3d180670092016416482eb05ca0bb43d987ad0f6e029c09781050f2d029e22a85650ac6161c2c084890bfa12bc0c081f6811700d439b87a502ba1e7404387af10ce1e8c03380f312ae03fc04582eb05da12bc13687b30f6e1e6c3d381c501f22542043c7a300961ed44cc806780961ed40438a93010e03cc03389570f41019e3d58049006a1cdc3d780a70f5a249c2c8854f00ce04043cf81bd029604842f6820708121e5a080c08701e62552033c0a70f5a1eac3d7808701e6019c0b88049006a1cdc493858b0afa012c3da8125037a17b40aa87a50f6e26542fe81cd1299029e3d587af059a219c0438049014e040409987a103f21e940e687a7132a26a444e413381e6255a080c08701e625543cf87ab0202048e4b187b682430b3443381710f4a09b43d38995041222742bb814a82030b3401a873710ce000c079815d0f3a1e94136879b0f4e03e407f87a1113a15dc499820713ed03fe0e48a38814f021c07989550f3e1eac476804b0f6a130c3db87af098e1ca429880350e6e05743ce808b0f42029c3d9837d0f5209e44d189ff12761e6a045c1c91511021e3d5804900961ed401a87370e52016407f852f0242022c0aa894f03f21edc3d784af02021e7c474878f029e105c09187ad05ce1ecc05387a11202021c27a412390ce249c2c685a505761ea414a83250f6225fc3cd410183020b2401a873702ba1e740cb87a1014e0494080408b82420b24024804b006a1cdc091879f0f36018c09987af029a1edc177808b0f66163450c857f0f4d053601a8737038a05743ce87a5032e09b43d08995014e17b40b94133806a1cdc3cd80630592016407981b712ba0b7409987b70f661eb407d855f0b1a287a045c1b705d2022c3d74123824207bc297804b0f6a1e3c20987b702461ebc0a6814f90ae25140d7414d800603cc17d88e71631048e02587b5006a1cdc0bb87b3014e1e8418388568243012c02480590f6a25cc0fb87b7006a1cdc26587af095e192c00180f302421e7c3d2879b057227da090c0350e6e0b240e287a504da1e6c3d380f90bda1eb417387b30bd614d42d3854d091503fe02587ab00b21ed43948a9f006a1cdc07980ff03461e740ae879f0f360b8c5628121128d04060ba87b308aa048a024c1010f3e012c3da814d02aa1edc20287ab029e0534080879f006a1cdc0b181c903ea065c024416390ce012c3da814d02aa1edc080879f080a1eac1ff89d70f5a0b540e287a1024a115415d87a904fa232c26a80590c961ecc556818108d617f41d285810f6229cc535415589860de20a6c1010f3e012c3da814d0986132c0f587b70f5e071420287ab10ce03cc4b0826700b60bac3d9857f0f4e14d408382490099053e4cc87ae829b012c1ff844d0f6904061ff8035067a1cda025c0350e6e012c3cf8a2314cd012e01a81650e6d00d6025814f006a1e8a025c14d02021edc02587b500061ca4028807300ea1e8c3d781550f3e108c0b4879d0f4a007448c81270416004400a83850516129a0aac04b02aa1ed20a6c04b0f6a)))) (q (q (q (ReplayFast.packedGroup 6 0x109420883c1040a0b0a078c0470196019433b8365120d019606580f104a2070c34f8269008e019409883a1054a126434b406581960944032844902f6144c4f681fd0286232407f417b8d321a7c33b822711f22b1421e40ff8fce1512078c0650c51039e184845c81971a0c2448065808e13e41ce80e70a6209440328a8701e203fc47d84250196073c0e68225008503c602380e700ca18741ce86b903890196023836500c9032e543817b01da032c0f6406581ce011c1ce84f90a62019423b81d50c3a03c404b809906520c8421086b904a2136c2a284f508be0ce414741d584c22a1a032c0e7008e0e7427c85310c3a2a1c0cd8065044d05ee0d28a8681fb089c13a40e781ce011c283829a81cf1a0c34e804709321a7c0e1869706c20474291860f0b960f52023c0e704a20bac47d8ae3057203fc28380fd03aa13dc0bd85db021a0efc023417b84a22b8c0bd80ff0a0e03f40ea84f7151e0efc1cf417b877605ec13941d584a223bc4d581d485731a4c175830f0d2e1a743e6844105710bae34980e704a20d2417583c511dd05ee0f9817a82c72a1c0f982eb02c505ee476825902f50d261878347061e0a541b5845103860a4c457430f861e039a180c62904d309043274047811e0354102804684c30d2403783d903ee13b41304225843609241dd895c81cf1a4c073868282ef010c03d40e7844a05dc24488db07020ec4248817d0602039a112c2250f9a1a7c0bb82250d2e0e0423a80d1086610dc1be422582ee09a41b983670bf20e4c248822486e705dc134837309110e3e2ec850486e7141c27b82f9060a0d6425e825f13f90c161cd8aab13b2030a134c17706e61a7c1af862f0d3105de0bb8692844b1bb418286e682ef1a0c244869d070205dc11288db04d20e3c1d8c695060a1a6a1c7c4570d3109a621a87cd05721a5a112c177070218fc34d83050d2a0ec41c7872b04d105de341848902ee0e6c21f817707361f340bb839b044905de0bb829505f60ed4231443f852a0bec23143b58f9a08961fb843e82ef17e423c83b5168e236c14a8a2d06b205dc377845b0e020684112823d0b6214c433785df08e61c4c156819482ef0fdc0bb86ff0aaa1b7a21fc43f0e0d122611f862888c71c5c22d870905e611440e188ac887f070c06843f7887e118a15cc2931396171c2f98ad1135a0412068c2930572135c26c80d107ed11ee2de8aea88db154c34784b888531b7c21f86e0860325d4214830086eb0ab44ea4305855a0a4c182846d08661e241ac81a10b6216ac2ef85b5032a26b41ba446d85260ab42ff89ad13a9118e2de8b1680cf05f430a806680bf13cc02f445b85261be222cc42109e9115e24d86ba88ab0a4c372426184c212842a2442987e21a1a212c44d0f11108e1078856883b0e8410d441993b2010a20bc8010e8e05743fc441383ba1ad2204c3951391048e0918751018202dc35f815b0ea5028619480a087b7059c3bf40ef805203ba1d6c473137626fa199c39d0665095e1f684b682c7058c12b899287070e0c3f040dd875a037406d87f2875b000c06c87c887071f0c07180d90f750b9e1c182e70bcd07fe28c83530eb613cc32b81fe85a30b4425982f487270e4c1d683da85d3019c17483bc880f008c0a0440383ba1da2158c3bd0562019a1ebc3d705f510060be896487db0aec22b43d984a208ca01bc03705d90e961d288ce879704ec32f420d836a157a104c20d04110f0e28083a30a750a36285828c87570bcc25d437d86fa1a62158c2e90561072e05b873c82a7054c51481cb035102460548090874b13543ad40a5861202920e1cb370d3d06fe0e181bf10e107d628081f4870f01a44bf438589f2175a1bec49512210de60b08a1a86930664324433d888e10a219ac1ef0fa50c1e28a83ec860311c436342ef88ea18ca176c39513610bae28883c285cb11c446142e3861223920c3c2e7030d0b861428b06816702cc30b4129827e05040948a3c82ff0b944eb833502a223540bf42df804e240a16ec09b013e00a433f42d5804a0b4e13f829885970e641b483d883af026404b837e82af075c0ab42b985260d6c43b42a586c20c04485429b873a0a361b281c5121d0a2e23a8908834711d40f781a30c650a0e047835284f72c8411a426f9406147a124c39b07c1091e17784a884370e6c1ed42118d3a1a6434181c10ced0836106871d090a1c82106c47d08fe1c6a104c71f0e4a11ec39141f587d2121420341eb89ee142c42a84f483b717c425b41d986a601fc16141d182ae075c11941cd84a2126c47d415580520ca40aa40a7844207f412580a6839320f440d80b50ef503ce1f280f2838b0c244e0832b00520a64006828304fa0d341a98111015a129450741c1848a1f7a0dec5f50ba614120dbc3e309ae28fc23441a3827e050423a894a832f108430c417785261bda0bac5f70a7905ce25f853082cb02fc1fa88eb14dd058e12b83c504b1057e20987ce82ab2cbc14d414f85261a4a0a6c93d125e297a0a5c47d08b104ce24882548263143c2a3412f8ac2076c119412781020352092c4911325048e09181250ec2057441d412582ce056c3af4123906a1d740b08832824311cc0be81ae820b0bcc25b4103820604144b78121079a1dba090c85302ca1dca082c84b02d6057c3c083cd0ef9040e081883910da0f3443541038202) (ReplayFast.packedGroup 6 0x138c045825102c60d6423d80fd03ba09bc35a847908fe0bc423486a714ba066442e80ed021a07b207ec51b04ea09cc0d8820f122a1144236408b861a138c27384730cba146c07e81e708e605f41de810b026200d202dc14300320a2c02d84fb01160344349408b887a1a9202dc33503de051c139824303a6094c548805b07420bdc52e4019928618342a98607044e006434d808b0ba21a6c52f83e70bc2095e12b869c8117250c30385e1066a16ec0b8838513390066113801905a215e44a18605117a18342a98a6308ae04740ee840901160eac33e86b70cf61cfc12184790d01022e53181dd02fa250c306855309f61b04137808b04b9066e53181dd02fa250c306855309f6066c137808b0756097623f86bc83371b0406886aa80330064113819b0309095e23e8256833713e41cc824b13d2066c29842278032250c30385e10ba2089c4f4857902e21a6c0a5825c844f00644a186070ba2089c34d830b04bb05e435542278032115c53181dd02fa250c306855309f6146c1138251011609bc225847f07962262128c43d0d55006612e82ef00320cd40f7851b10ae0942168c1ef14c505be23989de828f146c30441438d420b440a1864f02de0e740a3416f8886250c30385d1048228dc563869b0c6207f4130414789f2110c4a186070ba213ec09d8a37158e231434d83e313b2110c28d86990d3a114428b81e3088a051c0b742d185a2110c4a1846f0c0d0f2e14986a685a3110c27d843d0ca1029628b84f903fa02920a1c44305a211dc27c848b0ce21b140a1860d156a09042a985ad0c6e0f2c34d839d13b21b42245c2d108ee122c4a1860d0aa61a5c1e5830101961a72245c2d108ee19a428d83010196089c22882fb0b72228223bc2d108ee1abc06886c488df04ec24643cb83c60eaa168c3cb05a211ba1e5c48b07960a4c35743cb87960ff42ea860d028512362e8814f07f9122e23782d108ef250c30385d10c9e053c525446f8a36089c13a8ac504ea146c227895b077111b6396873102ba1c9a231c26d13cd118634d86ab0c9a1aba185c51b08fa089c185445f80e606c2128c22707210496128812488b70bcc34b4457877e0094090443f8a2a2c0a1e9c05707a510f61af847a8863102c3ad442d93ae29f4235419b833609ca214c8d31315016e23a805a871f10e41f386a9071d109641c8819016a1dd220fc60305020fd208ec3bf0042048208bc117083e0474322441f822e18ea20ec10f04690996119810b04c9106602880530955104e49c834e880f24fc0d541178232045c3784363850e0d4a052c363039a0a0405243d98946101a1a8c3d906a1101e1cf88a686ff14541bf843087ef04341a7438387061ce21edc74302b61d121ecc0570bf50f0638b82f30e110ed6237847687070e0c0ae83b4873f0f041cf4035806a11a21e3c3c70fde1dc40b0885a878f21d41ed8850878b294451a43c18e1e0f020edc47d03b50f063868718873f139438a41bd837a04121bec9f506fe17220f8c3e9090a141202dc1f11236016a11fc3e70a59030e34d867701860d7c1be823f0fd10df627f84430a3e181c2e8837d047e05da1bec1cd0522297a11fcaed018608fc1af8692847f0e7427c839e81871a6c11f80c306b71c4433a423f86b60df4061823e86fb061406184430516148c30385bd0cf10d6e33a80c3830a1a0c244844309fe030c28e86070ba2053c52f40c38516030a11fc23f0c490b4628a830906c60df20c2c51b03090b1627482c481a30d6c068406b80d60b42043c2cf010d0eee03483ba82ff0a140bf404981f60122043c0fb010d0efe2398940877703ec47b43af941a1a6a153c00d054e0eba1dac7870f7a1f144144259878a09644c943b1801a0ebe18982c2822709cc089810f069d0e7e28d8a8f03090e16156869481cf13e4073437d9476029415381d886e7015402781f6869323ac1d7433986120d5a175c04f00a60f1a12ec24b1355096e12d825d00b506b60d5840703590b16277841f06ad029617180a48573236419642a58a5e133a147c2e306c6029614c80a484f707f41258b23163107fe05481fe84e3092c138419384f6087a0c2c1c30d3a011c0ea81430c1e172c30288bd0c0e166c147818505720c0427d82a50cee0bac34b82f30d6a07740c982c5055627bc34a84610cf50a961758697054a0ce41b083d086730e84187c3a31592199a175c36302c50ae618082eb09920ae2175c16306b20ae61fb8692854b0bcc3344163873613ec0b183e104860bc4209827285370e744c0428f8d3a0a3c0ea8047028618342a986070bc21a6c27d81e8851f011c0ea81430c1a154c0c2829b03aa011c0a1828f0d310a6e35d8479163e0e24460428f8c1a154c30385d108fe2b842018b1e84d300f414c426187d60e12112c473121106160ea818503861a0c34e89430c0a22f45988479048a13fc54b89dd07021a6435d869a83ab011c350418588521b7c02386e309f61b5411e866103aa061413741d588f211fc23e86db0d761b720e6c363014905ee23e846c82c7107454841438a3e250c5544131893a127c02d40ff898609ca032c2510a2627b412a891d13d1011e023816300c903c612889aa81970a2c27c839d0831011e341823f0196011c032828b0d91032e244863880cb011c065806501e2081c28384f904a223ec1b2842d0612)) (q (ReplayFast.packedGroup 6 0x1b40e4401b81c6200c00d88dc805300a443d801711020b0402487d0805320f40148a7f0ef50126036877b107a00a60248320803f20f400f877b00d20c8200fc017110201b43e8801f058221ea00fc01f10fa01cc4398029002e2204029872f04fa135405e8343110e106c25a84d30d39007e03687d1107a01cc4398069110600a400b888100ba1cbc07b887b003e0af443f827f05ce1e3444f80c906da20bc06d80f5009a031c03c807d08b20d2c40d404d859a0f3c2b8856f0ad216a40268573070e078408f40f780da04bc3e8406980d21f4407b887b025f005c160888081ef29fc030802880d300a4036806080930cec05a881a8053005c440888500520f3441e4029910a077c43e80490fa220f400b8881059e017407d80290abe021c3bd82bd058221fc43d801f05a500a60148017110203943bd807310e606d44388069002e22041608a7504fe21ea072c029002e220402e8013010e156415e82c110fe21ec13f8a7510e206340728038810f00b400b88810b1a03040e480bb1106200c03f86cf00d7028443d4029802e22040148069857a21fa014c88900d221cc039883d002e220401480f70bd616942d1806b0b7e121c04340f7907a03ec00b8881059e014c2408483058221ec03585c107520db453d406b8b1a160a014c77b107a03ec00b8881059e01742af858d018202ec441880301ee00a4194829680d3005c44081bb096601a441e404983be21f44428017110201bc439883d009201ac44481bb096601a2035c87f002e220444282bb10f621fc41e80fb00de21cc036877b002e22040358871036a17b403483ff095e011c20c406b804a01bc036819d0721012641e80fb00de21cc00b8881059e0174397804905ea26cc03584af110e222411d8871041a08042c6812e847729d4416840f14e1080613c82d510f504be00b8881059e0a7a024c83d002e22042d285a30b1a01240378873002e2204029872f037206ec0da8879111221c423282b304ee29c4150853f07fe04ba0efc2d9040221fc14281df0ef601cc43981bb036a222453a887083bf20f401681de840308ec4398073040108ee00b8881037608ec15e87d08477077403683171112005c11d888085b302743e8806d040108ee11d82bb10f508063bd883d03bf03040e4833f1105027641e888501f6005c44082cf00ba2a6c1b682bd06aa21fa00bc017111201d43bd883d00ee21cc39780c1039202ec441880300fe0cfc19d8337068221f412b888501f601d403b805d06f20e4426082df0d3a09dc0ef8a2a802f01d404e8883002e2214030c33b0391005e04e8883002e01dc439847900ea01c43e8883d05b603ec030858d01ef072419f820110f9027603a883d01821dea00bc0750ef620f4190883d002e03ec07b88850676206a00bc32310fa0b6403b8873037611e402e855d0aae01d43bd80710fa2004c41e807710e601741bc839100560a64006891706fe06042278039002e200c1b280d701390c8e03a8323067e0722191c0750ef620f4190c0c111050c7641e877b039202ec2fd88028633128c453430b819e0eb217bc53510d90bae2a0818708d500d623989a702fa13c401a412d823204b2168c7e30cf505e60bc813e856318a404a86928547001c45f428d82c6010a100c9590546226c202887a82c715e40b180a70d3d06b61b38392832f0e74146412d86ba0802095c47102fa07bc19a8401035a2b0c0078023025a04ac0cb82e915050a6e5908a80811b13d4469808d0c690a2e1a9834f06220baa137c0330062013c00280ac834f110c070c28b034e09bc06184f90a3604fc00c822902ee0384182864306b21a4419984fb0b89069e04b809904de030c27c829b0646069a14dc29b09f209bc0618099012e0c840d340c382de030a137c4f9073a27620e5c8bd078502f61a188d4817311c426740b38c4202e40e580b3017a1d3a0e5c0b903961d02132c265103e1ee4160881c84cb02dc42187c705822102091c123078d097e48a845f00650976019807507c10146028897084af21f416b888481bb037441580dd0f7e1f92100c9cf11fe23f2048c2010121094e1e889e3161d00be227802e84a304ec3274227886a17dc50a40ef873a026407788c6844b0a64197420f87e20e92102c137080d079e0fe825f134d074e23c8996834f07f41be4091862a02420cdc2df001f003c57c416f82de06120ccc98d015a081411a4179834e19620b7c51b0c12058e09f8018828f05f4132414388f21aea07ec54d0fa9016e22181d515da04c409c805b09f60eba02dc4fb026204e44a1859d118a181c306860507c617442a988bd07fa0a4c02d80fd030a04c4238873b0286123c35d813e82871af435983190e661cfa07ec9430c1a154c31586a70d4a03e41de80fd0d55016e098805b07c618ac353847301f20ef40be86ab08f206dc1c48b1e80b7016c09f413180322bb208ec293063904360a58b3311c101a603489f080cb019458c4019808e0062017c02f077103f623c810481db05f41df8457023a00140048409056213c459c89be811708bc518401980321a8202dc4f902dd0066221805b00321a6c4a186070ba2297c2f083e70c1a154c12b40198116016c0a18019044a066a045c05b0286006404584f902de1a6c326869c8117250c30385d101161a6c0bc846081170e6c27d8473061a) (ReplayFast.packedGroup 6 0x1fec05b87da80bf142c0388907013a031c02f409d817e027c15484d506120d4202fc50b0166241c295852700be027400680e50899027629581451356113202fc0c1013a26344eb80c9015a051402a805705520a2413988f100be25cc50840c98016003409e80b904da1d5a060c04f00a6259c056409d800a00242a480ac80ff142c03884f70182032413e809d00fe224a04eca7f0139032653f850b120e038a060c50b00e2241c06080c901c7027406dc0b5013d032648a8931126a038a060c0c1018f00cc0188053109903064eb80c113060aa426a8057018e027c2fd8814818f201440482bb100d030605f809d8e8a202c06087ec80e301c4285852711e6027406d408b8112064203bc3eb08220d54233405f86e6017a038c0c70d3a142c293852b120e13dc0cb80e90736086c12483b3019224c40d68179076e0bfc59785fb00ee01c4343812304e614c40af8423081a022c1da40e9832e0a5417d87cd08b6053c455408b8362022c0d440e39012000c1608804813b14bc071850b0a4e14ac48384f701d2125c04e8ab713060aa44eb84d100ae119c13681990749027627b852f01d2125c1cd809d072e038c285852b01d6002c00280cd062a1d943238b03069a09b43bc885909a103ae1cd83970a5e142c2938907058613bc07584670986044c056841281d7142c16184f309de07ac0c383d281d30e6c1cb80e30a16149c48384f703de03c409580e5022603a4056834f051624e426f831a81d3002c00288eb1605039655b89830635038e2858527120e13dc18983b1001e0a2414380db0a5e038c24b81ef066a08ac13940e393ae13dc233876b01fd036e27b89d912a61314124804280ff01fc1d2808481b314ac13683c7158627ec0a280b2803b06c400e81288193241c1cd824901d624d44c680b2818f142c53040bd82b22b040e840bb852616cc08e40b9882e0f6c0b381610fed02d618481d880eb09944228821015e203a02eca7f12622712028c3910a4a10ba025c69b088628d2009c1cd1162004c16088b6802702ec184805105f6194c00980750f2a012c30584df124622d41768377018602f44e388a7042610aa025c8b10612017403b82a510920cc419580b5104a229c19d833f0bf6252445d88b3042622a416b8959111e163450c401385f602ec05c82fb08e2114c329805111620c2417e860b09be248c16488b3117622d4176846712b209e4274858b06ae1654157801306e220c4590804b118d02e603b80b8817b194c02880bb061201d43ca80bd00ee0a9444b8849066202d441288a70bf6084c0b0888e817b194c02880bb06121cd430584df124622d4176837701860d2452a89c7114e0d6415b821307c6223c0ae854a80eb01d449288271246102446388b502620dda05dc36b068e22e2051c4430a3d028651a8139026102760928042802f001400b4095812a04b204dc3eb041d02361898362810f10ec0de4083884e0a9203ec443128501e60be84e70926051a039c9a1166201be0a1869a80db082c0bf40018292088c000406b951a0c62034c24b00c1018e24281f10bba2cc2030c1fd0325017e1278272809b167c2ee81f480930cec4c74039819e11f40a5819502e20aac02f8238805f058c0b7402180420204074809a805b1ff4406815d0e9900a649b825e803f0e5c185401b8036007c3ca816710dd007e0b681690eed006e44b878b02d6217a00bc00b03fd004e45887d7057e22d2000c83d00021dec00b8032800300b406081c911060cfc000802d0392006c20e802d0182220c03080010176200c0e4807f002e1cbc18e8519066e004c3e8802108ba26dc022819b005d004e12b887d110a03ec031807f002e028443d8959057e1634009887e803700b4060888300c2095c44280fb0176200c0e48063002e007c00d87d0803f03a44c4401b90fa01fc00d887f01420afc43d401b821201fc00b80a110f625642c680138abe0b040d98923110100060fe80010fa200b4060888300c2221407d80bb1006072403f8063063a15ec4c6833f00aa20bc43e825701b601ac43c8013002e0afc4ac887f0b1616342ab889d0abe00e443881b9038e060443988890e9207da000c02d0182220c030888501f602ec40181c900fe018c010801b021e0424417833f11ba095c43e88790042035c0008135002209dc14f858d0abe06e450b8872800321f4438856b113a00044b54017803e005c3e8806d009e006e0fe831c802f005c44082c110f6006c00b888100a60af453d887e80370db4024801b105e00a43e880db107900a6014801f06da006c361882f0092035c41e80d91006020c051401b803e013c0fe801b0fa201b418e401b803e08b443c8231037e21c40148885020e005c44082cf00ba006c4398073107a1dec1e6809d113a021c43e401b803e012406b81dd009a1dec00d883c809b005c440801f09e213b4279872f005a0af41c8887f0582023443d4049907a007c027804910f2013440d80af100624c40e440498052221400b8881079a01243e88069077609ac43980730ef607240608883067e039443e40698052221407d801711020f34167805d0ae615d42df85a9075217ac2998535095e0af444484e110fe11940df855a8093005c4408029110a0b3c00f804f00de21cc41e83cd01f60124026887904d60eec2b985bf074d013604482148093))) (q (q (ReplayFast.packedGroup 6 0x8417d821311410086162835307ae20443c880b11045006e004800b0026005c0038a3b060e006414c802505de0bec0e183c1005a222c435815b1129004e005801703fa001c51d8309002614bc23a8a0f06620cb417d83e305220d6411481c311420f0453485228027005c4c3839d02621a7a005c0170f0600240fe830909f227d40038017001606bc0d58013007e09a4463401383de1142005c00903fa283c2068309002e001c00580e70026092c11780ef007d004e28c8219045226ac228400b8a3202a4048822f043d002600b844f000e28ec00b800506120024009833108ea011c00581ef0105004e0fe80050a3213e420f8a0e8017231c01f4009800e28ec00b81fd000a146418484f90eaa0bec507841f008e0e7c46384a3116e04c41e04007802e07f40028519061213e401b8475141e001c486800b08920fd400484751262054c266804713d60e7c00d400b802e002c00c869e801700dc23a830903fa13e44fa828f05f6005c00381c3141e10340eb82290262002a003c007006e11d400b81fd000a0c2427c801313ea0a3c17d8047004210ac27085ef085e073c0fc82470032040c3844021806e005c3c14013808e00dc00b84750892004c498842e8027001401b8519002e11d429781a50062128c3aa8449038a08a40aa80190412004a003c4f90612146400281fd006e283c0088007033e008411c4011850e24340a883f4800f0c2428c800503fa005c01b8a0f0a5e13e4143829d06560cfc003821d043e00441f78137055206a402c805308c62ab2009c0130fad00461258011012e00fa003c4f9050e001c04c83f50262054410f824b163900de00b81fd000a146418484f9006e010400380090c4e0fd40248151043a087c1258228808301040278011012e020400b8044809f00dc0fe8a0f008213e41f783270749012601b8519061213e41938352808307f401b851909f20c9c046403783fa146427c8041121200dc0e680170092205c1388131022e1d8c41b816b108d003617d800c809307f450780a9000a146418484f9042605140308233072a19fc0248137067e29c44e98a75085500de01b80990152005c0fe830909f20df422740378156005c01b8127008b2c6401fc131163900de33f833b002e001401b8450802f005c521803f03fa146427c804185020a7200bc03f06ca07f40028519061213e4297839d072a243c2938a0f0502005c1fa8429000e081200bc519082a10342188017028a018201fc36503fa001428c868b138a19fc4878527141e0594206843112920182018c75508920f62006c1c300170f04450400583fa11cc28c8309141e09841f983f1001a28ec01889bf03ce05f4356810b085a0014008800b15f90016002802b0b42231c06a403180620034184803f118e03b201fc4f9064a2742018c00d061203144e68031164226fa018c09b141d00b600c81ef12b60f0417d810110d5003628c8a0f07e211cc18484f9137e05f4040802105be06ba005c473061213e44df817d05d6033c069840908b200ac0764003920e13dc038800b0a1223cc293800312b624540198931006224dc02e804f000a02b4218800d0d2e1f340168273007e13d411581a8807f13d4115822d03061f04311402d862200b2006c9070066013c0188005015a24d4498891514fe256c12e852f005201d434e81e30c9d000e18084f7120e1424293803f001a23cc34e8a3b0562000c022804101650116205840d164a02e41d983b703d90106479890709ee022c0568979009e015c17f83de800728ec34981d5086604e45618041058610440014041860602ea001c13f0272234c0a080230d76000c34d82b508fa0af41e2402d8c52017c0ea400d807e241c28482a70a4e0104277840b081a0b0c0168005001a1f3406c864680831a5c01f8907008218a40ea850909ee02cc045897905860114188805f8d26025434a4041807e14240598345120e263434b82a711e61a74314811900821f3415887f48083271411282fb05e6009406e403f920e1424153852711e613dc04f80b505460c24205803f00821a5c34e81d50d2a10fc15c852f00ee0fec34d40418816027c17188a4807f021416e402d931a0a0c1a7400b80e2142c293800b012600fc0168041005604fc0d1844c80832714158403f807e00b60498907005a0ac44e2899b009e0034056402d8a16024c016403f812600fc4ad80b3008214ac01f826d0a16149c483898d046e08d427984f10112080c16189d7018225cc50940418a16149c177844c807f142c049803f005b00b4158403f8a5602fc04982b1001b0c540068005044900b618489131389002e2958907017a142c038890700fe017c06d809d001600b405b803f062a14ac05f89070a16036c059402d8016241c295850b01b6027405c826d005a0b0c2798041069e023c11a4041817214ac136890701c900b600280408017241c295850b01b602741d88527018e09b4064844d099607cc12c802d001600143ab8764805b0b0c0718311005a0e0c59083f6805b02cc088802d07be18f2072c98d0469038e05680b28193142c293813f03de1132063c9070a16036c04e80b90192031c1a740c98a16241c06d8907158625e405940c78a16241c29580b7062a02fe0a28272816f2b0c161409d92b629fc48a8033006224dc49a804f000a02b403a815b0fd6) (ReplayFast.packedGroup 6 0xe7c00782210019003e002801106f60bec00788a280270014008837b00320004009869d03aa00740108023000a000c1ac804700020ffc1cf869d03aa009437e870507460f7412940258d3a0fa401280870df500961fd869680471bb437383fb0dd100860e081d4803b00443c2800480330004009869d03aa004400284f70dba0dec36c83fb109e1b5a009c1d50022001427b878500321b5c00983a305f21b62009c00500221e1400c86d703aa004c24283e50a020ab452d401983aa004c2428005002e10e4008878502920e3c031804d03de1b9c1bd83a30dd1004e34d8001808e1a84000869d08fe005c0098af30c3617445708403044d004e0098001002e011c1ff8243079200140be80350d02019c11b8055039e2ac4531840100460b843e5401380021a7400b83ff002600341084013800a000c1b386968003005c0088005000204ac30040018026000434140138032005c1ff8683000a0044001860103de0cd40098a2900a100660028017002213dc00e84390d2e1224484884f0d261a5407983a30b9e22f400c8aa70ced0076002801709ee0c3424440198242007c24440018032099c10383ff157e000200cc139000a10e41338017002219dc57689e50c7e1e1435685cf0d2e1a5412181ca802f1b2400b86930c9e00140018359002213dc09d8439048218a442789bd0d29005e008890906010036341847f0fbe079412186ad03fa003434d4011802e1a74008868308ea0e0200bc4af0022001434181d50d9211cc34d847d0882005c2f185e10b9a17cc5198a5f11be0e840a782f10596003a00bc1d500221b24239869b08fa065457680390709004600b801108e61a6a008c017000a000c34d864f08e204ec34e813f0882004414a814f04c62182008c0110009005e00c801708821a7200bc00508a6000c1ac852f09ee254c00b80050a5e254c18040198016001429780190d3a254c0ea8251003a111c28485290a5e254c09f800309ee20e40108273004a24c413787ff015e2062012c425085e0cdc48240218a5e009200ec0050006002c00c869d0a5e254c09f8251003a14940ea804708a613dc010802584da256c0b98865084a21bc19d82f6804309cc0ab842f12f6062c019401d90c6131c13a401b86ce000a00cc1d5001619dc1f3847d0a060064121853903b6186c2e885e107da297a00cc00500060d6400c84dd03f608cc06f81710d2604341b486968033140c2978005003600641d0824d0576053200dc3e708fa000c4ea8759029e0da422d401985560ab434a838b05da0c0c0a7823e802b114c257853307fe128c23e8005089a01ac05e888f029219da005c0a7000b1a7c00a800508e211cc0c281630d91001634f801b0016001430288bd0c0e174400e81d50032005434f817d00161ab400f8243024206dc09c844307f1002e00a801d03aa14cc34f818500f2002a00fc03b007a1ab40fe825b137e0ba40668420803b1a7c00a802f0d91006e00a802f0d3d006634f8015005e2bb200ac69b0d3e075400a80c3000a181c2e884430141005634f80c3000a181445e86070bc21a6c0fe838d0d3217442218a5f09f618342a9814f03d2038434e400f802a1a5a005c00b05f2016a004c3eb05ca0dbc24784f711e614a419e8b0900da215a003c39b15d9001622180a309fa250c00c800509321b2c00c80a5000b006400284431286003c00384430011003e00d8019000a13e4007401b8032001436440198886148c3e682c70886148c1af844312861aba003c0070ce5005e1828042802b0bcc34e4013922a0072008c3650005003e163828d00c9003621d866c8017016c061800b09f20e744e880070cd2001c0b7800b06b6016c0b7800d008e06143318671034e09143358437152100361d0805b008e0c3c338400b80161bcc14980c3000e2934334818501f21c0a005c00b08860342005c00d0186001c02381850cca002c07c86f4801b001c061816f08aa29340c2866301f21baa005ca4d05261abc379816f063e181445e80c300b619e4122867b0fd2007c35140078016001c120800d0c6d002e006868d048200bc03e86070ba20604005400d8d1a05bc0c0828c80172abc02540078886003434b800b0a46183c2e5860d0aa6001c2998181047a05dc22980d10d0a13e41ce89d90d3a041456883ab07aa06ec3ee81150236063c2b1859d01f90036003818100f5002e1b08696800f1a5c221800700130d84291400782de110c003869d04aa11e430685531349001e0b786970886095423c81330d360f9c1b085230a96181c2f08188800b13e41848519000a07f40038009001e10a2004c0070272005c0fe85190612283c004800b0056009c2d089c5118e01a41ac83e3163a110c2a5400b861213e428c8611000d002618481fd09f227d40038aa506121464002800703fa13e4507840d00120e741ca85e507320054008893707c604e400b89c506b2002c34481c30a96006c13d400b873a005c11489c5072a001c49b851900160ce410b829a80170cec32a400989f21464003830911a6150c0a04007802e07f418484f9000e28ec004800b002600644638331081214bc507813100422a2c00640218a3204c40148069003714640a8801504261a240e183c100410066009800b0012001c51d801703fa146418484f914fe006c00c8a0f02a2005434481c30782)) (q (ReplayFast.packedGroup 3 0x1427b884f0c51000e006800500060d9400686770d2e000402386a10a061a4c002800306b2004427b8013109e1a540a783a3034216bc2d582ab055a22f434d81d30a6d004e31482b1013e046414a814f0fe1003e00886010009003634181d50d2e19dc12282670002004400286c915da003434e88f30f0a032c1ac86950d26053c168400d80e6110430f855302f601bc51740018d32000434d81d5090a003400280a70cee005c0088439071e00540f7869c801b2bb40ea8001001a121434d400d8002003421c800500221e1434d8695000a004427b82f90196053c1ba400d80260ffc023801700020754002869d0946) (q (ReplayFast.packedGroup 2 0x4003800e8003000400889090015000634b80470d421a4c00a8001001a000c00286950746004c244801700120fac1de817d003e1ab44b2869d08f2090c0ee844102e9005e00686950d361f340a782ad0b5d004e00180130009005600180050702004e0538682801b003406b800b95da002c001400d8022) (ReplayFast.packedGroup 0 0x80050036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17616 : (runProg 6 (evenMask 217) (s17616,get4 s17616 0) p17616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h64 h76 h80 h84 h90 h93 h100 h102 h107 h114 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R (R (R (R Z4265 u26 26) u36 36) u90 90) u100 100)
  have u67 := (R (R (R (R Z4266 u26 26) u36 36) u90 90) u100 100)
  have u5 := (R (R (R (R Z4267 u26 26) u36 36) u90 90) u100 100)
  have u69 := (R (R (R (R Z4268 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4787 u26 26) u36 36) u76 76) u90 90) u100 100)
  have u20 := (R (R (R (R (R Z5076 u26 26) u36 36) u84 84) u90 90) u100 100)
  have u38 := (R (R (R (R (R Z5352 u26 26) u36 36) u90 90) u100 100) u102 102)
  have u50 := (R (R (R (R (R Z5357 u26 26) u36 36) u90 90) u100 100) u114 114)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s17616 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z7096,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u121 Z1277 121),Z2619,Z3840⟩,⟨⟨(R u65 Z418 65),(R Z7592 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1694 65),Z2832,(R (R Z5326 u26 26) u90 90)⟩,⟨(R u7 Z720 7),(R (R Z2082 u100 100) u102 102),(R u57 Z3029 57),(R (R Z5685 u36 36) u100 100)⟩,⟨Z1076,Z2330,Z3524,Z6815⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7244,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1427,Z2656,Z3885⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7761 u28 28),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R (R Z1788 u3 3) u36 36),Z2866,(R (R (R (R Z5362 u26 26) u36 36) u90 90) u100 100)⟩,⟨Z811,Z2166,(R (R (R Z3094 u28 28) u58 58) u64 64),Z5869⟩,⟨Z1114,Z2401,Z3677,Z6889⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z7436 u80 80),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u62 (R u30 Z1520 30) 62),(R u50 (R u20 Z2679 20) 50),(R (R Z5001 u36 36) u100 100)⟩,⟨(R u12 Z564 12),(R u38 Z1937 38),Z2910,(R (R Z5400 u26 26) u90 90)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R u107 Z2225 107),Z3257,(R Z6733 u80 80)⟩,⟨(R u7 Z1145 7),(R u107 Z2440 107),Z3753,Z6928⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7523 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u93 Z1594 93),Z2757,(R (R Z5210 u36 36) u100 100)⟩,⟨(R u30 Z660 30),(R u71 Z2012 71),(R u121 Z2949 121),(R (R Z5452 u36 36) u100 100)⟩,⟨(R u20 Z976 20),(R u12 Z2261 12),Z3386,(R Z6782 u80 80)⟩,⟨Z1191,(R (R Z2506 u80 80) u128 128),Z3803,Z7054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7102,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1358,Z2640,Z3860⟩,⟨⟨(R u65 Z427 65),(R Z7596 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1701 65),Z2848,(R (R Z5345 u26 26) u90 90)⟩,⟨(R u71 Z742 71),(R u121 (R u107 Z2112 107) 121),(R u121 Z3046 121),(R (R Z5691 u36 36) u100 100)⟩,⟨(R u30 Z1081 30),Z2339,Z3642,Z6837⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7294 u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2661,(R (R (R (R Z4940 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u107 Z535 107),Z7796,(R u107 Z535 107),(R u107 Z535 107)⟩,(R (R Z1814 u67 67) u100 100),Z2875,(R (R Z5378 u26 26) u90 90)⟩,⟨(R u65 Z843 65),Z2177,(R Z3119 u128 128),Z6030⟩,⟨(R Z1123 u94 94),Z2425,Z3696,Z6893⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z7488 u80 80),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1577 u29 29),(R (R Z2713 u100 100) u114 114),Z5053⟩,⟨(R (R Z625 u5 5) u29 29),Z1977,Z2920,(R (R Z5410 u26 26) u90 90)⟩,⟨(R u20 Z926 20),(R u107 Z2233 107),(R (R Z3261 u125 125) u128 128),(R Z6738 u28 28)⟩,⟨(R u71 Z1158 71),Z2454,Z3760,(R Z6941 u80 80)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z7544,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u30 Z1608 30),(R Z2767 u125 125),(R (R Z5251 u36 36) u100 100)⟩,⟨Z683,(R u71 Z2019 71),(R u121 Z2955 121),(R (R Z5591 u36 36) u100 100)⟩,⟨(R u20 Z983 20),Z2280,Z3441,Z6793⟩,⟨Z1212,(R u57 Z2518 57),Z3821,Z7065⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7165,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1373,Z2645,Z3866⟩,⟨⟨Z436,Z7639,Z436,Z436⟩,Z1712,Z2853,(R (R Z5351 u26 26) u90 90)⟩,⟨(R u71 Z749 71),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z3056 107) 121),(R (R Z5702 u36 36) u100 100)⟩,⟨Z1088,(R Z2346 u125 125),Z3649,Z6876⟩⟩,⟨⟨⟨(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),Z7397,(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100),(R (R (R (R Z191 u67 67) u76 76) u84 84) u100 100)⟩,(R u93 Z1490 93),Z2665,(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R u12 Z548 12),Z7817,(R u12 Z548 12),(R u12 Z548 12)⟩,(R (R Z1919 u69 69) u102 102),Z2884,(R (R Z5390 u26 26) u90 90)⟩,⟨(R u65 Z851 65),Z2187,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6442⟩,⟨(R Z1128 u94 94),Z2430,Z3712,Z6897⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7497,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u93 Z1583 93),(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R Z5198 u26 26) u90 90)⟩,⟨(R u93 Z641 93),(R u7 Z1987 7),(R Z2928 u128 128),(R (R Z5416 u26 26) u90 90)⟩,⟨(R (R Z964 u67 67) u84 84),(R u107 Z2238 107),Z3328,Z6750⟩,⟨(R u71 Z1167 71),(R (R Z2475 u46 46) u64 64),Z3776,(R Z6961 u28 28)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z7568 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),(R u126 Z2800 126),(R (R Z5257 u36 36) u100 100)⟩,⟨(R (R Z704 u80 80) u94 94),Z2030,(R u121 Z2962 121),Z5636⟩,⟨Z1023,Z2310,Z3449,Z6802⟩,⟨Z1224,(R u121 Z2550 121),Z3826,(R Z7074 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7213,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1389,Z2649,Z3881⟩,⟨⟨Z484,(R Z7746 u28 28),Z484,Z484⟩,(R (R (R Z1761 u100 100) u102 102) u114 114),Z2860,(R (R (R (R Z5358 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u12 Z771 12),(R (R Z2157 u46 46) u58 58),(R u121 (R u107 Z3060 107) 121),(R (R Z5706 u36 36) u100 100)⟩,⟨Z1105,(R u126 Z2386 126),Z3670,Z6885⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z7409 u80 80),(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R u50 (R u20 Z2670 20) 50),(R (R Z4979 u36 36) u100 100)⟩,⟨⟨(R u12 Z555 12),Z7851,(R u12 Z555 12),(R u12 Z555 12)⟩,(R Z1923 u69 69),(R (R Z2900 u54 54) u64 64),(R (R Z5395 u26 26) u90 90)⟩,⟨Z864,(R u107 Z2220 107),(R (R Z3233 u61 61) u64 64),Z6715⟩,⟨(R u7 Z1137 7),Z2435,Z3737,Z6906⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7512 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1589,(R (R Z2741 u54 54) u61 61),(R (R Z5204 u26 26) u90 90)⟩,⟨Z653,(R u7 Z1996 7),(R u57 Z2940 57),(R (R Z5447 u36 36) u100 100)⟩,⟨(R Z969 u67 67),Z2242,Z3375,Z6760⟩,⟨(R u71 Z1174 71),(R Z2501 u128 128),Z3786,(R Z7038 u80 80)⟩⟩,⟨⟨⟨Z387,(R Z7588 u28 28),Z387,Z387⟩,(R u1 Z1663 1),Z2825,(R (R Z5317 u26 26) u90 90)⟩,⟨(R u7 Z713 7),Z2076,(R u126 (R u121 Z2997 121) 126),(R (R Z5670 u36 36) u100 100)⟩,⟨(R u93 Z1051 93),(R (R Z2319 u46 46) u61 61),Z3505,Z6807⟩,⟨(R Z1233 u84 84),(R (R (R u50 Z2582 50) u54 54) u58 58),Z3830,Z7084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z7097 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u121 (R u93 Z1279 93) 121),Z2623,Z3854⟩,⟨⟨(R u65 Z421 65),(R Z7593 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1695 65),Z2834,(R (R (R (R Z5340 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u7 Z722 7),Z2083,(R u57 Z3031 57),(R (R Z5688 u36 36) u100 100)⟩,⟨Z1077,Z2332,Z3525,Z6816⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7285,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),Z2657,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R Z491 u90 90),(R Z7762 u28 28),(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R (R Z1790 u3 3) u36 36) u43 43),Z2872,(R (R Z5374 u26 26) u90 90)⟩,⟨(R u1 Z814 1),Z2171,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5871⟩,⟨Z1115,Z2404,Z3689,Z6890⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z7439 u80 80),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1553,(R u50 (R u20 Z2681 20) 50),Z5032⟩,⟨Z599,(R (R (R u38 Z1945 38) u46 46) u54 54),Z2911,(R (R Z5401 u26 26) u90 90)⟩,⟨(R (R Z915 u90 90) u114 114),(R u107 Z2226 107),(R (R Z3258 u125 125) u128 128),Z6734⟩,⟨(R u7 Z1146 7),(R u107 Z2444 107),Z3756,(R Z6932 u80 80)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7529 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u93 Z1595 93),Z2758,(R (R Z5235 u36 36) u100 100)⟩,⟨Z663,(R u71 Z2013 71),(R u121 Z2951 121),(R (R Z5453 u36 36) u100 100)⟩,⟨(R u20 Z977 20),(R u107 Z2269 107),Z3388,(R (R Z6783 u28 28) u80 80)⟩,⟨(R u20 Z1195 20),Z2507,Z3805,Z7055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7103,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1369,Z2642,Z3861⟩,⟨⟨(R u65 Z428 65),Z7625,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u65 Z1703 65),Z2850,(R (R Z5347 u26 26) u90 90)⟩,⟨(R u71 Z745 71),(R u121 Z2115 121),(R u121 (R u107 Z3047 107) 121),(R (R Z5698 u36 36) u100 100)⟩,⟨Z1082,(R Z2342 u125 125),Z3644,Z6838⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7302 u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1484 93),Z2662,(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R u107 Z538 107),Z7808,(R u107 Z538 107),(R u107 Z538 107)⟩,Z1871,Z2876,(R (R Z5379 u26 26) u90 90)⟩,⟨(R u65 Z845 65),Z2183,(R Z3120 u128 128),(R Z6318 u80 80)⟩,⟨(R Z1124 u94 94),(R Z2426 u43 43),Z3707,Z6894⟩⟩,⟨⟨⟨(R u7 Z316 7),Z7490,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u93 Z1580 93),(R (R Z2714 u84 84) u114 114),(R (R Z5193 u26 26) u90 90)⟩,⟨(R u93 Z628 93),(R u7 Z1981 7),Z2923,(R (R Z5411 u26 26) u90 90)⟩,⟨(R Z943 u3 3),(R u107 Z2234 107),(R Z3263 u125 125),Z6744⟩,⟨(R u71 Z1161 71),Z2459,Z3762,(R Z6942 u80 80)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z7559,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1614,(R Z2769 u125 125),(R (R Z5253 u36 36) u100 100)⟩,⟨(R (R Z701 u80 80) u94 94),(R u71 Z2021 71),(R u121 Z2956 121),(R (R Z5593 u36 36) u100 100)⟩,⟨(R u20 Z986 20),(R (R Z2294 u76 76) u100 100),Z3443,Z6795⟩,⟨Z1217,(R u121 Z2544 121),Z3823,(R Z7068 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7192 u28 28) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1375,Z2646,Z3868⟩,⟨⟨Z440,(R Z7695 u28 28),Z440,Z440⟩,(R u50 (R u38 Z1729 38) 50),Z2855,(R (R (R (R Z5353 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u71 Z751 71),(R u121 (R u107 Z2123 107) 121),(R u121 Z3057 121),(R (R Z5703 u36 36) u100 100)⟩,⟨(R u30 Z1090 30),(R u126 Z2377 126),Z3651,Z6881⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),(R Z7398 u80 80),(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100)⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2666,(R (R Z4948 u26 26) u90 90)⟩,⟨⟨(R u12 Z550 12),Z7832,(R u12 Z550 12),(R u12 Z550 12)⟩,(R (R Z1920 u69 69) u102 102),Z2888,(R (R Z5392 u26 26) u90 90)⟩,⟨(R u65 Z853 65),Z2188,Z3211,(R Z6538 u28 28)⟩,⟨Z1129,(R u107 Z2432 107),Z3713,Z6898⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7498,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1585,Z2719,(R (R Z5200 u26 26) u90 90)⟩,⟨(R u93 Z644 93),(R u7 Z1990 7),(R Z2929 u128 128),(R (R Z5417 u26 26) u90 90)⟩,⟨(R (R Z966 u67 67) u84 84),(R u107 Z2239 107),Z3335,Z6751⟩,⟨(R u71 Z1169 71),(R (R Z2477 u46 46) u64 64),Z3778,Z6978⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z7578 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),(R u126 Z2807 126),Z5297⟩,⟨Z705,(R u38 Z2044 38),(R u121 Z2963 121),(R (R Z5665 u36 36) u100 100)⟩,⟨(R (R Z1044 u5 5) u29 29),Z2313,Z3469,Z6803⟩,⟨Z1228,(R u121 Z2551 121),Z3827,(R Z7077 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z7217 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1390,Z2651,Z3882⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z7747 u28 28),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R (R Z1762 u100 100) u114 114),Z2862,(R (R (R (R Z5359 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u12 Z776 12),(R (R Z2159 u46 46) u58 58),Z3071,Z5864⟩,⟨Z1106,(R u126 Z2390 126),Z3672,(R Z6886 u80 80)⟩⟩,⟨⟨⟨Z287,(R Z7412 u80 80),Z287,Z287⟩,(R (R u93 Z1499 93) u125 125),(R u20 Z2673 20),Z4989⟩,⟨⟨(R u12 Z557 12),Z7852,(R u12 Z557 12),(R u12 Z557 12)⟩,(R u38 Z1925 38),(R (R Z2904 u54 54) u64 64),(R (R Z5396 u26 26) u90 90)⟩,⟨(R u50 (R u20 Z877 20) 50),(R u107 Z2222 107),(R (R Z3234 u61 61) u64 64),(R Z6716 u80 80)⟩,⟨(R u7 Z1139 7),Z2437,Z3738,Z6918⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z7518,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u93 Z1590 93),(R (R Z2744 u54 54) u61 61),(R (R Z5205 u26 26) u90 90)⟩,⟨Z654,(R u7 Z1997 7),(R u57 Z2945 57),(R (R Z5449 u36 36) u100 100)⟩,⟨(R u20 Z971 20),Z2254,Z3382,(R Z6764 u80 80)⟩,⟨(R u71 Z1175 71),(R (R Z2503 u80 80) u128 128),Z3787,Z7039⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z7589 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u1 Z1672 1),Z2826,(R (R Z5322 u26 26) u90 90)⟩,⟨(R u7 Z714 7),(R (R Z2077 u100 100) u102 102),(R u57 Z3019 57),(R (R Z5680 u36 36) u100 100)⟩,⟨(R u93 Z1054 93),(R (R Z2320 u46 46) u61 61),Z3512,(R Z6808 u28 28)⟩,⟨Z1235,(R (R (R u50 Z2585 50) u54 54) u58 58),Z3833,Z7091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7099,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 (R u93 Z1280 93) 121),Z2632,Z3858⟩,⟨⟨(R u65 Z422 65),(R Z7594 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1698 65),Z2836,(R (R Z5342 u26 26) u90 90)⟩,⟨(R u7 Z723 7),(R u57 Z2089 57),(R u57 Z3033 57),(R (R Z5689 u36 36) u100 100)⟩,⟨(R u30 Z1078 30),Z2334,Z3610,(R Z6829 u28 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7292,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1443 u76 76) u90 90),Z2659,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z7764 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R (R Z1791 u3 3) u43 43),Z2873,(R (R Z5375 u26 26) u90 90)⟩,⟨(R u1 Z823 1),Z2173,Z3117,Z5872⟩,⟨Z1118,Z2417,Z3691,(R Z6891 u28 28)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z7440 u80 80),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1560,(R u20 Z2684 20),Z5040⟩,⟨(R (R Z620 u5 5) u29 29),(R (R (R u38 Z1948 38) u46 46) u54 54),Z2916,(R (R Z5402 u26 26) u90 90)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R u107 Z2230 107),(R (R Z3259 u125 125) u128 128),Z6735⟩,⟨(R u7 Z1148 7),(R u107 Z2446 107),Z3757,(R Z6933 u80 80)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z7537,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1604,Z2761,(R (R Z5248 u36 36) u100 100)⟩,⟨(R u30 Z666 30),(R u71 Z2016 71),(R u121 Z2952 121),(R (R Z5588 u36 36) u100 100)⟩,⟨(R u20 Z980 20),(R u107 Z2271 107),Z3390,(R Z6789 u80 80)⟩,⟨(R u20 Z1200 20),(R u57 (R u50 Z2509 50) 57),Z3806,Z7063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7104,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1370,Z2643,Z3862⟩,⟨⟨(R u65 Z430 65),Z7630,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1704 65),Z2851,(R (R Z5348 u26 26) u90 90)⟩,⟨(R u71 Z746 71),(R u121 Z2117 121),(R u121 Z3048 121),(R (R Z5699 u36 36) u100 100)⟩,⟨(R u30 Z1084 30),(R Z2344 u125 125),Z3645,(R Z6841 u28 28)⟩⟩,⟨⟨⟨Z141,(R Z7303 u80 80),Z141,Z141⟩,(R u93 Z1485 93),Z2663,(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z7810,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,(R u38 Z1879 38),Z2877,(R (R Z5380 u26 26) u90 90)⟩,⟨(R u65 Z847 65),Z2185,(R u126 Z3204 126),Z6394⟩,⟨(R Z1126 u94 94),(R u107 Z2428 107),Z3708,Z6895⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z7491 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u93 Z1581 93),(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R Z5195 u26 26) u90 90)⟩,⟨(R u93 Z631 93),(R u7 Z1984 7),(R Z2925 u128 128),(R (R Z5413 u26 26) u90 90)⟩,⟨Z956,(R u107 Z2236 107),Z3321,Z6745⟩,⟨(R u71 Z1163 71),Z2463,Z3763,Z6951⟩⟩,⟨⟨⟨(R u71 Z361 71),Z7564,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1637,(R Z2770 u125 125),(R (R Z5255 u36 36) u100 100)⟩,⟨(R (R Z702 u80 80) u94 94),(R u71 Z2022 71),(R u121 Z2957 121),(R (R Z5594 u36 36) u100 100)⟩,⟨(R u20 Z989 20),Z2295,Z3445,(R Z6796 u28 28)⟩,⟨Z1222,(R u121 Z2547 121),Z3824,(R Z7069 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7198 u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1379,Z2647,Z3875⟩,⟨⟨(R u12 Z453 12),Z7725,(R u12 Z453 12),(R u12 Z453 12)⟩,(R (R (R Z1759 u100 100) u102 102) u114 114),Z2856,(R (R (R (R Z5355 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u12 Z765 12),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z3058 107) 121),(R (R Z5704 u36 36) u100 100)⟩,⟨(R u30 Z1093 30),(R u126 Z2380 126),Z3663,Z6883⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z7400 u80 80),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R u50 Z2667 50),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R u12 Z551 12),Z7842,(R u12 Z551 12),(R u12 Z551 12)⟩,(R (R Z1921 u69 69) u102 102),Z2897,(R (R Z5393 u26 26) u90 90)⟩,⟨(R u65 Z854 65),(R u107 Z2217 107),Z3231,Z6710⟩,⟨(R u7 Z1132 7),(R u107 Z2433 107),Z3733,Z6899⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7499,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1586,Z2735,(R (R Z5201 u26 26) u90 90)⟩,⟨(R Z647 u69 69),(R u7 Z1993 7),(R Z2930 u128 128),(R (R Z5431 u36 36) u100 100)⟩,⟨(R (R Z967 u67 67) u84 84),(R u107 Z2240 107),Z3337,Z6753⟩,⟨(R u71 Z1171 71),(R (R Z2480 u46 46) u64 64),Z3780,Z6988⟩⟩,⟨⟨⟨(R u71 Z367 71),Z7584,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),(R u126 Z2813 126),(R (R Z5314 u26 26) u90 90)⟩,⟨(R u7 Z707 7),(R Z2055 u36 36),(R (R u121 Z2964 121) u125 125),(R (R Z5667 u36 36) u100 100)⟩,⟨(R Z1046 u5 5),(R (R Z2316 u46 46) u61 61),Z3475,Z6804⟩,⟨(R Z1229 u84 84),(R Z2556 u114 114),Z3828,(R Z7078 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7240,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1391,Z2652,Z3883⟩,⟨⟨(R Z488 u76 76),(R Z7749 u28 28),(R Z488 u76 76),(R Z488 u76 76)⟩,(R (R (R Z1764 u100 100) u102 102) u114 114),Z2863,(R (R (R (R Z5360 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u12 Z777 12),(R (R Z2161 u46 46) u58 58),(R (R Z3092 u58 58) u64 64),Z5866⟩,⟨Z1108,(R u126 Z2393 126),Z3674,Z6887⟩⟩,⟨⟨⟨Z290,(R (R Z7413 u28 28) u80 80),Z290,Z290⟩,(R u62 (R u30 Z1515 30) 62),(R u20 Z2675 20),(R (R Z4994 u36 36) u100 100)⟩,⟨(R u12 Z559 12),(R u38 Z1928 38),Z2905,(R (R Z5398 u26 26) u90 90)⟩,⟨(R (R Z911 u84 84) u90 90),(R u107 Z2223 107),(R (R Z3235 u61 61) u64 64),Z6731⟩,⟨(R u7 Z1141 7),(R u107 Z2438 107),Z3739,Z6919⟩⟩,⟨⟨⟨Z334,Z7520,Z334,Z334⟩,(R u93 Z1591 93),(R Z2745 u61 61),(R (R Z5206 u26 26) u90 90)⟩,⟨Z657,(R u71 Z2007 71),(R u57 Z2947 57),(R (R Z5450 u36 36) u100 100)⟩,⟨(R u20 Z973 20),(R u12 Z2255 12),Z3384,(R Z6779 u80 80)⟩,⟨Z1182,(R (R Z2504 u80 80) u128 128),Z3789,(R Z7043 u28 28)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z7590 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1689 65),Z2827,(R (R Z5324 u26 26) u90 90)⟩,⟨(R u7 Z716 7),(R (R Z2078 u100 100) u102 102),(R u57 Z3020 57),(R (R Z5683 u36 36) u100 100)⟩,⟨(R u93 Z1058 93),Z2323,Z3519,Z6813⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R u50 Z2586 50) u54 54) u58 58),Z3835,Z7092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z7101,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1341,Z2635,Z3859⟩,⟨⟨(R u65 Z424 65),(R Z7595 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1700 65),Z2843,(R (R Z5344 u26 26) u90 90)⟩,⟨(R u7 Z725 7),(R u57 Z2102 57),(R u121 Z3045 121),(R (R Z5690 u36 36) u100 100)⟩,⟨Z1079,Z2336,Z3613,Z6835⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7293 u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),Z2660,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z7768 u28 28),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,(R u107 Z1805 107),Z2874,(R (R Z5377 u26 26) u90 90)⟩,⟨(R u65 Z840 65),Z2175,(R Z3118 u128 128),Z6022⟩,⟨Z1121,(R Z2423 u43 43),Z3694,Z6892⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z7451 u28 28) u80 80),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R Z1574 u29 29),Z2697,Z5052⟩,⟨(R Z621 u5 5),(R (R (R u38 Z1949 38) u46 46) u54 54),Z2917,(R (R Z5408 u26 26) u90 90)⟩,⟨Z917,(R u107 Z2232 107),(R (R Z3260 u125 125) u128 128),Z6737⟩,⟨(R u7 Z1149 7),Z2451,Z3759,(R Z6935 u80 80)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z7543,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1606,(R Z2766 u125 125),(R (R Z5250 u36 36) u100 100)⟩,⟨(R u30 Z669 30),(R u71 Z2018 71),(R u121 Z2953 121),(R (R Z5590 u36 36) u100 100)⟩,⟨(R u20 Z982 20),(R u107 Z2274 107),Z3427,(R Z6791 u80 80)⟩,⟨Z1210,(R u57 (R u50 Z2512 50) 57),Z3808,Z7064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7124,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1372,Z2644,Z3863⟩,⟨⟨(R u65 Z431 65),Z7632,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1706,Z2852,(R (R Z5350 u26 26) u90 90)⟩,⟨(R u71 Z748 71),(R u121 Z2119 121),(R u121 Z3055 121),(R (R Z5701 u36 36) u100 100)⟩,⟨(R u30 Z1087 30),(R Z2345 u125 125),Z3647,(R Z6846 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R Z7322 u28 28),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,(R u93 Z1487 93),Z2664,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R u12 Z547 12),Z7813,(R u12 Z547 12),(R u12 Z547 12)⟩,(R Z1897 u5 5),Z2878,(R (R Z5381 u26 26) u90 90)⟩,⟨(R u65 Z849 65),Z2186,(R u126 Z3207 126),(R Z6410 u28 28)⟩,⟨(R Z1127 u94 94),Z2429,Z3710,Z6896⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7496,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u93 Z1582 93),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R (R Z5196 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u93 Z635 93),(R u7 Z1986 7),(R Z2926 u128 128),(R (R Z5414 u26 26) u90 90)⟩,⟨Z958,(R u107 Z2237 107),Z3326,(R Z6749 u80 80)⟩,⟨(R u71 Z1165 71),Z2472,Z3775,Z6955⟩⟩,⟨⟨⟨(R u71 Z363 71),Z7566,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1654 u94 94) u128 128),(R Z2771 u125 125),(R (R Z5256 u36 36) u100 100)⟩,⟨(R Z703 u94 94),(R u71 Z2023 71),(R u121 Z2961 121),(R (R Z5596 u36 36) u100 100)⟩,⟨(R (R u20 Z992 20) u28 28),Z2306,Z3446,Z6801⟩,⟨Z1223,(R u121 Z2548 121),Z3825,(R (R Z7072 u28 28) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7211,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1384,Z2648,Z3880⟩,⟨⟨Z473,Z7732,Z473,Z473⟩,(R (R Z1760 u100 100) u102 102),Z2859,(R (R (R (R Z5356 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u12 Z770 12),(R u121 Z2126 121),(R u121 Z3059 121),(R (R Z5705 u36 36) u100 100)⟩,⟨Z1103,(R u126 Z2384 126),Z3665,Z6884⟩⟩,⟨⟨⟨Z247,(R (R Z7401 u28 28) u80 80),Z247,Z247⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u50 Z2668 50),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R u12 Z553 12),Z7848,(R u12 Z553 12),(R u12 Z553 12)⟩,(R (R Z1922 u69 69) u102 102),(R (R Z2899 u54 54) u64 64),(R (R Z5394 u26 26) u90 90)⟩,⟨(R u65 Z856 65),(R u107 Z2219 107),(R (R Z3232 u61 61) u64 64),Z6713⟩,⟨(R u7 Z1135 7),(R u107 Z2434 107),Z3735,Z6900⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7508,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1588,(R (R Z2740 u54 54) u61 61),(R (R Z5203 u26 26) u90 90)⟩,⟨Z652,(R u7 Z1995 7),(R u57 Z2939 57),(R (R Z5446 u36 36) u100 100)⟩,⟨(R (R Z968 u67 67) u84 84),(R u107 Z2241 107),Z3373,(R Z6754 u28 28)⟩,⟨(R u71 Z1172 71),Z2485,Z3782,Z7036⟩⟩,⟨⟨⟨(R u71 Z370 71),Z7586,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1659,(R (R Z2821 u102 102) u114 114),(R (R (R (R Z5315 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u7 Z710 7),Z2064,(R u126 (R u121 Z2992 121) 126),(R (R Z5669 u36 36) u100 100)⟩,⟨(R (R Z1047 u5 5) u29 29),(R (R Z2318 u46 46) u61 61),Z3501,Z6805⟩,⟨(R Z1231 u84 84),(R (R (R u50 Z2581 50) u54 54) u58 58),Z3829,Z7082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z7243,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1393,Z2655,Z3884⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z7755 u28 28),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R (R (R Z1787 u3 3) u36 36) u43 43),Z2864,(R (R (R (R Z5361 u26 26) u36 36) u90 90) u100 100)⟩,⟨Z782,(R (R Z2162 u46 46) u58 58),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5868⟩,⟨Z1112,(R Z2396 u102 102),Z3675,Z6888⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7421 u80 80),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u62 (R u30 Z1516 30) 62),(R u50 Z2677 50),(R (R Z4995 u36 36) u100 100)⟩,⟨(R u12 Z561 12),(R u38 Z1931 38),Z2908,(R (R Z5399 u26 26) u90 90)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R u107 Z2224 107),Z3255,Z6732⟩,⟨(R u7 Z1143 7),(R u107 Z2439 107),Z3750,Z6927⟩⟩,⟨⟨⟨(R u7 Z336 7),Z7521,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u93 Z1592 93),Z2748,(R (R Z5207 u26 26) u90 90)⟩,⟨(R u30 Z658 30),(R u71 Z2010 71),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5451 u36 36) u100 100)⟩,⟨(R u20 Z974 20),(R u12 Z2258 12),Z3385,(R Z6780 u80 80)⟩,⟨(R u20 Z1189 20),(R (R Z2505 u80 80) u128 128),Z3801,Z7049⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z7591 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1692 65),Z2830,(R (R Z5325 u26 26) u90 90)⟩,⟨(R u7 Z719 7),(R (R Z2079 u100 100) u102 102),(R u57 Z3022 57),(R (R Z5684 u36 36) u100 100)⟩,⟨(R Z1072 u69 69),Z2326,Z3521,Z6814⟩,⟨(R u121 Z1276 121),Z2613,Z3837,Z7093⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17616 ok17616)
