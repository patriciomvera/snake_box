import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s28039 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008908580441292858) (lf 155653) (lf 155653)) (node (lf 12282355879) (lf 819749698637578284) (lf 12282355879) (lf 12282355879)) (node (lf 1958095) (lf 1080981565829988428) (lf 1958095) (lf 1958095)) (node (lf 9224480056518695862450) (lf 114358336749576) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1663115) (lf 1035911484024258584) (lf 1663115) (lf 1663115)) (node (lf 1974465) (lf 1035926878798266420) (lf 1974465) (lf 1974465)) (node (lf 53332287332425) (lf 8634085150467459645526) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 81370840498196) (lf 3514795) (lf 3514795))) (node (node (lf 810731505810817156) (lf 8412679151501408124952) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685058221) (lf 8412616119798322495546) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 1130514566271811592) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440955) (lf 8781505953182282924068) (lf 3440955) (lf 3440955))) (node (node (lf 2214846487) (lf 963875879145439260) (lf 2214846487) (lf 2214846487)) (node (lf 15503843529) (lf 9150611986836148224064) (lf 15503843529) (lf 15503843529)) (node (lf 130307900137643) (lf 1130517866820010022) (lf 130307900137643) (lf 130307900137643)) (lf 3375481))) (node (node (node (lf 1597587) (lf 1008916274136809479) (lf 1597587) (lf 1597587)) (node (lf 129204361732267) (lf 8855473077860397006892) (lf 129204361732267) (lf 129204361732267)) (node (lf 132505178546321) (lf 1117018059967332428) (lf 132505178546321) (lf 132505178546321)) (node (lf 16712130775) (lf 7453160222693544607756) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187979) (lf 8855247886883911794712) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 9150449851752004452406) (lf 12550824099) (lf 12550824099)) (node (lf 6376087579) (lf 8855446081551400173658) (lf 6376087579) (lf 6376087579)) (node (lf 3244303) (lf 7010483408616565243930) (lf 3244303) (lf 3244303))) (node (node (lf 100065759912082) (lf 1026904286380720152) (lf 100065759912082) (lf 100065759912082)) (node (lf 105565935583406) (lf 102263037788218) (lf 105565935583406) (lf 105565935583406)) (node (lf 15369789603) (lf 1130517865075179532) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 11409227818) (lf 3227973) (lf 3227973))) (node (node (lf 87045020344130017658339344) (lf 5637767196) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933166948361) (lf 963880277192114248) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929895) (lf 16443326538) (lf 62129856929895) (lf 62129856929895)) (lf 3539327))) (node (node (node (lf 11074084997) (lf 136348770959444) (lf 11074084997) (lf 11074084997)) (node (lf 11611185293) (lf 8412616116499787612212) (lf 11611185293) (lf 11611185293)) (node (lf 14698602707) (lf 1008926169741606996) (lf 14698602707) (lf 14698602707)) (node (lf 2056427) (lf 130851279847436) (lf 2056427) (lf 2056427))) (node (node (lf 1187981) (lf 837753099212242968) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 1035927976699134006) (lf 1499191) (lf 1499191)) (node (lf 794701) (lf 1035951068054077536) (lf 794701) (lf 794701)) (node (lf 3277083) (lf 8781505947684724785178) (lf 3277083) (lf 3277083))) (node (node (lf 10330573015638421454868) (lf 1035922479140667420) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11880144581317376901187) (lf 1035930177333149754) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 1099008066820260004) (lf 1130514567211335702) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178845) (lf 13154058308) (lf 3178845) (lf 3178845))) (node (node (lf 12013838499) (lf 131948912214044) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 8486484168583169130568) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317913796814) (lf 138001460822078) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 119856096296988))) (node (node (node (lf 9740205143287027277830) (lf 1117021359777448042) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12819226795) (lf 1035926877187506228) (lf 12819226795) (lf 12819226795)) (node (lf 12618104419557713788950) (lf 1053968763756265556) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1720444884563509310) (lf 87970862596116) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161191059) (lf 9150485864056349065240) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 8634112154473037873206) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195735) (lf 1080990362862747750) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244331) (lf 855771896036704288) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 864791188308672540) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 981890277923520576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243913) (lf 1130514567882424352) (lf 62129454243913) (lf 62129454243913)) (node (lf 3441003) (lf 882809986475393086) (lf 3441003) (lf 3441003))) (node (node (lf 125905692565667) (lf 1080987063388209180) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167947789) (lf 1053952272424058952) (lf 5167947789) (lf 5167947789)) (node (lf 811059) (lf 16845176920) (lf 811059) (lf 811059)) (lf 837769590141796359)))) (node (node (node (node (lf 286739) (lf 1080966174479351866) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 900814491930394668) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750395977) (lf 1035947767908483148) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 130851011411976) (lf 2023543) (lf 2023543))) (node (node (lf 80999653353768227677749252) (lf 83571339657240) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 8264979114614571089974) (lf 1466419) (lf 1466419)) (node (lf 48933972287513) (lf 8855464093750886432854) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 7010456384819777716246) (lf 3211529) (lf 3211529))) (node (node (lf 98966046916740) (lf 9150548914451132366872) (lf 98966046916740) (lf 98966046916740)) (node (lf 69823350956091) (lf 963872580610654266) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709957996704) (lf 1130525561388253192) (lf 123709957996704) (lf 123709957996704)) (node (lf 3277119) (lf 93469628776486) (lf 3277119) (lf 3277119))) (node (node (lf 4228112411) (lf 1053947873035026460) (lf 4228112411) (lf 4228112411)) (node (lf 15503909059) (lf 1053947874377547840) (lf 15503909059) (lf 15503909059)) (node (lf 9224444023324234498218) (lf 1130534359494672422) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3473785))) (node (node (node (lf 872488965) (lf 119856096297036) (lf 872488965) (lf 872488965)) (node (lf 129205167055019) (lf 8043600170231632674868) (lf 129205167055019) (lf 129205167055019)) (node (lf 1080978823360086160) (lf 1117019159478976588) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16577650871) (lf 693631314334793740) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695883) (lf 7084369463003828371480) (lf 1695883) (lf 1695883)) (node (lf 169328347856932) (lf 100061195894838) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909840411) (lf 8634112174264247173210) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 93468823470106) (lf 3195157) (lf 3195157))) (node (node (lf 117659959222418) (lf 8855491081263790243864) (lf 117659959222418) (lf 117659959222418)) (node (lf 21475369022) (lf 8265123232001670463546) (lf 21475369022) (lf 21475369022)) (node (lf 15772442819) (lf 1130488178797658132) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 8781505956480817807402) (lf 3195211) (lf 3195211))) (node (node (lf 123705863905425) (lf 125351037075484) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729796874249) (lf 1035937872303784008) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324327) (lf 2007128) (lf 69826438324327) (lf 69826438324327)) (lf 837753102903230488))) (node (node (node (lf 13221601413) (lf 117657073336406) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 900818889976905780) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1117012562409111636) (lf 14698569875) (lf 14698569875)) (node (lf 2056429) (lf 855760901994168332) (lf 2056429) (lf 2056429))) (node (node (lf 14026940553) (lf 837753102030815256) (lf 14026940553) (lf 14026940553)) (node (lf 11437512780695877238806) (lf 9150548930943806783542) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 630813) (lf 1117015861346893920) (lf 630813) (lf 630813)) (node (lf 3244321) (lf 1071941381092212762) (lf 3244321) (lf 3244321))) (node (node (lf 88520954912905) (lf 864790088797028380) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235326147) (lf 1116994970625966138) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 1130534358420930582) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 13556711498) (lf 3318163) (lf 3318163))) (node (node (lf 15235113123) (lf 1008923970718318620) (lf 15235113123) (lf 15235113123)) (node (lf 129207314800843) (lf 8855446071655795523656) (lf 129207314800843) (lf 129207314800843)) (node (lf 1076488969238724782) (lf 134703328460868) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 128652189450268))) (node (node (node (lf 13490004101) (lf 136348771008632) (lf 13490004101) (lf 13490004101)) (node (lf 16040583343) (lf 98964502904884) (lf 16040583343) (lf 16040583343)) (node (lf 16577650839) (lf 1080992560946430036) (lf 16577650839) (lf 16577650839)) (node (lf 17248952545) (lf 90169885884436) (lf 17248952545) (lf 17248952545))) (node (node (lf 12013756563) (lf 981868287690899480) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 9150639002936354357302) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708973774) (lf 1117024657439916144) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3440941) (lf 8191237162221244547104) (lf 3440941) (lf 3440941))) (node (node (lf 119857170497674) (lf 1026920777309929500) (lf 119857170497674) (lf 119857170497674)) (node (lf 125907571876035) (lf 1053947873035190336) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500738633) (lf 1130534359092019232) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342703) (lf 909831585313407038) (lf 3342703) (lf 3342703))) (node (node (lf 12148056197) (lf 1053967664244621340) (lf 12148056197) (lf 12148056197)) (node (lf 7449747535) (lf 117653516222540) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 7453115184498247565320) (lf 2007267) (lf 2007267)) (lf 981884783653765174)))) (node (node (node (node (lf 1138821) (lf 981890281211904064) (lf 1138821) (lf 1138821)) (node (lf 1368201) (lf 963864884029325356) (lf 1368201) (lf 1368201)) (node (lf 101553310987325458780586000) (lf 1026943867054456908) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147447) (lf 7674755336560062316552) (lf 8121147447) (lf 8121147447))) (node (node (lf 79174300680324) (lf 7895981166252251250712) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959873587) (lf 9150422830154240180278) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769369) (lf 9150621006130030886998) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 7453223278585886048278) (lf 3326217) (lf 3326217))) (node (node (lf 84022336846697872777953286) (lf 8486511163792654336024) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96111964126363120197550110) (lf 1080966172667117626) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 1130484879725854732) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 114360350015526) (lf 3375425) (lf 3375425))) (node (node (lf 6375858207) (lf 109956800512028) (lf 6375858207) (lf 6375858207)) (node (lf 126458200129730) (lf 963880277192048712) (lf 126458200129730) (lf 126458200129730)) (node (lf 16175177963) (lf 1130517867088445482) (lf 16175177963) (lf 16175177963)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 117657073008724) (lf 1409392645) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 7379562419573154644020) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1728595) (lf 981902372551442516) (lf 1728595) (lf 1728595)) (node (lf 1693419988264484952) (lf 720652912099065868) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1140957193) (lf 7896026202248525037592) (lf 1140957193) (lf 1140957193)) (node (lf 103915996995733) (lf 1053942375476985910) (lf 103915996995733) (lf 103915996995733)) (node (lf 1126021967331868826) (lf 1053962168028708954) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227927) (lf 111061009776666) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346069) (lf 1116976278928293912) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575585) (lf 8412724206189379584058) (lf 12953575585) (lf 12953575585)) (node (lf 57731139018789) (lf 1130517865612050452) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 111063425695806) (lf 3244369) (lf 3244369))) (node (node (lf 123158188531864) (lf 136347495530524) (lf 123158188531864) (lf 123158188531864)) (node (lf 14027399305) (lf 109959619182664) (lf 14027399305) (lf 14027399305)) (node (lf 110621361578709332567638062) (lf 2007144) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 94567328481308))) (node (node (node (lf 73735) (lf 1117012563684425818) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 1026919677798481972) (lf 4228243495) (lf 4228243495)) (node (lf 5973385237) (lf 1080987063388209236) (lf 5973385237) (lf 5973385237)) (node (lf 2105533) (lf 8781559983183671934988) (lf 2105533) (lf 2105533))) (node (node (lf 1204243) (lf 9150449835259330035736) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 9150566945342316298294) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690034767) (lf 8855491123045232099428) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227941) (lf 104464342564896) (lf 3227941) (lf 3227941))) (node (node (lf 84122707067016) (lf 981883680853491740) (lf 84122707067016) (lf 84122707067016)) (node (lf 14161633475) (lf 8265042170506912530496) (lf 14161633475) (lf 14161633475)) (node (lf 16040911075) (lf 1130507970409906202) (lf 16040911075) (lf 16040911075)) (node (lf 3391845) (lf 13959364688) (lf 3391845) (lf 3391845))) (node (node (lf 55528894341157) (lf 1117010363385823260) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053962173398212746) (lf 8634103157169387765832) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 202317723713640) (lf 138002265997386) (lf 202317723713640) (lf 202317723713640)) (lf 981879286095626284))) (node (node (node (lf 900803498022609028) (lf 837753097467166744) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1974447) (lf 981883683269722164) (lf 1974447) (lf 1974447)) (node (lf 66526426882133) (lf 131949851967572) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 765693307493105684) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 1026904284635758616) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150619963546) (lf 1116992771602710582) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610177982670) (lf 1130491476527284232) (lf 122610177982670) (lf 122610177982670)) (node (lf 3473717) (lf 111061680865316) (lf 3473717) (lf 3473717))) (node (node (lf 18143888236557) (lf 102259682131996) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026930679425286276) (lf 8412679173491640680512) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925227) (lf 1130517866685792292) (lf 1925227) (lf 1925227)) (node (lf 3457393) (lf 999906875724726340) (lf 3457393) (lf 3457393))) (node (node (lf 8412526040113556504708) (lf 1080990361923141660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027448523) (lf 126450682986572) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 7453160220494521352200) (lf 2023651) (lf 2023651)) (lf 1053942377691824182)))) (node (node (node (node (lf 1204363) (lf 105562445430848) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 981879285223211052) (lf 58827831877675) (lf 58827831877675)) (node (lf 132505178595529) (lf 1117015860944044108) (lf 132505178595529) (lf 132505178595529)) (node (lf 7986798679) (lf 81373255860236) (lf 7986798679) (lf 7986798679))) (node (node (lf 139275) (lf 810731501447970840) (lf 139275) (lf 139275)) (node (lf 12148170899) (lf 8043645207327418089526) (lf 12148170899) (lf 12148170899)) (node (lf 103972048137830297584074776) (lf 1080981566769725526) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3293453) (lf 10067050518) (lf 3293453) (lf 3293453))) (node (node (lf 100615582834835) (lf 8486529178191163850776) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115691372719) (lf 1026922976333430842) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913024067) (lf 1130496974353940492) (lf 6913024067) (lf 6913024067)) (node (lf 3547567) (lf 130853024677926) (lf 3547567) (lf 3547567))) (node (node (lf 53328528777241) (lf 1035937872303685660) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933703852101) (lf 1035937872303718472) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177901) (lf 1130534359763107882) (lf 16175177901) (lf 16175177901)) (lf 3408255))) (node (node (node (lf 4630683653) (lf 125351037141003) (lf 4630683653) (lf 4630683653)) (node (lf 164929764409380) (lf 900818887158333492) (lf 164929764409380) (lf 164929764409380)) (node (lf 5839151171) (lf 1053959967663112276) (lf 5839151171) (lf 5839151171)) (node (lf 140754200477940) (lf 111060070252556) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5435957257) (lf 9150404799263056248856) (lf 5435957257) (lf 5435957257)) (node (lf 1098981675319574676) (lf 963870381587464246) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 745557) (lf 8855464099248444571744) (lf 745557) (lf 745557)) (node (lf 3490073) (lf 7453340374375221149722) (lf 3490073) (lf 3490073))) (node (node (lf 18143619751945) (lf 94563100622876) (lf 18143619751945) (lf 18143619751945)) (node (lf 1153027620231151776) (lf 8855464078357723643962) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1603338648727093284) (lf 1130496975025029142) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359063) (lf 12751536190) (lf 3359063) (lf 3359063))) (node (node (lf 2617548835) (lf 123151745450012) (lf 2617548835) (lf 2617548835)) (node (lf 50033081294923) (lf 8855401035659521736776) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192058063) (lf 1130514569895690302) (lf 132507192058063) (lf 132507192058063)) (lf 105562444922908))) (node (node (node (lf 9739988966106397196292) (lf 123154631475296) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433767) (lf 963869282075836468) (lf 1433767) (lf 1433767)) (node (lf 1761367) (lf 1053967664244621396) (lf 1761367) (lf 1761367)) (node (lf 1153058959936815292) (lf 84672327663636) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1812127763) (lf 8265042148516679974936) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220062870) (lf 8634103147273783115830) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825364451415) (lf 1080989263351119972) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260711) (lf 10738270240) (lf 3260711) (lf 3260711))) (node (node (lf 32437673631771) (lf 1080962874132037660) (lf 32437673631771) (lf 32437673631771)) (node (lf 46734412161093) (lf 1008911876090331200) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454243941) (lf 1130496975696117792) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457383) (lf 14899019870) (lf 3457383) (lf 3457383))) (node (node (lf 11611185315) (lf 119855223881756) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 8855473093253559795784) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248952529) (lf 1130525566220091472) (lf 17248952529) (lf 17248952529)) (lf 981883684142137396))) (node (node (node (lf 614411) (lf 963853888912588824) (lf 614411) (lf 614411)) (node (lf 1974445) (lf 9150611980239078457396) (lf 1974445) (lf 1974445)) (node (lf 53332287348761) (lf 8855419057754612645974) (lf 53332287348761) (lf 53332287348761)) (node (lf 3318163) (lf 9932832788) (lf 3318163) (lf 3318163))) (node (node (lf 83417800140907063963435012) (lf 1116976278525345816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685107381) (lf 8486367067296275890234) (lf 12685107381) (lf 12685107381)) (node (lf 53332690018337) (lf 16442785800) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424567) (lf 130852890460196) (lf 3424567) (lf 3424567))) (node (node (lf 1946378253) (lf 1026922976333217820) (lf 1946378253) (lf 1946378253)) (node (lf 13893181635) (lf 981890280339488832) (lf 13893181635) (lf 13893181635)) (node (lf 1630361895557480490) (lf 16443031590) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3391859)) (node (node (lf 10847144912193109417990) (lf 131949851967516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695947) (lf 8456405068) (lf 1695947) (lf 1695947)) (node (lf 2056371) (lf 91268592222216) (lf 2056371) (lf 2056371)) (lf 900822189384204346))))) (node (node (node (node (node (lf 286725) (lf 1026922976333217799) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 864785692092792876) (lf 15503581351) (lf 15503581351)) (node (lf 16040845519) (lf 1117010363385823308) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 9127526408) (lf 2040053) (lf 2040053))) (node (node (lf 1155085) (lf 1053925882802176024) (lf 1155085) (lf 1155085)) (node (lf 1974417) (lf 9150666023434607001652) (lf 1974417) (lf 1974417)) (node (lf 66526963769429) (lf 8855446079352376918102) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 1071938082557329428) (lf 3547567) (lf 3547567))) (node (node (lf 83572884127876) (lf 8486466127796380549144) (lf 83572884127876) (lf 83572884127876)) (node (lf 864795044787683500) (lf 8855337977568157040698) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 123710025113761) (lf 1103496267042521096) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473723) (lf 7453367401470543560740) (lf 3473723) (lf 3473723))) (node (node (lf 4228128799) (lf 981890277923356700) (lf 4228128799) (lf 4228128799)) (node (lf 15503909065) (lf 1026926276613275712) (lf 15503909065) (lf 15503909065)) (node (lf 131407411962027) (lf 137999850078246) (lf 131407411962027) (lf 131407411962027)) (lf 3408249))) (node (node (node (lf 1597603) (lf 1026930675532202056) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 9150620983040286703660) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353681) (lf 125352782102604) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130743) (lf 84671790792716) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433745) (lf 9150395792063801491480) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 900819986669961270) (lf 12550824083) (lf 12550824083)) (node (lf 6107586635) (lf 1008926171754922074) (lf 6107586635) (lf 6107586635)) (node (lf 3260687) (lf 720660608680460314) (lf 3260687) (lf 3260687))) (node (node (lf 117657945956498) (lf 8855473066865280729112) (lf 117657945956498) (lf 117657945956498)) (node (lf 105565935550638) (lf 8043744288718243676218) (lf 105565935550638) (lf 105565935550638)) (node (lf 15772475619) (lf 1130525561656688652) (lf 15772475619) (lf 15772475619)) (node (lf 3260741) (lf 11409358890) (lf 3260741) (lf 3260741))) (node (node (lf 87046200935750735069642768) (lf 117653516156956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729259970569) (lf 981894675970031688) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574827) (lf 16845979722) (lf 69826572574827) (lf 69826572574827)) (lf 9328361479))) (node (node (node (lf 13221568645) (lf 9329164372) (lf 13221568645) (lf 13221568645)) (node (lf 12684992653) (lf 8486403092794760036404) (lf 12684992653) (lf 12684992653)) (node (lf 14430134467) (lf 1035947767908483156) (lf 14430134467) (lf 14430134467)) (node (lf 2056411) (lf 7231979437793722482700) (lf 2056411) (lf 2056411))) (node (node (lf 14026940557) (lf 7896044216647034552344) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 1053942375477051446) (lf 34638307581975) (lf 34638307581975)) (node (lf 794653) (lf 1053965466563592288) (lf 794653) (lf 794653)) (node (lf 3293467) (lf 7453367395972985421850) (lf 3293467) (lf 3293467))) (node (node (lf 88520954929301) (lf 1116987273641295900) (lf 88520954929301) (lf 88520954929301)) (node (lf 1614019) (lf 1053944575842664506) (lf 1614019) (lf 1614019)) (node (lf 1099004218327990436) (lf 1130517865746268182) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162463) (lf 13154189380) (lf 3162463) (lf 3162463))) (node (node (lf 15235063971) (lf 136347495596060) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 8855419050058031251528) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317913796782) (lf 1103512763341062206) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 123154631229468))) (node (node (node (lf 9731907717) (lf 128652189614186) (lf 9731907717) (lf 9731907717)) (node (lf 16040452267) (lf 1053941275965423668) (lf 16040452267) (lf 16040452267)) (node (lf 14967038163) (lf 1080990361923141716) (lf 14967038163) (lf 14967038163)) (node (lf 17249018097) (lf 7010483405318030360596) (lf 17249018097) (lf 17249018097))) (node (node (lf 10403111059) (lf 900803496814116888) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629418) (lf 8855473083357955145782) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195727) (lf 1117019159881777254) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260715) (lf 855771897110446112) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897477251082) (lf 100060658843676) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97926681079912863791333380) (lf 1008911876090396736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755017) (lf 1130517866417356832) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457387) (lf 882809987549134910) (lf 3457387) (lf 3457387))) (node (node (lf 12148121765) (lf 1117015860944044060) (lf 12148121765) (lf 12148121765)) (node (lf 1695823) (lf 9150666034429723279432) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 138004682096728) (lf 679987) (lf 679987)) (lf 837769595577647158)))) (node (node (node (node (lf 548883) (lf 1116994971498381370) (lf 548883) (lf 548883)) (node (lf 1035927981531652258) (lf 94563637755948) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 62127843418185) (lf 1080983764853276748) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523817079) (lf 7231979435594699227144) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000833945388945089052676) (lf 6641602569237720039448) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691421747) (lf 8412553067204515938358) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865689) (lf 9150611998930776129622) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 87970996813846) (lf 3227913) (lf 3227913))) (node (node (lf 98966248267908) (lf 963853891597418520) (lf 98966248267908) (lf 98966248267908)) (node (lf 35738356211759) (lf 981886979388571706) (lf 35738356211759) (lf 35738356211759)) (node (lf 140752589668512) (lf 134699302060040) (lf 140752589668512) (lf 140752589668512)) (node (lf 3309887) (lf 104464745218086) (lf 3309887) (lf 3309887))) (node (node (lf 6375596059) (lf 1116998268757737500) (lf 6375596059) (lf 6375596059)) (node (lf 15503909071) (lf 9150666030031676768320) (lf 15503909071) (lf 15503909071)) (node (lf 9224444023324234301610) (lf 16845717546) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506553))) (node (node (node (lf 1409359877) (lf 126450682920971) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 7379535397975390371892) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1080987069898670224) (lf 126452293746764) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1117028512710705334) (lf 87970325725196) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1695919) (lf 7379517368183718068248) (lf 1695919) (lf 1695919)) (node (lf 169328347856916) (lf 981884780365316150) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245001371) (lf 8855473103149164445786) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 7010528444612839030810) (lf 3227925) (lf 3227925))) (node (node (lf 1253401) (lf 9150638986443679940632) (lf 1253401) (lf 1253401)) (node (lf 175926223028256) (lf 8634058113476532584506) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 1130491477332590612) (lf 15772442787) (lf 15772442787)) (node (lf 3244363) (lf 936842186887659562) (lf 3244363) (lf 3244363))) (node (node (lf 123708011454617) (lf 126450682920988) (lf 123708011454617) (lf 123708011454617)) (node (lf 57730333745161) (lf 1053952271081701448) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324303) (lf 2056280) (lf 69826438324303) (lf 69826438324303)) (lf 83572212531224))) (node (node (node (lf 11074183301) (lf 1008926172627337306) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 98961684267060) (lf 3154468903) (lf 3154468903)) (node (lf 5704933445) (lf 119855223881812) (lf 5704933445) (lf 5704933445)) (node (lf 2056381) (lf 7453367388276404027404) (lf 2056381) (lf 2056381))) (node (node (lf 1319057) (lf 864774696976515096) (lf 1319057) (lf 1319057)) (node (lf 105015642841239) (lf 963870384271835190) (lf 105015642841239) (lf 105015642841239)) (node (lf 12839366270349736509468) (lf 8855473108646722584676) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3277089) (lf 7453223284083444187168) (lf 3277089) (lf 3277089))) (node (node (lf 720660063086346376) (lf 900818886352863260) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1663171) (lf 900825484228100160) (lf 1663171) (lf 1663171)) (node (lf 61029942616103) (lf 1130491477735243802) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342687) (lf 122059347443786) (lf 3342687) (lf 3342687))) (node (node (lf 8338730055520019054755) (lf 1026938369496236060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314768067) (lf 9150593976835685220424) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974385) (lf 134703328591940) (lf 1974385) (lf 1974385)) (lf 131950724382748))) (node (node (node (lf 10268844169) (lf 774702701744455704) (lf 10268844169) (lf 10268844169)) (node (lf 1433773) (lf 8412679166894570913844) (lf 1433773) (lf 1433773)) (node (lf 1108007568553951382) (lf 1117021358502264916) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248952513) (lf 738671709728833556) (lf 17248952513) (lf 17248952513))) (node (node (lf 14161240211) (lf 963853888913047576) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 1053942376819408950) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160269373654) (lf 1130480481410842632) (lf 123160269373654) (lf 123160269373654)) (node (lf 3375413) (lf 7674755349754201849888) (lf 3375413) (lf 3375413))) (node (node (lf 119859250946186) (lf 1053942375476805660) (lf 119859250946186) (lf 119859250946186)) (node (lf 125907571875973) (lf 1080969471202066496) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642313) (lf 1130496975964553252) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375473) (lf 8781560010671462629438) (lf 3375473) (lf 3375473))) (node (node (lf 15369412773) (lf 1080989262411497500) (lf 15369412773) (lf 15369412773)) (node (lf 6375989323) (lf 119852807913548) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 81372987424776) (lf 2007251) (lf 2007251)) (lf 1008906381418037302)))) (node (node (node (node (lf 1204357) (lf 1008911878976176192) (lf 1204357) (lf 1204357)) (node (lf 1351817) (lf 1035922479140995116) (lf 1351817) (lf 1351817)) (node (lf 101553901283135817486237712) (lf 1035951066443415628) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800679) (lf 8191264170624869285896) (lf 8523800679) (lf 8523800679))) (node (node (lf 774698310208405636) (lf 9150359763266782461976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282405043) (lf 837769594705231926) (lf 12282405043) (lf 12282405043)) (node (lf 66526426767385) (lf 1035945570495938646) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 91269531746326) (lf 3178765) (lf 3178765))) (node (node (lf 84023517438318590189256710) (lf 8634085116382599184408) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96114251522628260181950494) (lf 102263037722682) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 1130485979237498892) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 11140792358) (lf 3408193) (lf 3408193))) (node (node (lf 1318945) (lf 963880277192015900) (lf 1318945) (lf 1318945)) (node (lf 126458200178888) (lf 981894675969966152) (lf 126458200178888) (lf 126458200178888)) (node (lf 15906726117) (lf 138000118513706) (lf 15906726117) (lf 15906726117)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 119856096297044) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 8412580087702768582708) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5839167571) (lf 1008923970718318676) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161192) (lf 91268860657676) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2214731789) (lf 8264961083723387158552) (lf 2214731789) (lf 2214731789)) (node (lf 99517816152213) (lf 1080963973643862070) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967331803290) (lf 1080983765792981082) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277079) (lf 10335485978) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768329) (lf 810742494416699420) (lf 18143619768329) (lf 18143619768329)) (node (lf 17248559295) (lf 8634085135074296856634) (lf 17248559295) (lf 17248559295)) (node (lf 1603338648727339076) (lf 1130488178931875862) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342673) (lf 114361960628286) (lf 3342673) (lf 3342673))) (node (node (lf 123158188531856) (lf 8456339484) (lf 123158188531856) (lf 123158188531856)) (node (lf 114912455598217) (lf 8265105225299742343240) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192090855) (lf 2056296) (lf 132507192090855) (lf 132507192090855)) (lf 98965375057948))) (node (node (node (lf 188423) (lf 119856096591962) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 1035926877187440692) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 1117015860944044116) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 936825694213242892) (lf 2007277) (lf 2007277))) (node (node (lf 1543675923) (lf 864774699795087384) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161190) (lf 981884782781349942) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825498701915) (lf 9150639028225121796196) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 111061412429856) (lf 3162407) (lf 3162407))) (node (node (lf 87971199107208) (lf 1008905279020367900) (lf 87971199107208) (lf 87971199107208)) (node (lf 15235375299) (lf 900825487046672448) (lf 15235375299) (lf 15235375299)) (node (lf 16577847527) (lf 1130525562596212762) (lf 16577847527) (lf 16577847527)) (node (lf 3424613) (lf 13959495760) (lf 3424613) (lf 3424613))) (node (node (lf 10773132750418740527108) (lf 1035947767908483100) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634058124478159274122) (lf 8855464086054305038408) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317723713616) (lf 1130525565817438282) (lf 202317723713616) (lf 202317723713616)) (lf 1116987274916986924))) (node (node (node (lf 106507) (lf 900803493189877784) (lf 106507) (lf 106507)) (node (lf 16174817455) (lf 8412724202890844700724) (lf 16174817455) (lf 16174817455)) (node (lf 48934106603545) (lf 136347898544212) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227907) (lf 104463537258516) (lf 3227907) (lf 3227907))) (node (node (lf 46731190542357) (lf 1035911484024717336) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224218816401005428890) (lf 864793388674187322) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 1130493675550572552) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 11006574628) (lf 3522869) (lf 3522869))) (node (node (lf 2214830107) (lf 102260219002908) (lf 2214830107) (lf 2214830107)) (node (lf 1026930679425286276) (lf 9150548936441364922432) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030076604459) (lf 1130525563267301412) (lf 61030076604459) (lf 61030076604459)) (node (lf 3482023) (lf 107759119564868) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 1117019159478976540) (lf 1368103) (lf 1368103)) (node (lf 1712335) (lf 128649974677580) (lf 1712335) (lf 1712335)) (node (lf 2023635) (lf 7453178234893030866952) (lf 2023635) (lf 2023635)) (lf 1080963975456096310)))) (node (node (node (node (lf 1335435) (lf 109960491532360) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 9150593961442522431532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132506252353743) (lf 123153758814284) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986798647) (lf 7010429357724455305228) (lf 7986798647) (lf 7986798647))) (node (node (lf 385041) (lf 7896017195049270280216) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 8412580088802280210486) (lf 12550856883) (lf 12550856883)) (node (lf 103972048137830297449857048) (lf 8412724223781565628506) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3326221) (lf 10067181590) (lf 3326221) (lf 3326221))) (node (node (lf 118207768879251) (lf 8634103130781108699160) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911309487) (lf 1035930175722389562) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504023779) (lf 16442818572) (lf 15504023779) (lf 15504023779)) (node (lf 3457347) (lf 7231979452087373643814) (lf 3457347) (lf 3457347))) (node (node (lf 53330676293661) (lf 1080973869248479260) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874309) (lf 1080973869248512072) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676909) (lf 16443228222) (lf 15906676909) (lf 15906676909)) (lf 3441023))) (node (node (node (lf 4630814725) (lf 125353654517844) (lf 4630814725) (lf 4630814725)) (node (lf 164929764409356) (lf 7896107282434980642868) (lf 164929764409356) (lf 164929764409356)) (node (lf 5839151123) (lf 1080981565829988436) (lf 5839151123) (lf 5839151123)) (node (lf 140754200477940) (lf 114358605185036) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5436088337) (lf 819738703521300504) (lf 5436088337) (lf 5436088337)) (node (lf 1098977826827436180) (lf 981884780365381686) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 745549) (lf 9150612004428334268512) (lf 745549) (lf 745549)) (node (lf 3162395) (lf 855768597501820954) (lf 3162395) (lf 3162395))) (node (node (lf 48930482233365) (lf 94563637493788) (lf 48930482233365) (lf 48930482233365)) (node (lf 1597507) (lf 1026922978078392378) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 16442900502) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490135) (lf 130854635290686) (lf 3490135) (lf 3490135))) (node (node (lf 2885984291) (lf 125351037141020) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 9150548940839411433544) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058031) (lf 1130517868430622782) (lf 132507192058031) (lf 132507192058031)) (lf 9328754716))) (node (node (node (lf 79791760533807327459983364) (lf 1117018059967332363) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1564847) (lf 981883680853753908) (lf 1564847) (lf 1564847)) (node (lf 52232775720983) (lf 1080989262411497556) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826438225983) (lf 7010456383720266088468) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10134659219) (lf 8412616101106624823320) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 8855464076158700388406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105784551419033653416149022) (lf 1117018060370149476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 130852622024736) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 1116991671687872540) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505183301) (lf 1035933474257207360) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755045) (lf 16442982432) (lf 66527500755045) (lf 66527500755045)) (node (lf 3228009) (lf 130856782774366) (lf 3228009) (lf 3228009))) (node (node (lf 12148056227) (lf 1026943867054456860) (lf 12148056227) (lf 12148056227)) (node (lf 42336231399437) (lf 9150620998433449492552) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153054011731837136) (lf 1130534362313244752) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 1026919680415924276))) (node (node (node (lf 1155211) (lf 981868287690506264) (lf 1155211) (lf 1155211)) (node (lf 16174817453) (lf 1026919679543509044) (lf 16174817453) (lf 16174817453)) (node (lf 66526426882121) (lf 981902374967394390) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326211) (lf 9932963860) (lf 3326211) (lf 3326211))) (node (node (lf 83418980732527781374738436) (lf 83571340115992) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685107373) (lf 9150449853951027707962) (lf 12685107373) (lf 12685107373)) (node (lf 53332689952801) (lf 16845438984) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 7231979450987862016036) (lf 3522871) (lf 3522871))) (node (node (lf 18143888187405) (lf 1053944574500093980) (lf 18143888187405) (lf 18143888187405)) (node (lf 14430052547) (lf 8412724209487914467392) (lf 14430052547) (lf 14430052547)) (node (lf 131407546245347) (lf 16845684774) (lf 131407546245347) (lf 131407546245347)) (lf 3473779)) (node (node (lf 88859811120685952352403462) (lf 136347898544156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 981902372551442508) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 104462731952136) (lf 1859795) (lf 1859795)) (lf 102263910137914))))) (node (node (node (node (node (lf 548869) (lf 1026922976333217803) (lf 548869) (lf 548869)) (node (lf 15503646887) (lf 9150449846254446313516) (lf 15503646887) (lf 15503646887)) (node (lf 1712209) (lf 117656200593484) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 122054918258696) (lf 2007269) (lf 2007269))) (node (node (lf 24740152582149) (lf 1080947480969052184) (lf 24740152582149) (lf 24740152582149)) (node (lf 16174817425) (lf 837769591886659638) (lf 16174817425) (lf 16174817425)) (node (lf 53332287332377) (lf 9150593984532266614870) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 1071938082557460500) (lf 3383707) (lf 3383707))) (node (node (lf 98966248267922) (lf 8634040080386325397528) (lf 98966248267922) (lf 98966248267922)) (node (lf 1564735) (lf 9150485882748046737466) (lf 1564735) (lf 1564735)) (node (lf 141302345375905) (lf 1130517864806744072) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211583) (lf 936838888352776228) (lf 3211583) (lf 3211583))) (node (node (lf 6375612447) (lf 1008911876090232860) (lf 6375612447) (lf 6375612447)) (node (lf 14430101699) (lf 1035933475868033088) (lf 14430101699) (lf 14430101699)) (node (lf 131407411765419) (lf 1130525563401519142) (lf 131407411765419) (lf 131407411765419)) (lf 3424633))) (node (node (node (lf 873787397950750852) (lf 1053952273296474184) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 129205167038635) (lf 9150666019036560490540) (lf 129205167038635) (lf 129205167038635)) (node (lf 1080987069898670280) (lf 1053968763756265548) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577781975) (lf 7010456379322219577356) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695889) (lf 810731504266543128) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 8412616117599299239990) (lf 1482805) (lf 1482805)) (node (lf 6107586587) (lf 8634103167064992415834) (lf 6107586587) (lf 6107586587)) (node (lf 3293455) (lf 7453223280784909303834) (lf 3293455) (lf 3293455))) (node (node (lf 963870386017198226) (lf 9150620972045170425880) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 105015844192430) (lf 8412679170193105797178) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007363) (lf 137998105378828) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 130853293113386) (lf 3342661) (lf 3342661))) (node (node (lf 87046201075363972919787536) (lf 119852807847964) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57730333810761) (lf 1008916274136907848) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826572574823) (lf 16443375696) (lf 69826572574823) (lf 69826572574823)) (lf 83572212072472))) (node (node (node (lf 10000375941) (lf 1008923973604081750) (lf 10000375941) (lf 10000375941)) (node (lf 15906218125) (lf 8855337974269622157364) (lf 15906218125) (lf 15906218125)) (node (lf 14430134419) (lf 1053962166686400596) (lf 14430134419) (lf 14430134419)) (node (lf 2056379) (lf 7453340366678639755276) (lf 2056379) (lf 2056379))) (node (node (lf 10805715081) (lf 8412553050711841521688) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 1116992771199762486) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 696397) (lf 9150666047623862812768) (lf 696397) (lf 696397)) (node (lf 3178785) (lf 909811793030365210) (lf 3178785) (lf 3178785))) (node (node (lf 84122774184073) (lf 819754091852234780) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624713411) (lf 9150666026733141884986) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 137998776336406) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211615) (lf 130855037943876) (lf 3211615) (lf 3211615))) (node (node (lf 11476983971) (lf 8456405020) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 981894678385999944) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1080995317913600174) (lf 1130534361105285182) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 125353654517788))) (node (node (node (lf 10268778629) (lf 1117024657037197323) (lf 10268778629) (lf 10268778629)) (node (lf 12819226791) (lf 1080962874132299828) (lf 12819226791) (lf 12819226791)) (node (lf 14430134423) (lf 1117019159478976596) (lf 14430134423) (lf 14430134423)) (node (lf 17249018081) (lf 7453205263087864905748) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013723795) (lf 83568521478168) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629402) (lf 1035927978309894198) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025162959) (lf 9150666053121420951658) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309867) (lf 8781505950983259668512) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897410068490) (lf 100061195714588) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681115941660810297348) (lf 1026926274868314176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642341) (lf 137999447425056) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162479) (lf 7674755366246876266558) (lf 3162479) (lf 3162479))) (node (node (lf 11611185285) (lf 123153758814236) (lf 11611185285) (lf 11611185285)) (node (lf 5436465227) (lf 1080973870188331080) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 138003608305758) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 864791193341919286)))) (node (node (node (node (lf 548899) (lf 102263910547514) (lf 548899) (lf 548899)) (node (lf 1368229) (lf 981879282807177260) (lf 1368229) (lf 1368229)) (node (lf 62128917192781) (lf 1117012562409111628) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147495) (lf 7453340364479616499720) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017446539126980612) (lf 7379472332187444281368) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959857203) (lf 8486340043499488362550) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 1026938371241181270) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 7010483406417541988374) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 981868290106933272) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 1008908577555447866) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564843680) (lf 137997836943368) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326271) (lf 107763280150566) (lf 3326271) (lf 3326271))) (node (node (lf 4228112407) (lf 105561572507676) (lf 4228112407) (lf 4228112407)) (node (lf 117661570236610) (lf 1116998269160849472) (lf 117661570236610) (lf 117661570236610)) (node (lf 9224435015574619766954) (lf 1130507971483648042) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3539321))) (node (node (node (lf 2483101701) (lf 131950724382796) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 837768492375031860) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8855446076609906933904) (lf 1117024657037197388) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2039929) (lf 7010483400919983849484) (lf 2039929) (lf 2039929))) (node (node (lf 113261375783050) (lf 819738700165857304) (lf 113261375783050) (lf 113261375783050)) (node (lf 169328347742228) (lf 1026920777310109750) (lf 169328347742228) (lf 169328347742228)) (node (lf 120410684874907) (lf 1035947769519194202) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277077) (lf 765696604954247194) (lf 3277077) (lf 3277077))) (node (node (lf 18143619768341) (lf 9150666008041444212760) (lf 18143619768341) (lf 18143619768341)) (node (lf 21475368992) (lf 8855419042361449857082) (lf 21475368992) (lf 21475368992)) (node (lf 8634112179769926238370) (lf 16442884116) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178833) (lf 93465468403754) (lf 3178833) (lf 3178833))) (node (node (lf 105563922038928) (lf 128649974611996) (lf 105563922038928) (lf 105563922038928)) (node (lf 14027399365) (lf 1080973869248577608) (lf 14027399365) (lf 14027399365)) (node (lf 69826438324271) (lf 16443490398) (lf 69826438324271) (lf 69826438324271)) (lf 1026904287253135384))) (node (node (node (lf 13221666949) (lf 1053962168901124186) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 981883680853688372) (lf 4228243499) (lf 4228243499)) (node (lf 5704933397) (lf 1026943867054456916) (lf 5704933397) (lf 5704933397)) (node (lf 2105589) (lf 7674755338759085572108) (lf 2105589) (lf 2105589))) (node (node (lf 14027071633) (lf 7896071238244798824472) (lf 14027071633) (lf 14027071633)) (node (lf 105015642742935) (lf 8486484158687564480566) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 9150621013826612281444) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 91270202834976) (lf 3178789) (lf 3178789))) (node (node (lf 720660063086346376) (lf 98961147199516) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1728707) (lf 7896107289032050409536) (lf 1728707) (lf 1728707)) (node (lf 13208400242012188368994) (lf 1130496975293464602) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3514795) (lf 13556842570) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 1053959967663112220) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 1008916276150272072) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856913489) (lf 1130534361507938372) (lf 62129856913489) (lf 62129856913489)) (lf 136348770959388))) (node (node (node (lf 13490069641) (lf 810731499300290584) (lf 13490069641) (lf 13490069641)) (node (lf 12953444525) (lf 8855401024664405458996) (lf 12953444525) (lf 12953444525)) (node (lf 53332287348821) (lf 128651317035092) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248821441) (lf 91269397528596) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220629) (lf 981868287690965016) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 9150666024534118629430) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123160269373646) (lf 1130485978969063432) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391797) (lf 91270471270436) (lf 3391797) (lf 3391797))) (node (node (lf 981886983751221386) (lf 1116992771199516700) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125357748953282) (lf 1116998268757901376) (lf 125357748953282) (lf 125357748953282)) (node (lf 13282196226605860044872) (lf 16443015204) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3408241) (lf 8781650082664010203198) (lf 3408241) (lf 3408241))) (node (node (lf 15369281669) (lf 1117018059967332380) (lf 15369281669) (lf 15369281669)) (node (lf 7449731147) (lf 123151745450060) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 7453151213295266594824) (lf 2007219) (lf 2007219)) (lf 1026920777309929479)))) (node (node (node (node (lf 1335429) (lf 1053947875249963072) (lf 1335429) (lf 1335429)) (node (lf 11141415048) (lf 1080958476085788716) (lf 11141415048) (lf 11141415048)) (node (lf 101553901350691461298454544) (lf 1053965465221333068) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523800663) (lf 8781559980984648679432) (lf 8523800663) (lf 8523800663))) (node (node (lf 94567664820362) (lf 6862999526919656341528) (lf 94567664820362) (lf 94567664820362)) (node (lf 12550840499) (lf 864791189114060854) (lf 12550840499) (lf 12550840499)) (node (lf 103971162662587912732344344) (lf 9150639020528540401750) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195149) (lf 104463671476246) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279848181766) (lf 9150593950447406153752) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115691405495) (lf 963872580610719802) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181475939) (lf 1130488178260787212) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 122056931524646) (lf 3440961) (lf 3440961))) (node (node (lf 35736342749209) (lf 981894675969933340) (lf 35736342749209) (lf 35736342749209)) (node (lf 126458200178882) (lf 1008916274136842312) (lf 126458200178882) (lf 126458200178882)) (node (lf 15906726061) (lf 1130525563669954602) (lf 15906726061) (lf 15906726061)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 123154631229524) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 9150449850652492824628) (lf 1417261) (lf 1417261)) (node (lf 5704933443) (lf 1026938369496236116) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161176) (lf 104463000387596) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5435957261) (lf 8412535036313332006936) (lf 5435957261) (lf 5435957261)) (node (lf 103915996881045) (lf 1116992771199696950) (lf 103915996881045) (lf 103915996881045)) (node (lf 1126020317460381850) (lf 1117012562812010586) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293463) (lf 10335617050) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233367) (lf 819749693805658140) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953559201) (lf 1008908579568877626) (lf 12953559201) (lf 12953559201)) (node (lf 1603338648727339044) (lf 1130491477466808342) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277139) (lf 12751405118) (lf 3277139) (lf 3277139))) (node (node (lf 1008911880453030032) (lf 117653516222492) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 114362699776136) (lf 8412679177889687191624) (lf 114362699776136) (lf 114362699776136)) (node (lf 132507192090831) (lf 16443621486) (lf 132507192090831) (lf 132507192090831)) (lf 100064886702108))) (node (node (node (lf 319495) (lf 1053965467436007520) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 1053941275965358132) (lf 7449600047) (lf 7449600047)) (node (lf 5704818709) (lf 123153758814292) (lf 5704818709) (lf 5704818709)) (node (lf 2007229) (lf 76972793987084) (lf 2007229) (lf 2007229))) (node (node (lf 1812111379) (lf 900803493995544600) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220161174) (lf 8634085132875273601078) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 69825498701911) (lf 1053967665586847844) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211559) (lf 10738139168) (lf 3211559) (lf 3211559))) (node (node (lf 87971199090824) (lf 1026919677798285340) (lf 87971199090824) (lf 87971199090824)) (node (lf 1613893) (lf 105558754033728) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1130534358689366042) (lf 16040911015) (lf 16040911015)) (node (lf 3457381) (lf 852056) (lf 3457381) (lf 3457381))) (node (node (lf 10773348923200854310916) (lf 1053962166686400540) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 9150611991234194735176) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194321) (lf 138002266128458) (lf 16175194321) (lf 16175194321)) (lf 98965375254580))) (node (node (node (lf 221195) (lf 83567984214040) (lf 221195) (lf 221195)) (node (lf 1581229) (lf 8486529193584326639668) (lf 1581229) (lf 1581229)) (node (lf 53332287348809) (lf 8412697199984778100822) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260675) (lf 111060607123476) (lf 3260675) (lf 3260675))) (node (node (lf 46732801155093) (lf 1053925882802634776) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227823600260169882) (lf 8043645209526441345082) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338081) (lf 1130494775062216712) (lf 6510338081) (lf 6510338081)) (node (lf 3359031) (lf 122056797306916) (lf 3359031) (lf 3359031))) (node (node (lf 15944730714125) (lf 981886979388424220) (lf 15944730714125) (lf 15944730714125)) (node (lf 125357547602052) (lf 8412697187890150195264) (lf 125357547602052) (lf 125357547602052)) (node (lf 1630363545429098570) (lf 1130534359360454692) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539313) (lf 1071964470836527172) (lf 3539313) (lf 3539313))) (node (node (lf 10846928735012479320070) (lf 128651317035036) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966989007) (lf 131948912214092) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 87970057289736) (lf 2023603) (lf 2023603)) (lf 100064887291958)))) (node (node (node (node (lf 1597579) (lf 109956800512007) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 8855464070661142249516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353737) (lf 1035953265466703948) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986667575) (lf 7453151215494289850380) (lf 7986667575) (lf 7986667575))) (node (node (lf 385055) (lf 8412526029114077249560) (lf 385055) (lf 385055)) (node (lf 12282388643) (lf 8486367065097252634678) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 8486511200076538052698) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 7453340372176197894166) (lf 3162383) (lf 3162383))) (node (node (lf 118209782161559) (lf 8855464059666025971736) (lf 118209782161559) (lf 118209782161559)) (node (lf 864796144299327662) (lf 1053944574500307002) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15772459235) (lf 1130507969470382092) (lf 15772459235) (lf 15772459235)) (node (lf 3178821) (lf 8781505954281794551846) (lf 3178821) (lf 3178821))) (node (node (lf 35736342700049) (lf 1117002666804314140) (lf 35736342700049) (lf 35736342700049)) (node (lf 44535120437257) (lf 1117002666804346952) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080994218402152620) (lf 16845881406) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3473791))) (node (node (node (lf 9463472261) (lf 126450682986507) (lf 9463472261) (lf 9463472261)) (node (lf 11611234469) (lf 8043681235024925491252) (lf 11611234469) (lf 11611234469)) (node (lf 6107586627) (lf 1117010363385823316) (lf 6107586627) (lf 6107586627)) (node (lf 16712122612) (lf 9395961868) (lf 16712122612) (lf 16712122612))) (node (node (lf 9731940489) (lf 7084387477402337886232) (lf 9731940489) (lf 9731940489)) (node (lf 9002857884217955877012) (lf 1008906378532257846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 745501) (lf 1026943868799320160) (lf 745501) (lf 745501)) (node (lf 3195163) (lf 8191210137324945391642) (lf 3195163) (lf 3195163))) (node (node (lf 48929945329673) (lf 981879282806915100) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033730115) (lf 8634112156672061128762) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 16845553686) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277145) (lf 111063828348996) (lf 3277145) (lf 3277145))) (node (node (lf 2886000675) (lf 126450682986524) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 963880279876485192) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411994831) (lf 138001460691006) (lf 131407411994831) (lf 131407411994831)) (lf 9328820252))) (node (node (node (lf 9740205138888510980100) (lf 1117018061242564708) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1958063) (lf 1008905279020630068) (lf 1958063) (lf 1958063)) (node (lf 12618104422856315822162) (lf 1117018059967332436) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1720444884563640414) (lf 693635712381304852) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403094675) (lf 8633977029991542095896) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 9150611981338590085174) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 9150639029324633423974) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162411) (lf 7231979448788838760480) (lf 3162411) (lf 3162411))) (node (node (lf 32437673615379) (lf 98964502642716) (lf 32437673615379) (lf 32437673615379)) (node (lf 55531042054213) (lf 105561572606016) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498697) (lf 16845635616) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309929) (lf 15972810856) (lf 3309929) (lf 3309929))) (node (node (lf 15369281699) (lf 1035951066443415580) (lf 15369281699) (lf 15369281699)) (node (lf 44535388872717) (lf 8855491107652069310536) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 138003608223832) (lf 974947) (lf 974947)) (lf 1035926879670681652))) (node (node (node (lf 1269899) (lf 1008889885857382424) (lf 1269899) (lf 1269899)) (node (lf 16174653585) (lf 8855473082258443518004) (lf 16174653585) (lf 16174653585)) (node (lf 48934106505241) (lf 8412724221582542372950) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 7453340371076686266388) (lf 3449251) (lf 3449251))) (node (node (lf 99516071190675) (lf 8043744270026546003992) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953559221) (lf 900822185693216826) (lf 12953559221) (lf 12953559221)) (node (lf 6510288929) (lf 1130507969201946632) (lf 6510288929) (lf 6510288929)) (node (lf 3359035) (lf 7453340379872779288612) (lf 3359035) (lf 3359035))) (node (node (lf 2214830101) (lf 105558217064476) (lf 2214830101) (lf 2214830101)) (node (lf 15503794371) (lf 1008911878103760960) (lf 15503794371) (lf 15503794371)) (node (lf 131407546245323) (lf 1130507971215212582) (lf 131407546245323) (lf 131407546245323)) (lf 3539315)) (node (node (lf 12282290339) (lf 810742496564248620) (lf 12282290339) (lf 12282290339)) (node (lf 16040714443) (lf 1008923970718318668) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 107761266884616) (lf 1859763) (lf 1859763)) (lf 102263910203450))))) (node (node (node (node (node (lf 155655) (lf 1053944576715079738) (lf 155655) (lf 155655)) (node (lf 127005875298467) (lf 900814489111822380) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750412365) (lf 1008926169741606988) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007221) (lf 9127657480) (lf 2007221) (lf 2007221))) (node (node (lf 42334217805837) (lf 1116976278524887064) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080969475363537040) (lf 8043618185729653817398) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 66526426865737) (lf 8486529212276024311894) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 5903651740395191353366) (lf 3178761) (lf 3178761))) (node (node (lf 810731505810817156) (lf 8855401009271242670104) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35738356244535) (lf 102260219150394) (lf 35738356244535) (lf 35738356244535)) (node (lf 140752589668560) (lf 137997836812296) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244351) (lf 90166933520420) (lf 3244351) (lf 3244351))) (node (node (lf 2080595991) (lf 1026926274868150300) (lf 2080595991) (lf 2080595991)) (node (lf 15503843523) (lf 9150639008433912496192) (lf 15503843523) (lf 15503843523)) (node (lf 9224444023324234498250) (lf 137999850209318) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3449251))) (node (node (node (lf 1089541) (lf 9328820300) (lf 1089541) (lf 1089541)) (node (lf 129204361715875) (lf 6863008549512073887796) (lf 129204361715875) (lf 129204361715875)) (node (lf 1008921229322158224) (lf 1080990361923141708) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577781943) (lf 7453178237092054122508) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433739) (lf 6863008534118911098904) (lf 1433739) (lf 1433739)) (node (lf 29140480991253) (lf 900819989488533558) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107521051) (lf 1026940570264436826) (lf 6107521051) (lf 6107521051)) (node (lf 3178773) (lf 91269800181786) (lf 3178773) (lf 3178773))) (node (node (lf 117659959230615) (lf 1035911485635477528) (lf 117659959230615) (lf 117659959230615)) (node (lf 1581121) (lf 8855401027962940342330) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 1130534357749841932) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 7231979454286396899370) (lf 3162443) (lf 3162443))) (node (node (lf 106113677861009) (lf 123151745384476) (lf 106113677861009) (lf 106113677861009)) (node (lf 48933703852041) (lf 1026930672914825288) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826572574767) (lf 16846028880) (lf 69826572574767) (lf 69826572574767)) (lf 810731505138958360))) (node (node (node (lf 11074117765) (lf 1035945571368353878) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 9150485879449511854132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 1080983764853276756) (lf 14698569923) (lf 14698569923)) (node (lf 2105595) (lf 855760900920426508) (lf 2105595) (lf 2105595))) (node (node (lf 1187977) (lf 9150422813661565763608) (lf 1187977) (lf 1187977)) (node (lf 11437512784544503578646) (lf 100064014532662) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 696349) (lf 1080987064327864416) (lf 696349) (lf 696349)) (node (lf 3211553) (lf 909811794104107034) (lf 3211553) (lf 3211553))) (node (node (lf 88520954929289) (lf 837768490630152220) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161584323) (lf 1080966173606936634) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820014244) (lf 1130525562327777302) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277151) (lf 114362765934666) (lf 3277151) (lf 3277151))) (node (node (lf 12013887651) (lf 981902372551442460) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 8486511190180933402696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317645164718) (lf 1103496271069052996) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 126453166161948))) (node (node (node (lf 110511187370117) (lf 1117024658312331376) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040452263) (lf 1116991671688134708) (lf 16040452263) (lf 16040452263)) (node (lf 14967038103) (lf 126452293746772) (lf 14967038103) (lf 14967038103)) (node (lf 17249018049) (lf 720657310145576980) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161207443) (lf 963853888912982040) (lf 14161207443) (lf 14161207443)) (node (lf 1414162721943142426) (lf 8855491097756464660534) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245099727) (lf 1117021358905032810) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391789) (lf 882793493800976416) (lf 3391789) (lf 3391789))) (node (node (lf 102264984453258) (lf 1008906378532012060) (lf 102264984453258) (lf 102264984453258)) (node (lf 97926681115943860034904068) (lf 1035933474257272896) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454227529) (lf 1130525562998865952) (lf 62129454227529) (lf 62129454227529)) (node (lf 3285391) (lf 8191264200311683235902) (lf 3285391) (lf 3285391))) (node (node (lf 15369347237) (lf 1035953265466703900) (lf 15369347237) (lf 15369347237)) (node (lf 6376005711) (lf 1117002667207360584) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 1130534363252768862) (lf 2023669) (lf 2023669)) (lf 100064886882358)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562445086784) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532105) (lf 94566456328236) (lf 11208532105) (lf 11208532105)) (node (lf 62128917192777) (lf 119855223881804) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147479) (lf 8781505937789120135176) (lf 8121147479) (lf 8121147479))) (node (node (lf 774698310208405636) (lf 774702704428941336) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187603) (lf 8633913996089433210934) (lf 3557187603) (lf 3557187603)) (node (lf 53332287234073) (lf 8855473100950141190230) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 7453205264187376533526) (lf 3293449) (lf 3293449))) (node (node (lf 47832447000599) (lf 8412724187497681911832) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216705591) (lf 1053944574500241466) (lf 69823216705591) (lf 69823216705591)) (node (lf 140752589553824) (lf 1130534357481406472) (lf 140752589553824) (lf 140752589553824)) (node (lf 3350935) (lf 111061815083046) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 109956263641116) (lf 6375596055) (lf 6375596055)) (node (lf 126457663258818) (lf 109956800544840) (lf 126457663258818) (lf 126457663258818)) (node (lf 9224444022773874507946) (lf 1130514568553513002) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 136348770959436) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695816810634) (lf 8412553066105004310580) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1080987069898621072) (lf 136347898544204) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 66528440295513) (lf 7453205258689818394636) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1187857) (lf 819738700702728216) (lf 1187857) (lf 1187857)) (node (lf 103915996995749) (lf 1035927976699068470) (lf 103915996995749) (lf 103915996995749)) (node (lf 1126021967331868874) (lf 8855491117547673960538) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162391) (lf 104463939911706) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 1080947481909264408) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575613) (lf 981886981804605498) (lf 12953575613) (lf 12953575613)) (node (lf 1876069) (lf 16845537300) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 107764890763326) (lf 3211601) (lf 3211601))) (node (node (lf 123156108083344) (lf 131948912148508) (lf 123156108083344) (lf 123156108083344)) (node (lf 13490495625) (lf 1117002666804412488) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291503) (lf 16846143582) (lf 69826438291503) (lf 69826438291503)) (lf 1053925885017407512))) (node (node (node (lf 13221798021) (lf 1080983766665396314) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 1008905279020564532) (lf 7449468971) (lf 7449468971)) (node (lf 5973385285) (lf 1035951066443415636) (lf 5973385285) (lf 5973385285)) (node (lf 2105581) (lf 8191264172823892541452) (lf 2105581) (lf 2105581))) (node (node (lf 1712273) (lf 8855301930079440338968) (lf 1712273) (lf 1712273)) (node (lf 135802505322647) (lf 8634058111277509328950) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034775) (lf 1035953267077333092) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 7674593220167616217120) (lf 3195173) (lf 3195173))) (node (node (lf 87971199107220) (lf 98961684070428) (lf 87971199107220) (lf 87971199107220)) (node (lf 1859779) (lf 8043681241621995257920) (lf 1859779) (lf 1859779)) (node (lf 108203214782563847118798886) (lf 16845586458) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375461) (lf 130855440597066) (lf 3375461) (lf 3375461))) (node (node (lf 55528894275619) (lf 1080981565829988380) (lf 55528894275619) (lf 55528894275619)) (node (lf 1053955576127045770) (lf 8486529204579442917448) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657386792662138960) (lf 1130517869235929162) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 9329164316))) (node (node (node (lf 13490135177) (lf 819738698689249304) (lf 13490135177) (lf 13490135177)) (node (lf 1581231) (lf 9150566944242804670516) (lf 1581231) (lf 1581231)) (node (lf 48934106603593) (lf 1117024657037197396) (lf 48934106603593) (lf 48934106603593)) (node (lf 1157561459784024256) (lf 93468420816916) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 29139004465171) (lf 1008889885857841176) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150620029082) (lf 1080963974583681078) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123160269340878) (lf 1130488177992351752) (lf 123160269340878) (lf 123160269340878)) (node (lf 3424565) (lf 104464611000356) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236565) (lf 100064014286876) (lf 18143888236565) (lf 18143888236565)) (node (lf 109964384813188) (lf 105561572671552) (lf 109964384813188) (lf 109964384813188)) (node (lf 13282196226605860028488) (lf 1130514568150859812) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3441009) (lf 936856480538820676) (lf 3441009) (lf 3441009))) (node (node (lf 125906229502117) (lf 125352782102556) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449862223) (lf 125351037141068) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 82472499068936) (lf 2056439) (lf 2056439)) (lf 1026920777309929483)))) (node (node (node (node (lf 1597573) (lf 1080969473014235200) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 94566456393772) (lf 1400875) (lf 1400875)) (node (lf 123709085573321) (lf 1080987063388209228) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800631) (lf 74773770731528) (lf 8523800631) (lf 8523800631))) (node (node (lf 94567463469188) (lf 7379508360984463310872) (lf 94567463469188) (lf 94567463469188)) (node (lf 12148170915) (lf 864791189650931766) (lf 12148170915) (lf 12148170915)) (node (lf 103972048106303450790821912) (lf 9150666042126304673878) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3244301) (lf 111060741341206) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279781031942) (lf 1008889887871205400) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405487) (lf 981886979388637242) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181492323) (lf 1130491476795719692) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 11140923430) (lf 3522881) (lf 3522881))) (node (node (lf 35736342732825) (lf 1026930672914726940) (lf 35736342732825) (lf 35736342732825)) (node (lf 1646665) (lf 1026930672914759752) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 138000118644778) (lf 16175177957) (lf 16175177957)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 125351037140999) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 900818886621462580) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 1035945568885194836) (lf 6107619411) (lf 6107619411)) (node (lf 206716307046488) (lf 107761535320076) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 2214731785) (lf 8633895965198249279512) (lf 2214731785) (lf 2214731785)) (node (lf 1098981675319574692) (lf 100064014467126) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 794715) (lf 8486529217773582450784) (lf 794715) (lf 794715)) (node (lf 3326231) (lf 7231979445490303877146) (lf 3326231) (lf 3326231))) (node (node (lf 48929945346057) (lf 900814488306286620) (lf 48929945346057) (lf 48929945346057)) (node (lf 17248559265) (lf 8634103149472806371386) (lf 17248559265) (lf 17248559265)) (node (lf 1603336999258325028) (lf 1130494776001740822) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391829) (lf 122058542137406) (lf 3391829) (lf 3391829))) (node (node (lf 1335331) (lf 119852807913500) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 8634040106774604464200) (lf 1663051) (lf 1663051)) (node (lf 132507192090799) (lf 16846274670) (lf 132507192090799) (lf 132507192090799)) (lf 102263909990428))) (node (node (node (lf 1122313) (lf 1080987065200279648) (lf 1122313) (lf 1122313)) (node (lf 1433771) (lf 98964502839348) (lf 1433771) (lf 1433771)) (node (lf 12544182333624451366932) (lf 1035953265466703956) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1941693) (lf 82473304375316) (lf 1941693) (lf 1941693))) (node (node (lf 5570207763) (lf 7896107267041817853976) (lf 5570207763) (lf 5570207763)) (node (lf 1107986125593821334) (lf 8486529194683838267446) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909938767) (lf 9150666049822886068324) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227943) (lf 122056528871456) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 1035926877187244060) (lf 1269787) (lf 1269787)) (node (lf 46734412128323) (lf 981890277923455040) (lf 46734412128323) (lf 46734412128323)) (node (lf 1108016365720846502) (lf 1130494776672829472) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539301) (lf 15972810840) (lf 3539301) (lf 3539301))) (node (node (lf 10773348927598900822020) (lf 1117012562409111580) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436448843) (lf 1026930674659786824) (lf 5436448843) (lf 5436448843)) (node (lf 16175177937) (lf 1130534361910591562) (lf 16175177937) (lf 16175177937)) (lf 98965375320116))) (node (node (node (lf 352267) (lf 83568521084952) (lf 352267) (lf 352267)) (node (lf 1417361) (lf 8855464075059188760628) (lf 1417361) (lf 1417361)) (node (lf 66526963769431) (lf 8486484176279750525014) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293443) (lf 114359142055956) (lf 3293443) (lf 3293443))) (node (node (lf 46732801187861) (lf 1080947480969510936) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559227) (lf 8412580091001303466042) (lf 12953559227) (lf 12953559227)) (node (lf 53332690018385) (lf 1130496974085505032) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408183) (lf 11006705700) (lf 3408183) (lf 3408183))) (node (node (lf 1946378261) (lf 1008908577555300380) (lf 1946378261) (lf 1946378261)) (node (lf 125357748953220) (lf 8634058116775067467840) (lf 125357748953220) (lf 125357748953220)) (node (lf 1630363545429098538) (lf 1130496976098770982) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359091) (lf 114356189331536) (lf 3359091) (lf 3359091))) (node (node (lf 10847144907794593103878) (lf 1117024657037197340) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040730831) (lf 136347495596108) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 7453205256490795139080) (lf 2056419) (lf 2056419)) (lf 864793392365174842)))) (node (node (node (node (lf 1335443) (lf 109960491597896) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 1026915281496997932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085524113) (lf 1080989262411497548) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130791) (lf 666609716570521612) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 8486313005409049673752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 8633941017687197483062) (lf 12282388627) (lf 12282388627)) (node (lf 6376087627) (lf 8634085152666482901082) (lf 6376087627) (lf 6376087627)) (node (lf 3211535) (lf 87971265249306) (lf 3211535) (lf 3211535))) (node (node (lf 118209782145171) (lf 9150611964845915668504) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565935583414) (lf 1080966172667183162) (lf 105565935583414) (lf 105565935583414)) (node (lf 15369789635) (lf 1130514566540247052) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 111062083518506) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293657) (lf 109959619084316) (lf 53330676293657) (lf 53330676293657)) (node (lf 57730333745221) (lf 109959619117128) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 16443277380) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 10000343173) (lf 126453166162004) (lf 10000343173) (lf 10000343173)) (node (lf 11611234445) (lf 8265042163909842763828) (lf 11611234445) (lf 11611234445)) (node (lf 102157552558725185994768402) (lf 117656200593492) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17181909236) (lf 9396092940) (lf 17181909236) (lf 17181909236))) (node (node (lf 10805715085) (lf 7379535382582227583000) (lf 10805715085) (lf 10805715085)) (node (lf 1098981675319459988) (lf 1026920777310175286) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 794709) (lf 8855473106447699329120) (lf 794709) (lf 794709)) (node (lf 3244315) (lf 855768598575562778) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233353) (lf 1026915279751708700) (lf 48930482233353) (lf 48930482233353)) (node (lf 5570601027) (lf 8855473085556978401338) (lf 5570601027) (lf 5570601027)) (node (lf 1099008066820260036) (lf 1130507970141470742) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342681) (lf 114362363281476) (lf 3342681) (lf 3342681))) (node (node (lf 11476967587) (lf 128649974677532) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 8412697192288196706376) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411994799) (lf 1130525565012131902) (lf 131407411994799) (lf 131407411994799)) (lf 117657073008668))) (node (node (node (lf 9740205143286557491204) (lf 1117019160754192486) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452199) (lf 1026919677798547508) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 125352782102612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640382) (lf 693635713455046676) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013707411) (lf 8855337958876459368472) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 1026920779055136822) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658223678075989245982) (lf 9150666050922397696102) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195179) (lf 7453340377673756033056) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 837769590141796380) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 963875879145603136) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 1130507970812559392) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391851) (lf 7453367415764194721854) (lf 3391851) (lf 3391851))) (node (node (lf 99517413499043) (lf 1053965465221333020) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436448781) (lf 9150639012831959007304) (lf 5436448781) (lf 5436448781)) (node (lf 974899) (lf 16442523736) (lf 974899) (lf 974899)) (lf 1116991672963498036))) (node (node (node (lf 1400971) (lf 1026904284635299864) (lf 1400971) (lf 1400971)) (node (lf 1581201) (lf 9150620987438333214772) (lf 1581201) (lf 1581201)) (node (lf 66526426882073) (lf 8486511197877514797142) (lf 66526426882073) (lf 66526426882073)) (node (lf 3482023) (lf 855765298966937620) (lf 3482023) (lf 3482023))) (node (node (lf 99516071190661) (lf 8265105198911463276568) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559213) (lf 8043681238323460374586) (lf 12953559213) (lf 12953559213)) (node (lf 53332287299617) (lf 1103489669972656136) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 855774096133701668) (lf 3391803) (lf 3391803))) (node (node (lf 2214846491) (lf 105558753935388) (lf 2214846491) (lf 2214846491)) (node (lf 14430101705) (lf 8634103152771341254720) (lf 14430101705) (lf 14430101705)) (node (lf 130307900334283) (lf 1130514568285077542) (lf 130307900334283) (lf 130307900334283)) (lf 3252619)) (node (node (lf 15503515811) (lf 819749695819005996) (lf 15503515811) (lf 15503515811)) (node (lf 1827023) (lf 1035945568885194828) (lf 1827023) (lf 1827023)) (node (lf 1728691) (lf 111059801817096) (lf 1728691) (lf 1728691)) (lf 981886982677020730))))))
set_option maxRecDepth 524288 in
private def p28039 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x438e12e85c89aab438c6aa50d9837e4362871c2df1b311b0e0c480750d851c863bf87208e17095c6bb423f80f61904322823f045d1b0e188815f0e161d243615081a102027a870c69f013d437e12e85daa1bb01fc6b250dba1820cb286cc6410c8a01fc11e82309a8b33c46a250c38bee17bc32090c2a1af0144058808900b6435634586968223036408850d384b60c82868c0770435433e18483289acb19043228d64a19b1e6437fc7930dfd432e02880b703020684088906d0d9143263b386e2a18f1ccc387869a8d331b943a48698a09301ec0608241209143160d5850ea1831d3438a4d65838a097c1194cf199e234d409f8cec99e304dc09a8cf09a8b35146b281331a0d1e7e2ea85c48f0b182c319474d8f0e1e12352c6a5013d1cee39d874d0f3d1cde3c987369ff70a341554b43864e19043228ffb21822d0a84bc25b212d3fee3208ffb060e0c3c5c44ffb8c822bac1848a9e8dfb0ca47fd86fca187155c20085c4a1830c3454750bf841a0b4a85ed005055142ee8168d4ea173185426a8660a16f0a3415450b59b720fb46e250b389162b0a858c55b1f2142be148830f05c9352e05f90248f2b1e5c3ca900c8d531aa43c886889a570a3417286fd0f2e1e043194d099a1233ba694c3f70159345605e90329a2334ac6948d1102de3452694c17b02e234a2695cd2b1a9605d468b5091a12234cc0bf8d34a15b0874828c09f20a21b7a36ec78f0db942ae32186411fba363a854c09f20d240a2853c77f0dad4296364868b8efe1a2a850c6430c820fb485050a380a6027c8358116a1433f746bf509f8f2e1bf284ec0a30359426e1d78070a13304dc6e850978c8a0c8284ac2610641421632186412109424e8028632a12306040c38d4a9fa300fc7e84ae78c822bac57385a515c1401e80386328d2b1e4434a508f8c82190c7ee46858d0a1e54330508d9f061d3a83ed0771bb140de2f290370e9d1b5603b8055037a41f410e86d521171e4436f50898aae32a2834d0690dad023e03d8047011d421e02a907c811f030c047508581020f42841c17f02e2027c04590818d3a1e3c3494a218b46288283cc3f120f141fe350809e8da71b4c83ec1bd03ed41ee11a8092a0f301ec321864107a105b603e816ca0ef0ffc321907588ce13c2839c05900020442838c08120df0fc4056506d8efe1ac2835c6b120d31dfc3504d4d80ea01dc6a6506780f6024a812c07b204941963c786aea04f027c8138686a0c71d9c3605061875a0dc282fc25b0c8a09d4190505d87c602b282dc07b0121410682086d2a0b3061c088505784ca0b5a82ac78f0da5414e3c886bca0a31e4434f504f8c8a413612d83310641412e32286410f9208643db5049808e023a823c0db0241411635987670db1410e08880590d5e41063c78686a07f1b1c81ec7910d5140ee1d88070a0730fcc05650378f2e1dda81ac6450c8240be03f902ea06701ec01e8092a0631e643afc7930ebd19e636d809f0cf21a920b6c6450c8605b2817c261045d40b6322864302d701f40b5502b80fa05b2814c1bd03e905b6071816ca04f1e3c34e5025808a023a811c6430c820fac810cfdd1bad407e05183248ee31e742e8867f8cfe1dc280ec60b0cbe3e14318501b8bee17bc1028556a03307ac613501780fa05b280ac3ff09e13e263058f88a0270d0c3238fa1071e1bee1ff85068d071a0c37d5003a0061e52808c06b02a5403e08e82d6a01b182c3304fef9fde1bf2805c28d201318d4803c2ab200b1e0c376c7930dd9400630390008cfb1e1433e87150651400e34287810c69400614982b88ccf188c31dc6030cce18ea7ffc60b0c693ff60e080249ff71a143884ff98c2e19827fbc32b058e1c4437ac7970de93fd60cd832a9fe71e543cb86ea9fe30a2c15546b9821e0b1a340c6810d713fbe3cb87809fdb180c31c4feb8cfa1be416347398f2e1ce2377c64505de0bc4150822c850b1e1c3774273850a09cc0564fe9803e00842964fe784c208aa7f2c25f045910be32e85cf0f2a1e5c3b54425884a02942174fe38c2e0c341624fe1802600841b74fdf85de3f6c03f81bf04c208b27d5c34b1f553f7604083f906960f4a613c60705fa0ada60ecc1d183f307c2ac85651851307e616855b184d30766108c1f0abe307231fc6650c7d0bce32282fb05e53f6e32282f29fb30ffc23384e89faf0bfc32c4fd5814a06ba7e9c38f0c4a0e327e8c0c5029201c27e7c7670d653f3617c8295056d070e0548024838307040e186009f9718941fc838e9f930fe41c64fc7818a051c0d64fc58bb63f0e12e8fc1880602b27dfc5f10bf611aa7dec6670c7d3eee30f863c9f7303140a381ae8e871e3c3a14fb782863ed606d81029f67180c31f4b438c8219145a14fb1866a3ebe065828683bf03f40ef80249f5b09742e34fab81020fe41e64fa98c8e143a7d3c5050cb13e9628086589a1334042548d089f47181c0f585469f2f02041a28f969f430fcc1d68f9f86860e3a7cec50307ea13b27cdc3f307620e3a7ccc0c9076601c27cbc3f107993e561f983b107193e4e0e2822a9f2318cc29a8f8f8f061d463c987509f1b17fc2f9820505ad3e2e20b841f01593e263198f878cbe3e163c08f838f2e1e527c0c60f08fe18d27bfc6110c693df631a85df05513dee148830705c53de60e2825f0415103e205840f1831) (q (ReplayFast.packedGroup 6 0x360e0c483e31b0a362432d84dd09ee360a88cc6410c863f7434f87910e5210141dc86470c9244246e691190cb632c45e28381195a16842ed8cb2a23306241f180ab01520ee403a91189b9b1a7c3c8872907c6029405483b900ea40841e083d507b2373469380490121446688c8dd3078e365226fc65b09bd442634e878f0d0e428a7d4c4050c8e14341dc86430c8a379c6b48d7509f6442268bcd1d047e36321dcd13b07723ea405780b7016202e48a68d1704b6413c03d8d63216b0fd40564fa9a2ae4544321913b227e13b41dc80570c8a09648a590b5064a0b347d480cf1a8a054c84c87a902b61e9285ad13f22ae09648789085077242d48aa515f8d8a06928adc0d9222d455e8ab8643227644fc27885f90bde191412d832508ce0b5a8abd1570b3e0ee4321864122b645767ee90b4a2af4544321913b227e13b41dc8db70c8e190412e914b0b8a17542875151a27e44ec32184ed22a21014323825922ae44fc8a891411b6e0fa48aacdc522a94546202913b227e45446db83e922b2456e8839154a2b3190c276864722af413c2875155a276190c89f84f108b20ee403a805122a741dc69f8dbd01b2061c09b906b813e41ac0895151a27e0ee489d914f880a190c27684f10c8e190412e8fdd228a1724287807b0706413c68e8dc11b720f641d4881aa29b190c6dd8f9d1abd42460ab864502fe42446af82cd0649452e3218f9d209e36ea8a3c6430c820f4e04083d2a27f0ffc89d43b9a276190c2fc85ef0c82191418283b9015e02dc05880b91ba20b7c68b807b07fe4264842913f1f3a35846ab9077228e0b6c69a8d6922930b0c2b98a8ea27f0c1426685f90bde19043228dcf20fa450c6c082db0586451c54785731bb5426612c80ac9a2f190c6908f9d1a2d37463218b431f3a356411f8d169687348411f8d9087a3366411f8d26877344ec321864107a20ee2587c39d08210ee65a182df031244ec03a80510c8642641f184f108b20ee483b8d411ba2036409b81130d621dfc35f815f161e45046eb83e91b9e3e746b081711a3e01ec12c9144961f3504126913f1afd0ee65a1909905be190432283b9077a2c3a8a3c25d2289429685281a4a1332d0c1268189227601d40288643013e1a843bf86b1094e41dc1ff8d4109e2036422c9099022544f632183ff09e21164028913d01b2044c09b8de2a28741f46a1513da0ee3522898c18900ea44f2892c0510c8244c2851c051000a0172049c0931a4d2d0e89d86430c822d0c1e8c08107f60f425a1d13b22862d0c892807f04ae45125a1cb4304aa062489d807500a2190c04f86a10efe1ac485190dd20ee0ffc69c84f101b2116408981371b25428e5a1825500ea0624028809f0d421dfc358913b0c8634dc253907707fe428c6a04d3780a2190c83b83ff1a6e13c406c8459022604dc6c151458c86191c1ff84ed015a033c065850ea21f095403a81890c8635dc83b83ff214634e26b2c3f509e12d0e89d9143060a190c2fc85ef0c8219146cc8dd700fe35946c4914507ca0ef483b8ddb05b635247ce8b4301b20b0c6b48a8f02b6443a8a2cd9900fe35946c48305220e062403a864320ee0ffc6a490a389e203641618459214535d6350877f0dae1a743c786871b3201fc6b28d89060a441c02886410c8a35d412b81b921e608cc0fa812b003e0b0416181211a91450e201912d2283099c878513f8586410a896c643080613c422c84ed031201d4323864104ba17142ea90770a1e032c056807f1b1e35dc8968d3904a20f9489ec0d90586428a89dc6430c823f7489a423f84ae08fa89cc21f0012057a87ec08107e2033c0564b359b9e191c322850d1ac213ec59a4d6f80a21904322807f1aca08cc6bf8023036e06fc1298d6f013e00b434e86790f1e152487e51378d161b8289ac4a1094e374a88cc0510c8219146b282331b0a06fc12891191ae544ce27d8800a153376403a83e52266365412590a8a2671904322807f04ea08ba898c5c9225f152433c5119813e00b488c512d8baa3642895cd3f1a8205941e350ef8cb643ba894cd4709523502893cde709524082839cd4907da35026e2d073049a093c8788dc4a0e743746c690f120e5449685583ed1b31447e839911ea043190c3209020a247190c3208dbf1fba12a46dc5121a15612a46ca511f9b1a093c6e2511d8cb60c4a88dc09f22331a743c7868700b9445e028813302250f1e2b983c6a22b190c32d84a913b141ce1269072a2271a2c39851118ae64442878c64121e1059612682df001600340b283bf043d44462538b2aa21f04cc865510d82660442885c69d013d442616f8b28a20f441c12982551af9441e6c482511b8944167ee8dd2a1fb1a1c87e51038c86191432d82df09422cba880c573165519e633c81f6a1d743ac04f50ff8ae6363287ec38f072e01723bcc7930ef21792876c6430c8a43b4183830d165d2de6321864515322de41878af4a1e7014487950fb85be0c4287cc343071943de05b90f580a20182879c02d00b135d66cc90d91ae943c62aa85c8a1df15cc6e9507384aa3662834c4fb0829410e02890690e921b6c0fa80090006410a834c0510d1e1ad4839502387de408a0fcd06903f143b6321864515a60c2454350eb8d461c263b38708a1d3096c19250e781b2061c03b82df0586057c08890e5a0da1afa372c7490dc9) (ReplayFast.packedGroup 6 0xf5c6dc41f980064374200911f00ea014404f86a30ece1d1c20283b90c86191c32486410c8a37340fc827305be2cac59785a30bb62cb2139c3ff1b2907e686e86430c8a196c59784dd05be13dc6c940878312062c6df40038bf217bc322800304b60c9416b81f904e61abc83b80868d5f096c6db902307da41f487e90771ba509ce1f1840522b22bfa0fcc00307721abc0fc82731b6e096c32186411b4e3f740678da3015a01fc42685731b1509ce0db8da683f31abc322800304b60c8482783b90c86191c320840522b214340fc8d571b0a13ec6518c9f109609cc2e28ca10b4636da0fcd04f034a191412d83210c8207e436fcdb705021712357c6af07e6369a357c0a90006096c82786af228a0692357c003080236dc0548d7b04b645140fcc3c5080a096c32283250582413c323850d03f236ba1e2d04f1ab907e603a805104a60ee4321864109f6328c64f85a903f2027a0d2c18b02fe359a002c24b2051000e3218641000600146dd81a507c606dc8ae41a5800600146dd807500a2190c0d28dbf229a0fd40bf81b709e2441c22c809f0d4241dc3bf8d3f0d62456a0d2c003000a36ec06783b900ea01443218641031606940db91071b6e027c34f87910d7a1ca47ee8db90d3a02b412b8d8d0ae60f1c1e2800b0992058234ec6430c8201fc87f884c836f190412e879e834b000c002816587e636ea002c0030772190c2fc85ef0c82062400283e302ca13b46c184f31fba41dc16d907321da069485082c315a616ac56741a580ae190c6ed913d1bc63e743578cf11ad21e3c8af41658c86190404390231bce0fb4882408787c6190c320825d0b8a3f742ea8dd907d6373a002c189077201d402880051b06441c04f86a10efe1ac469b800500060ffc0c4807500a20ee46c19107013e1a743c786c50c8613b427984f108b2133402b85f90bde44c48a18f9d20ee0b6c69a8d4521da0692002c18900060ee403a86430c8a00140db80871b0a36046c4865b019e2cbc42980ad05be1c2a043c18900ea01440018005036e441c04f86a30ece1d1c1dc86430c8219147ee808702ca0b7c59590ef165d059632086431fba062403a84df02ca42ac12b8d6e89bf37646ca80cf1b2d05960c483b90c86196c26f885309ba059405682570772190c2f786471b263fb423b8cb482cb033c0658b431ac605c488a4087831201d4028809f0d3e1e4439486df0d7a0ee432186451bb635d481080cf05be06f40b283c10ffe058c10d8087046a025469341b78c8209742e285d504fa36046c88251037a4492002c18900060ee403a80510c86190432280a901561004883809f0d3a1e3c34986870d9a0fcc6ec8ddb0cb62cbc16f8d9116864364119822f005235c400a801f036e08d487981d3011204ac15280f1020234c2001c003000a41a41f183e907ca453c8105069800a000c03a80510c860ffc278914f08b2441c8a94ddd8f221ca2002c003077200141f483e51b064082002c189000610141dc807500a2190c3238641000a13c427684591b06441c04f869f0d421e443bf86bd0dbe1ca4358913d1a6e3f7483b91312256143c88780cb1b2f01fc12b80ac9b07190c320864504ba3f748a2912d1a4b0b7c3ff400587fe000e1dc807500a2190c3208d8315fe00146df8d7d03163f746dc8003220e36dc04f869d0d3e1e3c3c886870e52446419d800d21460e5c69240038c8209742e285c904fa15246e08d8d0752092c0014aff8c8619041f383e5220900160c48d83077201d402886430c8a0014883809f0d461d9c3a38aff1b0a362432d8b2f10a6137416f84fb1aee355c12b8b23819602b257fc6410c863f7403a818900a2027c34f87910e520ee43228aff074e365c6ee82df165e2c8c6f14ddd8d461d9c3a3869f0f221ca40c483b900ea44ec6ba4d97872e01d40c4805106760034692d12f071d2bfe32086431fba1a7c3c88729077201d4322910915fe0b7c5978db716470f1c89f4aff8c82190c7ee86a30ece1d1c34f87910e5206241dc80751aea377432d84dd09ee364c12b8d6f04fa0f042068cb2800b06241dc807500a2190c320864504ba17142e48fdd0b96152413e80051a4a36146c38d770752093416f809f165e2bfc34e83830f1e2c8c39684d5082934960c483b900ea0144321864504a2027c34f87910e52000c1d48dd51b2e0f041ec82df1a4a1ffc06080ac8007014404f869d0f1e1a1c02e80030cf100160c4807500a200148a88d851b0e0ea46bb9069049a027a13ec6410c8a01fc117827d015941a6028869d0f1e1a1c396805b082a41a409584f31aae455606581aea2a300340c4807500a2094433c4d83877201d402886430c8202a405583e31b0636fc0c58fdd080236e48838db7013e1a7434f878f0f221a4c3949119000a45446c683d78ae60f5c1e251518c82191411f822f1a3a08d41ec808ca2330f1c1e08d8d07b208fc68e4d8387c60ee403a80510c86190432281890802441c04f869f0d461e443b387290e8e3f7488c8dcd1b0644ec16f83c7165e44fe32d8dd2a277190c6ee865b09ba10246074ddd9ba636541e0823f07b2348a6c1c051077210041f180750312441c04f8dcd0d461d9c3a38d8322320e9c1cb86a10efe1b5c19d800d1bba11641c8854903ed37760c483e309be37726e6c69f0f221b7c35e818900ea40846ba81651b99))) (q (q (ReplayFast.packedGroup 6 0x3612042c2df0c86190432287e10fc62a1c54783bd09520f142b983bf01b236246f383ff037a13c422c9131022e1acc3b386750dc6003c10d8027010a08d4049469f800619043228cf519da4524687469d84e642ec2fc85ef0cf20b6c1dc80030c8633dc6c68d771a72366402a80d905861a741ff84f108b2045c35987670db2084c6b581b903e91a763218d952242196c5694273a17606dc12e86790c86191c320869d08021724139914509da13c403d83830a1e064c34f8db9229a370468e8dbd07b20e9440d469f8c86190432282df0ffe201c3fd83bb1b4509ce0db825d0bf217bc16d864304e6031c056807b0d3e36e48918dbb0d5e347234fc6430c82191416f87e30ffe201c3fd912907760b0c6bf42738bf217bc16d80030c86191467a8ced19fa3424139469d84ba17e42f782db0006190c3208cf71b1a363c6bb8d39018e0b0c20080ad0fe21fa41dd87e68cf3362c33c90bb0eea1a7c57f8d8b0cf242ec34f90770eea031c3218641165a36e46af91231b6e1a742b980ad0e5227540b88d1c965b41dc85d8b2d166a440c3854b3585be190c320864522212cb616f9077018e190c3228d69224e1ffc056872912ea05c46934aff95fe3f1a594c02106e92bfe0a380c70bf217bc169812100322bd613780ac8f3f09c4056469f8cf2362c32387750d3e0ffc1f985071f711a7e6c5867920ee0fcc34f8db91ba6375c16f865b16691a7e323850d0f3e36fc253869e8f3f190c32084a919e21e7c6af8db709f615cc64f479f8c86191416f8aff165213ec6b447758006190c320864519fa340468782df0ae62cac83b8d088cf3362c001864104ba19e406584010b9202b483b80110eea1e7c67747758196051c3ba838300e11e7e00186430c8a34246928cfc8eeb051c2fc85ef05a6049a33cd0bb036e09746c583b91a9a190420085c920ee15243ba8d851ba6359c6ec8055037a0f9405d86788eeb06dc32390770a1a097400186450eea342489184a9018e0b7c6e78d61226602b23bac1b70c8e41dc286825d0006190c3ba82df19fa36ec6af80c709f6212c0564775836e097400186430c8a1ffc59480ad018e341c27b8d048e53031c135903287730ee4126824b1af90ee61dc8d8c8d5b0b0489a879e8d43430c2e144df8ece1ab20b6c18d02da41dc69943c5878a35221ebc27701590f162b98d38877309446bb4003800642ea0b6c18d0322351c0b68d5280070ee400180b707890ee61dc8003016202e468f83d709be096435083f30e51137e26f83b9000602c405c8d1f07ae02bc32185f70bde19043508d1d1b6e01ec83c8db90ae632c41f980ad04e232bc2d290888d43137c10b83b9000602c405c8d1f07ae02dc32186410c8a0b7c5958fdd0d422bfc2b9869f1f3a3582350c643000602bc32283b909be0b7c3ff80b70172347c05883d707e602b4138826f165a2bd42e987750e321c5c19644df8772000c05880b91a3e0f5c05b8dd11a2e137c86e82591b2a0fcc69844df800602c405b80b91ba2347c1e883b9015e190c2fb85ef0c822d0c26f865b1962214c05682710d412d0e1dc8003016202e468f83f307af190c32086451b76376c5a182df15fe2cac6ec85731b9e0fec1eb4d1f9a3e06de1fb81b69a3f000c05c80b1015e348412e807b195710040564b79835a142a3cfd0ed16f11c2e321864122091ac62fb85ef0aad1a8665985a10aae32b2139c2df05862a1a0fcc6430c8232cc65785a91955000e1dc86430c82000c12c81f907c609cc8788db707da0f5c06780ad10a616ac42643d7a10a373a139c3e307d20f948a0902083f3000c12c81f904e60624848904f2296021a139c1f90006096486e83b900ea014432186410c8a09cc8278321064a0c9c16082cd07ae43c46db879f049e027c350877f0d621c2c06790fd015a01ec42685730f8235840b88d1e8f3f36446ac8d39019e04cc06c80ad219601ec0b88d1887af01d402883d70f3e093c04f86a10efe1ac41f9870b80a2358c8868d4284e707e4001825921ba0ee403a805119e243c46e2809f0d421dfc35887290e1609cc69847299b7636dc06790fd0e5202b2139c6430c8a09ca698c6431b3236346c8865b019e214c0564cf187fe10041eb879f02ca1a7c57fc6430c8a0b7c32d8b2e8f3f10041f98dda87af0fcc6c8427385be2cbc3ff865b015a033c6ed41f98006096432181f904e606240c39091209e021c83a8d3e84e709cc00182590c8a0c9416682c1209e07e486e83d7228236da139c1f9000609641dc807500a2190c3208dc5013e1a843bf86b104e645043858db71b7e3f748a287298d3a36e2385c25921ba0ee432186450d3e13c438582df0ffe4512385c45900a2119c69c8d9301b204dc089469f8c8619043228d951bce3f7416f91011ba509ce03a805103f2000c12c8dc5013e1a7c3c8872921ba0ee432186410f3e1c2c139479f83f24504001470b83f2000c12c90dd0772055c32186450e16032c05687ff10a6196c6aa470b8d461d9c3a384cd000643741dc86430c8a3ea432d8b2f09ba0b7c27d8d588d5f0f6441441f98006096486e864503f20c14827832521220b0416684011b6e0f5e03a80511b16093c04f86a10efe1ac469e8111026635720fcc1f907fe021a0fcc00321ba100488f83b900ea01443218641013e1a7c3c8872903f209ce6c68db71fba) (ReplayFast.packedGroup 6 0x3a5c0988f48959b0fcc1ca4a999e9a152c3d88f4e92c3007c07282b903e11c2e00290450e15206e1a183728ff7011404b43bf80b21a1c34683b90d960efc0b047e7837600b410e913700b11a6601981bb01121a6410e47e181f611bc08947d186920d1c30047b184d20c8a3cbc6f50dd51e4e3318fb28f231b4437042d982ea0b62048c04701211e3e02280908e0b087c84587048f0f048c3bfc62905a50b6606a83ba85a30b442fa82d886270644189477d8c2234aa3bdc0b321051dde01f81068ee73f2c23541df81fe077a1ddc24d07751da605c8b0e878f01e41e3476784a244c23b2c07321ad1d8e3228fde8ebb060488b46d584961b5202ec05100b90166028805880bf014402f405b80a2016a0afc07502bd07d602a81f4843b01dc10e416180ea0582044c07301110f0e03c83c282c701d40b1411380a6044a08ac05302290f0603c83c0811701cc045421f80ee087a31cc6030c711be63c386f88ea71e1c3a946e78f261b9a339c77f0ce51d6e3bf875a8da31dfc36846ab8efe1aaa3acc78f221519c63c786708e4f1e3c3b247198f1e1c9a38bc7190e2d1bce38c86f286831dcc1a047558ee61d8a3a5c7730eb11d263b987548cf71e5c33d470f8e1e1da23a3c70f0e951cfe387873e8e671c3c39947258e1e1c923a0c7490eb910fe3b3843e8e7b1d9c3a347358ece1cf2365c7670d951c7e3c8871e8d9f1e4436745e58efa179238dc77b0bc919ee3bb85e489971d04265443f8e6a10fa1a0c71b0681003e33d800e8cef19dc00746758cea003a339c673001d19c6338800e8eeb0b7c0c4824d0621001602a80048e17036402990588dbf01fc7f246db80fe3f9a31fc6030c7d1b663018fba8daf180c7de43cd81020f3204bc07b012d150630285408577181c15d42bd8c0e0af21e7c081079d16263208588846701fc119422b80fe08aa116c07f045908be03f822e8da701fc7c9423180fe08c2177c64505dd12c632184b08b1b19042c644b38c8612ca25ac643096912be32184ae812b01ec04a453f8c0a14fa2a3c6050a8d150e30285428a8b18142a2458b8c82162a2c7c6410b1d161e32085868573181c15c42bf8c0e0afa15bc607056d18f6301863c85eb191417a42f18c8a0bc2176c64505d905a603e816882cf01f40b3409f876e027a360c6071f991af61a58fc88007000c68046bb800633f235ac0031a191ace09f81a28d6337b40ba8de88d5f050c82346ad8a520092351c04520b51a86090801301211a7e0a381208c73188431c469d81a2036c1dd86798cf205c40b78e1c8cf338bc0ba8e648bdf3b4c0b78e74877701dc0c482df0776057a26bc0770d961b1c3b387910dc61af489c43d1807a416a088c18900aa0b0c08843c5807a02f482d409180f602fc04843bf896e068a1dec07b20f5018602a8061072a1a1c2a4878f0da5018602c8061005e0e5c87c8f5e8627136426b90eb06250eee13d821e84fb13b42778441096909ee86486c083f3094402a818921f640a436b877f0e0d06960db81a509662a645698309150e0bc417a86570bfa16320dbc1171e1d06962598ace822f0b0c74b409f847e096c3228325047e096c3228321013e09d481a409f83f608fc2f785f905ae045c04f90772176191412d832104b6190c2fb85ef0c820a04109827d0aae36dc0d284a9196207e42d28ca8834b36146ca8d231ae6379412582370a961b5208bc0c72066417c11f409f8bde17e416b9077217608fc827864504b60c8432081170152027c6ac85730dbd027e3218645013e12a43e087ff02e2346410c82750fa1027e05486411b2a027c13d8d22822f08fc82781fb018e096c05681171ab215cc2008db6822f08fc322825b0bde0c8416086430bee0694140827d0aae36dc0fc85a3022d069612d904f034a191419084a91b0a027c6918055036e02cc854427b8b8a05c413d904b0f610ee63c786ba813f027c6ca423fa05a08fa13ec6410d4108fe042821103f5086e011837483f7000c67d41f7a0a2087a0b2c0431f31045e2d08cac813f15cc6f3409380aa07da046c6a3013d021e02a90e6810b353c08b808500fe095c00186470c92021c67e8db7018e02b48a282730d62448c0b285db1b8217340fc408780ea045c32280850c8201fc12b822f046a08fc86c82170bf217bc323864903124514139808703f60b6c35885db011a37546bf8dd71b9e1c2c2e6854b0cb63382046c6470c92176c046827d0436024c16181f91b0217346c3421b84362b9c2d485a115dd09f66c482c30c86376c1e8912707b22aaa043c003010e3402139c0cf207107ee042807f0c8a190412b8233228a007c11f864b0bf217bc32382d3024205140a383391a221ab40fd40878006343c1f68cf500aa021a10dc6430c822b3457083bb155d07ee322896f12be0c244b0416d819e42d208bc0850802190412b827d0b89023632186452252350c68983d91616303c1878aaa810f000c67a8d0519e633ac128803307b202d4840808c810b0214043816d1aa1021e0c48187010e41dc69f40859a9a19e413990bb0d3a36742fc85ef05b60ee432186410c8a0b7c0428d7f1a82375c02a81bd01b20b0c5498a8f0cb616a46e981fb07fe13c436d84590e921ad408b408585be17e42f782db0772190c32086450d3e031c04284a716560f142b982c31b11024e25491290586)) (q (ReplayFast.packedGroup 6 0x2cd434686cb0d121a5471c8ed3005205c468742d982b209ee12d824b06622cb43438b3482b30564125827b0d0e06f436e821d046a3b4c3fd83bf1ce909ee8798059004e030469a8ef083ef412477841598662030413d40619d62002478780610182032c0ac8f3082bb4354045415983ee092c0de82df087a087a0a3c2d91c7101860048f0f049606f403b805506260434030818903ee051c722802900b21a1c34490550dba1a5481e8005210e087c160861b05c205640ae86af011619c473e851901f610d41a04147831207dc12581bd00ee01540a38d4b1cfa035401580590d0e1a2482a86dd0ce240f40029087043e146430d82e102b203ec21a85e50d060b1a030cf0f00120c4c12581bd00ee0154030843d043e0b7c1708e450052016434386890d1a41543ac8695207a1b2c002908707c60b0430d83571cfa1abc76f81710116068c27984071eca10ac2ea8f6b0a963da21abc3b906ad10f6125807700aa1b84845868b214e438402c90f5210e0f8c0178029072e15247cf8e4a80c33c3c0048313087a092c0a380611dbe0efc8128e7c877f0354015816f077d018603d824b037a01dc02a8d4b1cfa035401580590d0e1d6433883e3067602b412e80611ed6119c1f78f66887b092c0de807700aa0b7c10f86e12116412434590a721c243cc02c90f5210e0f8c01783970a923e7c781435781aa05d43388161011603ec28c843d06830d5c1a044d7837a07e41608e390d5e0b6616c8e748627092c0de83131d3a0b7c10f86e10d1643cc02c8e910052135a189c24b0626410c1618f3089af41247104147846a09043f38efc80133c3c0048eb1028e031c6ff4147828e37fa13dc25b04f601ec12d905c828f135c0a3824b0d3a176234fc51d0a7d1a760b88ed2828f0cc47e3833104961a4c34c8087028d1a4e0ba81ad029239d226bc3c51c7109ee12581bd00ee015483f86a5214e1b9458740878662096c12581bd030e036413d82dd063a0b04385408580ee01ec68a80ad046a0f8c85640099e1e092c0de807700aa021406380c10196033c6f98e0d1bee37a40fb8e1105be05c426b827b043e00240d1800121161a4c8708407011502167588f0f049606f4042808703ee044434e8e0d1bee0b7c1dd800909ae00043498d0e8d3b092c2ecc69904263bc20a3c2131d210446041824b037a05c433c8df71dbe00fc16f821f0dc241b436881111d1e1a740a2821302023b2c1528033046e074a043c24b037a13442ec8e0d05be0b64043821f1bda37c437081470d5d1766798824b037a0b7c1dd821f01a21b8485381631a461a7a268c083049606f40ba826d1c1a1ac416f821f0dc21b8c836870902221dd46f88143035909b6798824b037a0b7c10f86e10dc6429c38481631f8e1dd473a4163836e0012042cf0f049606f403b805504da02140fb85d91c1a37dc16f808709ae087c6f881a30dc6422c279906321c2058c24e84d11fb2384a2ecce391e1e07dc798803d049606f403b805505be0eec043821f01a20354370908b214e438474b8e75028a01c400282c1024a0ec423387a8810b09b4787824b037a021470682df0776021c10f80d51be21b8c6f681430e121dd40d64147a14e348a042c147010a3c3a1e8cf31037a0eec06a8e7484db3c3c12581bd00ee0154136872903ee0f447068de905be17621e8c3d11c712a3e1258ef11e9a3cf4298803b0f211ea67a583e71e8d1d9e13a8d148e5309b4787824b037a01dc02a81471c1a37a416f81890bb301ec10f908b20ba43820a3cf0f049606f403b80550bb2391416f8189043e1b84845906d21c204441f18e21028e3f1c05687a9066a0bc22ecc24b037a345411a821d0dc241b413a8fc71e62044474b43138312061c74e426d9e1e02146ff824b037a09b43948e450cf20b7c01f821f0dc241b40888e21028a40ea136c25d049606f402a87291a7e39320fbc18902fe3b7a0d2d06d0221021612e824b037a01dc02a826d0366176428180851c1a385470982df03120fbc0fb408584ba06cc2818085049601dc02a8fc705a21ca47228e511c9e388416f81b7034a0fbc18987668bb3097403b85d91a7e1ca47068d3d1c2917667b28e111c9a176416f8fc70486091416881b705e22a3a136c26d1c7234546ff4d3f80ee39147288d3d85be06241f481f68bb3384468a8e4c8baf17642eb86589a7302c401480589a6f093c83f4775864e1dd416086af036d057e1f4875880130b7c12683b90dba057c004821e9a6b0904833415f85be06240af4a8f8b162a3a699c25b02d91e460dd821d0f220752698c1030216037c15b4cf599ea171a695c5230b19349e2da80ac9a4b036c0944d238582001238dc6950d8d0d061a0871a9a4309a47e04d1f87fe119c1c94d1d8a3a163268cc6ab0d2d345e2c8858c9a2704fc7a44d1187fe0e3234cc2370d311f8634586ab20da1f8402d4d0f811613040d14d0d851a0b8a684c3dd0115341e1f9838c9a0b0aa4680c6ed19fb1c4c1944cfb89fe068a67bc3f3084d33d62e285510b1933ce28181b299e3028c1904cef86860dba676c45301f533ae09d8f48995f044c8728160995303ec64fc4df0ce92d0e1a18394966b01640148e38965b06f482a86dd161f07d410f82c105ba0c7213dc15f04f6087a57fce75027a3d22577d04100092b9e345805c95c310047cf4acf9cea) (ReplayFast.packedGroup 6 0x1f40d586af1002363424187fc9b3b188431d4d999cb605ec7124d9582de05c470d47f782ea38c23f1c7f70fc6029c18e8d8f0fee1f8c053831d00f601f4357880d061a36467578e3502ea39ca6c7c07b1b22363c6c9ce3502e23b426c8c07d1d5e363e183830d1019363673c8eb302ea38f20e3c1c7039218026c5cedd02e23ada6c4c10b07a5361e03c83eb0eb136160dc81d29b0703fc15f4d81826e04526bfcd7f09ee13fc7744d7f9ee213ec7734d7d8c26197a6bbcf41073a3d426bac401072535ce12b823d1ae306fc1154d6f8e261c54376874d1ef935ae020807097b315a42b28bd897a7157c2b1855b17a51e563ca87808a73159429c8d699f1e18ca6b3c37b004914de28a85369ac713146064d618ba219fc3c4473f8cf23dfa24cc4990e7e1a426afc4a9078135762aa820a9ab343540444ced807233b26abc07f04c202b2354c3a108a61aa402d4d5585d20c7a6a9c25b06451aa635480fa9aa3011c82d4d4f81d2405a6a6c0a30645352e029906a9a93013c0124d47837608dc8684d458c42350e3328fec9a83149469fc6270c0134f605280a30b8934d60718128961f0fe45874245848a025a691c2850e29347610c85a31e51344e18a829b05d934460d58afe9a1f144c29a4cf383c60ada085c441096104160858013020933ae2d1865e966b09841914b2d8b221962587c34b071d2bfe287850b1a660ce23b0c53306ef1d4c3b0436d86da005c1bb4acf868a0dba54ccfed0be21502547c6f3055120f614a8fda905718a416a47fb85fa07ac15f47e78cda141a0fbc0cb03ed1ea6334841d0a1d1dd6145830d058d1d9e2fd85410a7e013c1a3836e8e530bf432c471b85260aea385c2fd05711c26314811d05a90bce11282f28e0b133425846e38a3a161a358c629023a11aa356c6570ca2176a352c06f07691a863c186348d331a64155469d8a42147c01246998bbe18d2349c2fb0cb119e6860832a8ce320ac262883c8c3708942c445ef844a0bb22ecc1bf0459154e03c807709cd15463a687608a331d3431a44e78a2a15e226bc07b017e02b2268c0c3087b012482d4435819a33ca203c0851d790f4606690b4877f05ec04443bd8a46161a1ddc4e7088212ba1a0c0e302cd09ee044871b034509b6074829502cd090622084e1095d06f60aa8120836f03740b340eb8686119c68840878b263472042c16702d603ac25740099e3e00240428087016e02c4769812b15fe38e408bcd4b008a090c08b4087810e00240de81b71bfe0214057800902560d020dec08704da021204cd049042902160048085013206f210fc52b0d5906f66898ed282c7008406f80e1072a051e2a885530c01026675880091e1e0264065812b06ae032c13d824b037a058c7984117848234c204cc0cb02560d5c0de8f31028e04ac7988099037a092c16f821f0dc61c240c4832706220b043508116810b021c0428dfe868300fc81d41b79cea33ac76940859d623c3c10981b700123c3c042812b018e00fc0388213018e0ebc1de8a8e836f092c71c8ed31de205c434c40859d62084c063824b0682096c0428679036d021612581bd00aa3b4c0bf8084868317bc1e841a584b60a1a043c0cb1e1e092c0de8009025606940438df3035a0cc4706816385be1c143ba40879e1e092c1098fd102c63a9476380871c4e00cc11b87910a620ebc7614163801204ac0b18f0e836f38e434c8ef082c73f4410980cb010e058c1ab834082c7092c0de82df036e087c19386e11f8e429c0b143418496391477e8f69006608dc3c88531075e3d7a0dbc4d7036e07e20d2cdff1d620024787812b01960d040d28357866206b21a0c7671f8e2b3a13dc12b0359026e1a7834d0c01026606581ac810f031c01f905a80133c7c7588009010e02c471c8009010e02e405b809901361e3c1a0409b8132002404380b71e1e026c76981bd1a9608d410e86e1214e001416086af036e3cc204cc009010e026405c80b704f60d06775825b00f609ca13dc0b91e8e0cc405781b30a0a0254122824304f50b0e3e8836e8133002404380b90132026c7878f471cea035401582c31e610b8619b83350cb10b0e0de805505be087c370868b214e19cc02f908706760e5c2a4811187e60e3a043ceb100123c3c043811084f7368c6d0865882b30914833408782b237fc0438e3901663b4a043c3311f8e0cc40578e390d26021c74b415982b237fa136ced301763d1a0acc09b02b201ec12d8ed3017609cc7a34159866206f468a8235043a1b84853815883ef3f142834159800a421c1608a98822300247878159022209b413d81f7058637a40598df6858700fc0de809b05be0eec10f80d10dc2429c04d80af000a421c16081170a9205147698071024a02ec1bd8f9b1e8d09b60ac8f0f01da09b2088c15901da3c3c13681111c7209ee0048159015e1a8a136c26d1bfd07de72280b31dbd05667878009015e026c0ac83d0834b3cc40de814682b317bc6ff84d102b23f1c193876709ae39120acc1bd02b238e468a8235043a1b8479881a51d2d05667068df105861c2a030c293056d002678f8f0f00120184758815902fe096c12581bd03ee09ec717802900b21a1c82a86dd000a087c16082dd06490b661ff839484f709ec0fbc15903ee05fc12d824b21e61a1c59683311da505660ac82d905c10c4e1f3875885c3)))) (q (q (q (ReplayFast.packedGroup 6 0xc347fc4e2d8186416a0acc0c302b1389614a8e248dc7164c37146d384be1b4a714c40304c602b2713c29b05a5389617c82ec9c4314742c985409a4b049c69281549c3b030c04a4de7809604224d2c4b9098e13144d247f79bce1fdc7514e1b8c32183c30a8ce291d3385425c84c511d1385647684bd10ed15862b385610ad633325edca41174e03dc4cb4bd38ab2159c2b28bda979f2f545e98bce9ab300a46ac446388c6405205ec0bd1a41384e01f80db028a040a49fc939127e0d7c49d4e118a4e0092706c3431a0d37fe19e83d5078136262c28d888dbf071436f4d598162356402c4df780760e6c29883628b870fec25584ec8b83170405585c29be711cc23c847f18a520660d7881903590f4e25883d29be3400c32e4ded861a375a6f4c4ab02d1379e0bd816f1c5137960bd80b30115346635586be8e8f00c40598d188afb15f41e746b789b61d1c35b41f58e6e115a0dcc1b903e9378e10c8f7a9bb7183c31a4dd98496421a6ebc7950f0937562558d129ba7146c2a0477b80ea1dea6e8c6ed055934660bd8d18909f213c31b4dcf8c1619726e6c3092019371637682a89b83144c2994d198116346407d4dbf8b220f3a6dec3631b771c7c3444d05851634126dcc30505b536de70181351bdd36be0968dee9b4f369c09981391cad369e730812f1d15368e14d83209b430c347fc8d9d8652366638b87a09b2b061c0c48ff69b2708cc116829b04a70bec17740938372094c0494ae788222b9c3984d91807a02f40384d8f87ca0f541e083610e421caa6c6c401071d34ae291858e9a270d141e64caf8322095488e4b298286048a588c4ab1f552b36073846502512a3e0c380d902de04b4657489d8cf218da431cb1f098a2c4242ccf8b0a0d215e42b84bb09722fd242bcc47098a302a42ac2f71a252146428885510fe03d44dd485581e203dc4784851913a25540798a5e909f1e0c3a885329097191417b86589067183431848278c52180240cc66d1fad205e56683b4902b0d74409c5150a652046314846a901f110458784ae901b182c31848098a3614fa403c5410a7e013c56747618b4614543b0857490030da41b580248fff01bc0a847f980262ca23fac30d06551fce02480968fd7020403f8d2a8ea71d4c3b7463b8c3e18ea3f4c5150a6a1d5e54787568fcb078c15f47cd8fbe03dc3e647bb8f761f9426488268fcb131c3dd47d780de054a3e7cf830cbd1eee3de84c50f751f262c6858f0b22171a3e0c59f0cbd1ed67308e5902e238623d9c4c9097a20a23d5c7490de11e9e3c186ed216d191e28a85348ae715cc32387a701ee1eaa323c0f301e21f5a2b9c7a50f6603d43de431d8c3a1ae213ec31d014e09f43da8325003204a46ce87cd00f601f43f28eaf0d5e364a18ec7b504fa191c00c8129014e0c742b987cd097a1f8c42847b986021ee22b9c0a9014e0284040807f0c72193c33286630fc613b40d98cf50b1615cc3f487c10f861f3c3e587c909a6168c7b647e982b61fa22b9c08100fe01f47558eb91d763af47508ec109f215cc42a47e990a62044425884f109a168c0cd8ee48f6b191c3f587e9097a1ed23f8c67f0b9d1c0e3aa87028f6b1fd43da47eb80321f8c09447e990a60c3c3f447e580f601f46c847b983c6091a37bc7f10f7109f600c81290fc6191c053827d0fd61f0437b83250fc91e5e30887968fcb006409487e30fd20484400807b0fca1fc40d587ff1cfe05d472347f19b2a398c0ba8e2c8fcb01ec03e8ebb1cb638943ff817b03563a8237bc6470f821fa43088291021a029c03d831d10220c1c3db82c71b2a0b9437f86f68fb33fac3cd47b99b323a82341c683058d1e5e16386350d071a0c3c647298c0e1ca213ec0a7064a006407681290fc6191c086827d0f721fa43f282fd0fb220043cb47b98fe209f4323810d097a03b43f987b905fa1ecc3cb87f5861e1f3a3f9c08100fa0c1c75784a71e6109f63f9864f04f91fce3578339003204a43f187eb0fc91fc625e87b48fd712f425c87bc8fcb1abc3f487eb0f8109f6357801902521f8c13e87e50fd2212c3e0866d0fd7363c40847e58d5e191c05480a7010201fc3f287eb0f8619b433487b919ea1f3c3e583070b163cec2d187c88fd702a4053808100fe01f46c7815b0fd619ac336885719ea21642c5830f0ff221523f5c0a9014e020403f807d102619a440c8cf5102e0c3c2c58ec10b4620523f2c0a9014e020403f807d0f6a1fac0ad866d0cd21f9467a87f50fe6162c18487f10ff3168c760427d80321abc094864704fa130c3da427d89e61f8c03d807d04fa1ffc40087c11d763b840b88e468fc7020403e8407888212d213ec4f3080e09f418787cf02b6201c3fc87e2900f02a4053808100fe01f4335884319ea120c2c58ec91d8a3ab42b98862880f363c203427d84fa056c203c7bd09061f8a13ec4f3010208fc054807d1d763a8427c827d080d200618788528f2f184414882ab0f2e0b1a3ffc8330906212a3fcc80f0906204a3f1c07f00fa3acc79082df1e691ede3088291060e3fda323c7b70fc61fe405480a7010201fc03e864f0c8e19ac3368809101a09f467a88010966162c3ff880709a6168c7ad47f9814e0c9400c812902421f8c6ce880b0022368419c82fd021201ec03e8d8d02aa01bc3fc84870ff9368600c812902421f8c6ce880b00f6) (ReplayFast.packedGroup 6 0x292a888ca2503a22a0a810cff72041443e6cc865ea21b3774397510b8c3e350a6b1c0a509e131066b184b91881358e6b18c48a2130d745ce4685899a1a12883c49111e11b0e06a86c2a20b13045544a318ad228c23abc7570a69440e31286011c231494708510183a214da87fc06f0429417682e80249b731ce47c1843709b2117c330810d1b7143f639d845e9cb7182c72d4519a17214643cd50fb83b607a4012500f8c52403a863c4431a813e6e86384108d4318443504f8f87da0f0247fc4711dc114de7cd844f08a214da3e7c6311f1e191a3b5c48b08e223fa39ec7cf0ed50236046873d09b543d62d18754a1e712fc63650f1a11a191a63cc4d309aa31e23aac75521df14542bb4a218b522882876c28b0fd307443f44d239a460aaa5f7c4c117dd43ae04d8394a1cf167432c4f879f0e18d2872c48f175d437618282171c49436e0f58542a1b3110c30050d7900214fa59acfdb166a0bba86ac36b0a85432e1fd83cea19313045f450c38882417a85ec5a320c542ee0df9076a16b0734858c51b0a8542b62cb8dd2a157165c2a34f658b2e3d92603c01500460dba25bcc07096d34fe302851b1a7d42a65c784c11749428e2668feaa14307b42a35089a112391a848c483090e122c46c508b8c2e197a844c48509122f2a842cc55091a2ec2748c28b0c220b12723c91511c2120447c4bb39766391c7489084a10f0a841764bb3a1122ecc84350899866314c23d8ba4976711c42438bb2a10f2f2c2378c84a10b30f423a8baea107182c308860d15c9420609182d0a0fb0fec83942f180fa01fc178507b892211dc24688d6a0f341e423f8493176541e646c847b11fd0a8615082a3004941de12b822ca0eb07b42a1503f81f640fc0d15073868a0f3a835c60b201141a62d18dce885f182c2d2855f085d419e31382050a36155a3f8cd9d0cbd102e3c4840b0ad61fc2831cd610f09417e2ab8f9388020e326e2c3530a7d334642a83151f2530560e8856517bb182c60a4bd197ba15942b58bd097bb33442b48bdc982b1e144efcf910f0617846e247578bbe1d5a2ccc5990d2526b64ef84c3098226b24efcc150992277a63ac4d318e9417631385270c0141667ed82ef04c208b263ec4d918f941467c78630a09701341b850438a4207742a048098b2e20223d5c6250c0114de3d5853698330a6c18d82ec936330644d884c113c5306626484c31831276e1868f7f0e7e1e0427a8f831ff126a64ed84c1098626a2608cc1120832d64264898498231304261897c93b7304426489daa07740ec60d84c913c940ee2609039898626ca611ccbd0982308a818d031149f293c2648952a0631304261894c9afb16a47af90311af940d625d89a0a0672aa425d8abaa05b19f4319502989762d52811c32305d9310e62184bb17e1408662584bb17f1405625d8beea00b0a6c17a4d05861a34126b4cd691025310625d8bf6896f310425d84b717d931065f584c1188115467af855b0aa1292e52d84bb1495400e2638986949b12e45264ff7897213146074feb8b52184c32e46a185161de43504f49840a3d22526c4c51499301e25c84c5097e301a452c0f311493f9e2648a0a9fcb292c264894e9fbf13144d84fd9898a26b27ebc4c712713f3626284c7129929462628a509f9713145294fc9897e259a7e0c5130c1a42c22a6c5170b5215323d5c7ab05593ef610082d09f77189c16b487381ea21ca7d4c1d11dc33b847bf4f9f897e2dea7cdc6350f061d44376853708aa0ab27ccc4bf12a53e4e36f8e269efb0a0c3cf48158ad220527b8c4c917dd3db626289a89ed706ac2854f6983a23d9e14582a89ecb07346e94f5f8a2e16a42ba4f4f883a176a7a5c2f705360c541774f498c4e389a798cf311e82268426089b89e83130c2648bec9e63131425f84c7134d3c7e4e184c917ed3c0e5aa84c912fd3bf61f885069de316a47624eeb86a614b2774c3f1079d3b9e1a583f9079d3b9655d830d1895272623889c89dc30a2c85e46938c8a1a4a6e8cdd10c693b7e2b285691489266e2b28569133531d626a8c749dbb15942b38bde8e031c0428cc60b0a311cfe186873e9da7008400b81069d97110c0124ec9a1b618d2763c6690a0d3b1630b830d0cbd3b0e3368507080a173a760c3090f0a3fbc6864ebd9ff640143c24ebb86a60d1429f4e519ca21e6a75cc56b0c613ade16a8eb181c605a2757c5650ba13ab61fe85c49d57184c2d2865c9d473a8c6344ea5847a0852751c5a518c13a762d185a918c53a5e07b80f511113a4623b848d174137466e887829d1f111430043778a2a0ddc40a4c7f89b231fa73fc5a9203939f686086329aef35dc7014e758cd21432732c3090cbd3496692815286ef0ddc2bc4e638b42319a72dc7950c691e762d1901c8eab1d543ce865e9ca31d343c2487d8b4a35f2419c0f501ee21f22a8c5511065393e4ce8565133514e61ae85389c9b182c7c8425f83ce15020e2c1c504be08ca725c0dd0211391e240848308da2eea722c47711d538d613185c495cf02e4573427b816609ea4b0c0db12c136261fe8d889b1f0cf46c746b3816e1aca277c3f509dd058e2008162817b01ec05e4d85805a36125ecc55b17b1342605a8d089c63096c59143bf80620efa1e3c3ed078d1d9601487649bff0f946ff4de5806237926aec5591a1d099e1338d5c9c5f)) (q (ReplayFast.packedGroup 6 0x1bf67bd83070df9399e1ad85329cbb36643fa4e2b8a0e03342854e1f9c3e39740b88e669c4738ac0b78e229d3f05d474f47df90ba1f4c0e887dea3d709a42e24db79b6e04fc0998e98999b0fd4666493d897624f28f4c0d90225479e0e3822a9bab0fec6ea4e8983063a228f2c0cf085138361d68e0ca37b00a402d507387e241ca67dc3b7095d0b9614882e4999b0a04214469b8e4a1a6a31ec59b0a7d188e311863c996f02ec67d4b7d81c6048a4f2ccb718ae120c666491787f20d2c1ca419b83362df446981991319066e0cd89e5032e245a0cdc19f0336222283ec353096a12c483e85428593164c8de405580a6015416451e381b6049277ec4e31dfa12ba4efc11d02a51d5e4ef85dd0ead277e4ef8632a3c309fc05651df83261ea210dc04f043607c28eec6210c792a660f591dd056e195c3288a98a3bb17d42fe8fed0c9e150228cc4770a31476e84a802501fa0ae28ecc34306e9475e17c82bc9faf3f5c50551d583d6146c8e9c2b70cae15028e8c59703d6410c7d1854105760d2402680fd0049197630685a90cb90d4e2fd84b1096a0d4c86551cf87f60f328e6c5ff0bea11aa8bac60722e93abe26d816120a61d12687c5a51a1e1d443b685d09abb16946ae87538ea63aba8e5c5230aad472617e8060a11b07ac030487d90fa42346ae511b809e45623ecc6170fb23fe2837c07d019a41ba170c2e10359198e028911a885b18fc7d986630859471e1ea8df6a38b063c22d9156a3870eb4075422f81aa05fc0b041c9845e08ac0e48586a38313e40c286b2a37f038c6f446a980561aa22c2c5851c6946f628e8588a36b46d438951bb8a46186a8dccff31ff546de6cc914ea36b1bfc8d851b381ee3fc28d8c28d05c946be0ab90ae8bdf0bec2f7461b8b2a186a8d6c301200146a609691a8a2e316448b84f41898e3d021dfc0b3077d07862cd81e0a2bb0be48ae4b2981b62ca28d5c6231a851f8609887e09b2b05fc6ca4d118cda34428d4c18122ad469e1ce802f00b5469601f807099e70c0467951a38a7e410c40051a1819201bc214519f809a0dba8cec299057119e633c8632a3370a348ccc0f120112ac64b584c91561465e12e8b229a47348c8a750e3a1c6176a8cac06f023a054283ac29f053a146c1be880120ea42228c9ce791c0604bc74c47958f2a20328c8c07d010212d28c7c11f22a211aa8c6c11f05ad462e8449140a313046416b505f823a1ac42ff882a9b5f146c5b0c627040a417a5abcdaf16ae13145b04d0d84323432414c4b9098a20a2827d04f047d461e168820d0a8246162fe85f105a9460e16b82d523030804190517f890e11c45de517d899a142a453c309114d45ee2cb8dd303da33ba1ddc3bb015942a685484bf098a2e520f0c52103c215028bcc04d020d45de14f901696932d245c650d98536403a728c62921b1386e70d8e50a2eb0a4c6a05131a26211c42438b4ca2e7138408550299dee38fc11b8f229b5f12e48144da79b4e37d46d78deaa2e316cc2c4516f8bbe1982747c6251d1d45b636991669fb701f403f8fdaa2d7165c2a05159810245628b4c30905c9430e2f990c2a2cf44bc35e516584ae08ba413c441104d458e897838ca2c3095c12e8588a2bf095c1154d09806a34220dfc1bf0461457614a82b8a2b7038c0905159868a00926ebc4cd1bad1c3e055822a8e1b16c4387870ca2af034c0895147a28e08fa1a8c3510799454e09182d68d87093416f86c2a2a30ffc1c747758c2e1dd25a4cb49060e2bc28a7c3090655453628e85970dc616340df90e4a2970a4c41347878f0e0b42341c60b0d063ffa550c62721121802548ca911541452612c8556a0f70d0c84a5079a0f641e28a2c2d72287039c30051418c523a3a89fc5410bfa0ada872c58d0b6e08aa84ac29705320092844c29d053e00925d2c3f5084d236646c88d509222e9246cc48b090623627c3c60b1f0d37c63058df095432bec1878aa0a10b42541694e47a112391c8728c5291a32d742608b7c919b23344684bcd8c52111414f8600890312045e69084a27b0474168513b8bfe0b4a240cbe718e612046644bcd890e120c5e648c9860e232289ccaf3061e2a5a548c30d06122a4206fc0df01c2180289bc29f05a5097e28e859504bd44ce184887c947b102451e4e518c1a324a51ec35909023dba47ece511b9d0c5e18b80ac91a323445b648cd947a11c451e848b119923b64768471091623f23ebc11d0fad44b60c9850e992f44cc238848b120930c623f88f6947b2d7c23f88ca91db23b423f8c30891344b451e848908e62eea5b9cc6f125a11cc64b48d196e611cc4684bab8aca2eaa89ac5a317570c347c4488d9756121c245888c9757281c249888e91bb2eac243848b11b92eae5d5849311e923ae243849311d52846508847109162242508ca1108fe223a899cc3908fe23d25dbd133090e11c45db5133975611ec61c5131969611ec5af512f8c4a155a896cc3d11f211f45d74a3d91c211bc4844a37947a12ec51b512b8c16183c64c51298ab6159453e4a239446074453f512786860e42892ca830ace291a891c5150ae944862ae8cde9b7318546dc47298cda16743944aab89721314555511f821e3a625eec1d117b944763138556a23343ec15b5117861a0ca288ac0b700b944262d18d611019298e1af9108949b13145314a4b949a) (ReplayFast.packedGroup 6 0x23262cd81e71ba522f609581051b4d229e45388c9061a0c3c45e4bd984ba1754143431381760c4a5e9c2fd20012f3e5e78bd917a62f8a927c5c10b8e0ff42c651d7852a475a723c02f073a391a926c3f324971eec0564cab84ba32aa924c51d0a89491e0c28d869a53033c694524587f612ac1e64d2984ba34a2921c0b7248304fc02d523f8172198a91ec40107290f0e1f2833d0785471e19e91c6a28703948a1523b80860dba91cc0c701593e5603b824d20fd35261a58f948fa31f446a45091805a391e05c805c992312ac7ee48d988ce34d2246ce4711b24244249848d11dd2d0615b90010096040a572c48b092231323dacc910f6921ee43b84b910f52a7654e8b41060e2b92745cadf17060c1c59d4df59bea2a6c1878af69beb0c341848a8a951b2a7418683091519234e0858faa9193229c46488d2914f229c45d4b499daa37d409b8e8a93fb36dc768498b95222d22499cb6d131603dc51a488f914a23ea445d089105521ae435888b127603d4499488b81e203cc4fe486b911e21ac07b888a822b04cc08a51cb808a042274bc04d0211255e2d991ca915322044de80f512ad229e45388a8914b3a5c452895c95130c241868a88a46f03a40b3523581924692919c531174d3dee5638b21060e2dba503c17104f524de50384c7126d345e5d084c517212f065d484b917812116403836c906b131c2648bf090630eb429f47c3810201fc68b47bf8f7e11c424188448f7f20c423b88348f7b1ef403e847109061efc8b987c29c3f3dfc7f78f7a8f7301ec03f87b88fef1fdc70f4e5d9cba38ba918c0190022040a917c2f71fb534ae040807f1a55343684f8d0c825f04bc7394d23851a348a3e4c0a9014e020403f87c8a45b05c40d1483d80fe01f417c883ca3a717c42fa91d2a457059c25a5229a0a2204a8b8c56922e12c5e12d80ac92eb25d425e84b912e525d64ba84c7162d489e26084c912ed489603f8081010d488e11282fb048e443e060905a851f0c24887914e81df0a3c07782aaa36b0c248da914ea43b1934287435f86be204a90dc4e10a0d48468948a750abe29da8d3d0990aad441e1fd84030b0d424e30890931ecd17862f082a88187030c864c3f1085140de11288549b97399c4724dc7a06e14ca632c64d1387319405648298992239240fc3a11b951f360c691568f8b02e48d347b390521ecc3de479f93ae12e44e1414d829a36c233cc6110cf105360a6879f0f8a1f34854481b8c9a194c2ed90df19551f3630284870ad2123462647c5829a1f141cf87cc8f8b43240a687c50f9a114c40f8423103520ee46a8a3901e2264240dc64d0ca6141c86f850f09ca2c8a3e6c60506da367a3cfc7c50c061f3441d83a507560e7c40d8dc71c8e108e20d84230f3d371e40d91072421206e3028dc71a06010c40d52118f9a0fcc3cf51078c0a01ac1b68cfe9077180c2288bae8f8b20ec22886050c061f1241dc60508a220ec2b4856b18b520ee30287db974e15945d647c598ba31bc2b38bae829b432430286030c0e05341c1883b0f8a441c90c87db2421486630286030fb9441e1c1883b0f8a180c90b89b098cb139442c47c58c0a31942459107242e1f1448c891d8abe2472883c48b090624442ad890e98cb1814910921717de156c8838c4c97df313c24888f28fb71f6c53c85591505279645181d1123d2446241848b122121064e180f512b51f1691085650ab61f1241dc6070ae51f7662e8c6f0ab231923edc6050c06484407a892d0ab2247a3e2c48b124505368648383029a180c3e287db08a231923edc27108a248823e2c14d0f8a1f6c3ee827124351f76301845113851f6e30286030c0e48623e2c55b0abe1f1405386052442485c5f78c4c8f8b029c302864d0ca6114c24187c50fb632e486f83ad1b3d1f6e302921713d51f163028607243a03dc90b8a76829b43241bf80ed0c0a181c4208383029a1f742ad883b0fb603dc3e247dd8c0e20fc3e380f70fb905361c1837f0c0a02b490782832442120c4f28cb90ab605324f2c6050c06157c2b289e4a44318149108c578abe159462b52218c0a487e62d855b18c505361c1806f06fe19340a680ad10b20a0c65f414d86fe119c591814ca43b1814303848301ee29ca420c6050c06181c420921998ba29e407b89ec90831f34864838324311f3630186070f9a210290cc603015a0a0c90c921b8c06181c90d855918de03dc541521b8c06181c63280f714fd48664f9855913ed432630190c908a230f2864c4510c0a30d42b2856918762e844189217219230ca90bc64d0ca607da90ad1970bb507de20e81f70f51484e2458900a423180c303892501ea29fa907c64d083f107c0d4850ea41b189c16d50f1a1e233aa905c5950a461622904c0dd1bd1481e06f8024a40b06dc25a422d838e08b2901c1d10ead48063b588eea3ff079c2cd8540a3fb03140d7518ba31600928cbc403232d47ee2cb85da86a311041a851f98c86196287ec61521fa198285cc4330c2a42e426a846d21f947de25d89a2a07f034c0c0903ea2e3205424390509d3f0c3c14882e29c47148c8b84c9199223a7c71151f581ba0384258513b8b660ef2648c17b1c452e16648892508e6319257cc5f322752a765c28af9061e2a726dec02f067a0f6c6de91f0a3e708dc1ed8fd6a3e302c402e51ef84c608ca8f6c3f30725))) (q (q (ReplayFast.packedGroup 6 0x130c6644949898213244f044f592b613d44ae4947860e0b9227ac4c3128e13d44a44edf9dbe4492310c2fb1e62188493dc44122e6138493d4f99898e3e62940c4c711e51dce2208772a1af17f414f90d693eb27d42638c6ca4ff1c048d846b787de1ada547cc55151e2af252aca551ffd46be30b830f1cb618d4266878302161bfc8d7527da4fa25cc07a8870a4fb03dc07888c08ee71dcc2574a8f860e0a445478e2ea4f70d042354251861a3402126c251049a3c223b9c44102160d043b951b9a372373293cc16f229d49de1848e5aa4eb059c8b9522d98be3a2e26389ee9beb37d47455221836e45ca8d8c3092361486658c91ef898e25e24cdc99b13d50b8e17282e323d241146ec41c58bfa17d42fc85ff038e07148f785569ff30c3c7fc4acb8c22182c56546ef8ad232e2178c2f10ddd47c60bf922c8a2f184c28b50c1833e430208ac1810229430e2fd90c287870f541e15091875242427b5c66d1ed514ce279853297b3033c5ec51eba44248628dec0b12379471601491f08b0b0ff42c2513b82624712117c16f045d386e3168e1a8d3f164c34f4fdd8b2244ea11fc6410802190c7ee91eb047d1f8606987e0a28b0a7c8a250e58b224392861c447218525860098960a297181c8a548278c86209a70dc60b1c35122647584888ed7120c3b546b78d6e455a05fc0bf087949ce1d68cf69ffb012c7fe522d816648b28f4c18723d1498e03e8f8aa0c30d0c83050c1a29e430493152718b3e419a937c42124db2d0c1da526b840e072a18ec291063935866b08632a2f70814168511f88fe447a404d17b10113aae0ab917294ab43048a74a4d949a295266fc55f0b4a1dc47554cb39966056c4fc4cb5996a056c4fd4cdd99ba337c2d48ce499bb168c2d28cdc99cf338c67485a119cd49a63c381208a9f476c07f90008a2f145c2d4854e87770eec1e480aca4cf30fc245890a974316342c382630b8d1cf639e85ce91d72e8423d88ea9743499c23f848b1741499e46a847111ad499615b85f51fd949262d290628f83164c924469b806a0d8434d808a8bc307443a886ed0bc214d22eec5110bba1f042c444f586123ffc72d878d09ea4992931c4911ffd13f6184860b24c6198472d87a109fa499638b914e951f1f643cc87a10dda1bfc38b8a8f1ff5498e26684f50216055c8da4a8fa29e2a3c8b447a78f4e3ffa8d1d2510aad464e5d3848b11b5359e2b3856517cd32de09d8cb68c3304ec67645e58a2618642f242e181960b82408c811023e359a454c09b0719005600a801f0205227e454919301e603dc44f519391e603c45305141817e025289ec66d109544862d190ee9b7714c402f8dbb06c943561f883cca1430fac27c84da8d5303543544d5f87d6357a82ec1fd201d3b2e0708ecaa02308441684ff3834e40427c6c201063244f2381c4e507e614222bbc5770e060b8a754c29322ea4172203c1b7080d349e3348b2c8337066c0d88ed4999716345e7c3fd1a2515865e7856119ae15a42b18cca99af158466b852f0ac24482686c5651f1132c62ca822505f6091a651c307032e19e2596c64116591a768d190430d3a20048504c7b9ece3fcc7624bc58b6e349a597c2fd057d243628d90d490a70bf48e4804b2001213e14980ff05751fa614987088ea7065c44e41779d5205dc73745338a66183c30686110c16328c63d8ad3195a214c3a9890d023a08147c686b1201e0b4427283892112019471881528ea7498c305860d195a183c63d83830c161fa465385dd178a15a43a9884e94331a043c547e98c161844569860d20ce32b2304c293201d14ce307860d0c22182c2ef860918f62b4c6568853232629c429985b319621fa4302851b215a20240e6804f119207741c48a19004a422408f914105520b5432286eb060a343459752619e723c8c16f8eb48fd3182c5388ca70c161834656860f18f61fa42b492608fd3182c2ef87e904f22862931c60b0916312a3a9c35d189514ce3058cb30b3e182c3068cad0c1e31ec9319265194e17741c18bc518960d743a98532a4cb182c3068cad0c222b4c10288530c1e31ec28d838924ca42240f682150086150a932c60b0c1e31ec3068cad07062f143088ad3201e24342498f54a4c7182c3068cad0c1e31ec2b5926187062f128c9c60b0c1a32b43088ad30526464c9308cb30aca475465352618c16214c3068cad0b7616e490051938c1618346569193196616e42dd885324030a0c05651938c22182c569860d195a183c63d919324022f14305860f18f618341c18caca403182c48684930b3e358431b51938526155480751778602078c03050bf852642fc8e44df3898a2e4a619c4c518112fbe5f780f301ea25625f7c9c101e2299252dcbef136e03c452d4bef81e603d44a844859be612142458491186524464888bee993b02041fd80ac890b37cc6428df3090a30f264cc4cf193131de63b84d5193932866508c791965391617b833888db391448a88f908da242272bc29b22ed37be8c992011cae04f46f75201826e04c46f54e45a402120c7224db78be617fc16a4b499b6e2d2292fc59f05914976710907ca4b70b1c22d8ff88d070c3c148810f08fe1a0a382d0af061e055c3828e5a9d3f086474f52599ffe0c3433e5257860a3e1a905d20b0b3e174292ac595044a1632929c0dd02d149462fe85f105a5) (ReplayFast.packedGroup 6 0x42e2ae85131ccd009e013810b096d056e26089aa80cf3e5c2c340278216116418084f3004e278c6a2806712ce0c1c1048265051e0b1431086ff05ca056c1718451136d0b8e18386210dfe0b9406a86ed1ece00dc148845105c6128472e42e38ca2064c09d850b01f6133435387d920ca46a2162c265058a11444e242c588b20a3c18382ff19f90a3e14784f512b90a3e18384f30c421bfc172815b08a2253a0adc2910c2236540ad816f14b60a3c72e86b70f6d0996328895b04ca31cc07b89fa84cb0b148da8e5d04ca12844eb42c5832618e2104c06713c6259c18382911a8a042c180820912b60aac37586ed213e1c4c17290cf1969082603389e312ce0c1c148810b0ca2351418086570c22082417d82e312a218e40c9914f051e21ec3db8715099a043437c85071f7e0b1420e83831062152c8948a748c73142c2668da08c4319443898799065625dc6e642fb8c220c1c33c863303261e0c3c0850b0dfe3e0c26682e51b9a25740ad8a7085c7278c033896704120c04171856b0abe159452188c914810b8e22c802713c6019c4b3820905f6184418382910ca20c0431084930ad218e43588dcd099a142c0c9914f0f6e1c4c38a86ff0df20b8c16246b194f62324540463985221e643cd86ff0df20b1417182c68c43278c03389670412042c1808a3685f70c042b182791489082618382911a020aaa033c9e30602019c17d810b004e351444588190c4213341048639237225b425e8ad08c73082435880f70c722b140b790cc8c43194428581930c42082431c86b188a2259231cc0f71576056c8da46219a46082217fc2910dda1bfc15582e502b6254a104ca29097a2512033c27910da1884328863912ce278c085830105f60bfc0338209099a1ac48a78193111d1ac638987110dda1bfc7c18dcd12661e7c132c15b114908264b389e300ce1884328863910da03b408e810b0602141c715850b0d623efc0c9844307e6099410484bd114b312407b8a6e84cb194431c879f0ca2141c08e83f30d62110c28581931f7e38ac104c60b232a0444147859f0f7602b4104912e80cf1944310863910da03b4013806713f64654452406785fe0bec310886d01da0c04085816b023a259c4a9815b029e054413291cd00ce3ad24a9cc4b01ee29c2436c10b10da4082452c9c5090e267a436c2ff05f61884180886d111f289c14f826490db259c4f1886d0ca218e4266810b0602064c43d40678c4206a417f82fb09ca194431c86570f7602b413285fd00ce0d0c1bd83890a7e158243dc3091a460cac3888f83201a256a436c2fb0c42047417f91cd04c91886013810b146a18844368889138a122c4fd486d898e254a3d0c8a5111e27140788a688c430c04085802713c6259c51a886d04a218842668309201a1e8438b914f027605f443d486d92ce278c18082ff0216009c51a865110da13344c1486d94ba256c5278899098e21b2527c48b149e253a4adca6f097a256a52ed1b914ba299e47c84c7110d29768dc8d23032e1e7a527c309032e12f453791b7201925464a8895c946b194431c4a2d8042005c0844a27823a053c4ef803f02110996384900f04ca0c824f1c2ff02162d5a4bfcb4f0ad22dd23bec5bf0779009e3be8651004e141c28784e504d625fa033c11d05f609ec033915104124134168497f8352492a13dc0a7211209ea4b3c10b05f625d24afca2712be03dc542488b950e12f44af481995a612f44b7402785f6042c0b580271d65090e2b08f54804f19440138e2b04d649320f2c07509520fac04641d983b207940124027804e090c71e40278a061df427980268fef3f8474b40278256116401387f684f718a482b888a804f0c04095823502363b540b8817f04f6009c01881091cf11fde74c91e920da1b248f88ed48efb18843be86550c96194432b87f70a1e032c40c489592ce49f444a47f785f6042c0b58301020a3e7412187f692cf03c40798a2c92a312f4538477d82160c044a882fb02160bfc180897f10f61df44b38d450f3d25fe4bf89d8930b267c2b489ee930738ac5bc497f897227124bbc19322f9259e4ba860b0c6a1e0c3768ffb24fe49dc2508a5a92a712f4625469986561c4c38a86ed0e9a1a624a8c9510972253a420d035136d1df64c184b912fd188632a864b0ca2195c71588190a1513f64e284c5136513d62638a6884a3094442080f301e2299a128c8f9110e03dc451410b8ca20bec08591730682138412086570a0e142c7df8ee722c241ba085c62105fe0bec180810b2076094426189b1097e25cc27e897e84a3130c4ad84f50906253a085c301149e0bec4bb89530c520bfc310903b0216131c4f1898512ce46bc12884511ff5042e4a9862905fe188417d8625207617c424e845916c6314c6278abd15122a3c266810b23fe055c626855b0ef9254e81d912512a60bfc608495392a60c04818495385f6254c2618a3492a711044a984b1099a29746e68309051a433493b87990f421bb438b82ab065611440b789b894bb0bec4bbd2271619254e0ab9285099a449481d82ff05f60c044a984c3098e132452e897716c529761808a5c92ef43345864953a2d2254c4bb8985219b373486691b0a2d313044be84bf129e28d626084fd12e124ce499830922de45a2499c9331ff628d2942c2fb06824a0e220846aa24b18844d84cc993f6)) (q (ReplayFast.packedGroup 6 0x29b62fb856514da266c5938ce312b12c9e2b2888508fe2c963ed89c0954711fc55148cf919e2dac3edc43301ea183c6ed87830e6e1f6a551caa31bb51f6e3ed8dd094db17dc2b281d91335279e2638a6493c30a6c18a8eb71e95265e4cb85f70aca130c2638c508e77131c61d44d58866135423b862708ba17f492882d7060a043485c445d8c16189c2ab859f08ba1cec6e74967987629b44838967164d265e2fb856513c212fc4e047db8a62115a0d4c11d00de277c0d581a90fb6080416890d921a51f6e3dd86b186fe02b22fbca410bee18b435889968bef17dc4cb856b0fb5265e2af89e70ad6265c2fbc3830bed2b263dd8d0f01360092534d0c3245517de2fb8a4193d6131c62d45f78abe17dc52089e686f31eec0d5826f1f161a9428482d906f22d0a520c62d0d63132460e45f78c4e15ac4d487bb0d6217dc5da8c8d040a32f41be85bd0c162c945e9890119d229aa4aac3151c89236e7c5850e8bef183c35886270ad618b43dd8205197a17dc4aa8b4f132e29a446d8ac9233629041498bd319a611845df4cd38c86430c8ba49558f76189c102837d17a632f4307895519a6131c52f4cd392f232f430784c711e2466c58c497988fe11c447849559376255443f896712f117de358856b135216f43ed89968b7b189c1028d0f03561eec1be85bd00de17ec2fb85e9042a3ff40aa46b18d62334a129c29b04a60b6a669c9cb098e30d2358ccd30d61094e5be82528d6315ac3584d6f8c4e08146878607109e3aa2230c4d9086e0b4c16b8305021a43f2218c627086217fc16d810d08c1348e3138d2299a7081431381d91ade359c52f8b6511e221444dd8c5f032e11fc7c0906b19a61e2c14483050d020b6c08681409adf0764671ccb521a6338a6b3c4c71ed907661be82050c4e1eec03782151a1e43ec0ec8de702aa3ebc691c25b04ba468a687c29f231134065be82da99fb428c2574ce992ce30d25f2c6270a322f942cf8305234516f613782050b7a3122673c10d241933966b7832899c708141688627226e0e0c0914cd38cfa3ffa65ec3151e9132d6360917705f2181c14d86450f76189c10282d712c2026c88c4c7d96fe33ac5c14c53840a189c14990d305a52f4e1498bd317aa036c16b4c498c4e31242ab4c4da12e026c5b04c4987021712618d14522a516f631382050aae09bc2de87bb23c130460fe81db0429213e0f4884e97cb135423b8df097ab43ec8e441df86020a4c8d681df056d29c68ae8295184e076c0f48a710c0e191476587ab2206148c07e8bc68f573b2c3d54bd18886440a5e4c7811f061e0c3af912121ba33aa5e3c29505ee309c0f4876322ba03740814bbb8b3a44f25d1c317210d1f6e26387da825b04b481f4b9b89c24a0a5cbc6690a151c16220870497270edc1204b8f830a0fbc2d6819d097202324b3c48b12cd2de62d1875584321d522eec2170bb926462638e4e8997132c4c84b759efe2a8e3c68717219d22ae551848b11552d3e5eb8d6717c92c362de85bf01592c162de83f90779298e35e83bc838f071c118499594c62652581c4bd17852c060cb832c932b265425d898e87af09ac1eb4af589922e6a4cecb9d09922672565c0a50359291e5238acb07b20f5471b4acb9e7a0f7471c4a479c763d1c1ed8f3e912f291c44b847f14752b265ea88db08fe2ed2452c8a517852aee5cd84c11791290e5218bc69573085402180c700e129a65348b04954f48e410a487394ea21ca547c01505792a2613f8af4950f030404a4991932213245c74a81974612ec5c74a7581ee03cc44b4a71852a33ca52ec4b91be5132e2638a5c810b021425941738522251c18387971b2a0cac06c817302c20ee42654a6f8c0e0a4c45445e58de61792534cb010aca2c0a22ac28d1ad211548034a63899212f45c94a5d898a263a52dcaa71f522822527c767095d29165d78a6317a9290e2608b98858b03f488c4265858a099251bc21724bd28d63348f4e9453081c88e440b88163ae2513c0cf213127ee06d812293c7450c09149d78ab2343a0f7c1ef0b3644fa4cfc2fd12ef19b40d5833892cf03d480545a18abe16824adc49d02c1203e270880e92a707ac71045a18c1a16846b04951839a1b022e7c5870b1a098c8f345758aea173a384c29f0e1125265e88cd31dba33924a2c07d015924ce326850686a30fe41a886bc91c30ebc45cc04319dd229625c8bac914320f4190488f8c1e2b2a242ce51231511b6242846c9117190c30084498892111c012487b8a3a1df45d0461ba4aa0ff430d487990f2061c0c0818d1d4121e643c817f03123a3243cce891d0d04be0978dfa8fcb0c043f2486d8da640bc169483188e230c240cc949135e130c60b47d980fe38a23dbc45b23d10ba617492368f3f31f465e479b89a6133c5de457587aa15d23cccf7f1f0a3b1238ad1511f7d1be601f92068d6f132426289908d632e5c26489968cf3010c1ba4639898a24e2250c4a11e3d188629483cb0b1d15fe5f7888501ee228225ac5fb0afe12d2289c4c917f113d62648be88943131c7ef4479898e21e217fc2ff08f222e423888b088f311cc2458ac885ff22bc55c847f15890bee224810285cb338c674855919b50b8e01580b702720162162c45920f22f2c23c88e0851f33746734265a0f224245dd848f190908262fa85fd0aad07de328865703ed) (ReplayFast.packedGroup 6 0x1c5628f871492073fa406f48d7946a23461418bc481db03b445f48c592f2484c61a48bf9ace22a67b889ba913721fc26388f09133400c5b247f38fe634541da4897898a30aa419c833186e11fc4794833891611c4481479f883a19a435286fb168503b62ad80ed0e7203b42ad878b898e1dae26289aa8e7320d44de470994a613145304699921e120c4784681809a0dd2330c9dd098e313a0adc4c302b517de03787bb232a277c19087e90e12417c1e88e970d4916e63cf8c9a839307242c544d585ea0b5a22fd1790eee0ed222ec5fb095d10de2c885b30bb5108620c8421015910c6169832b863602b217ac2930246036c15c42f1976a11c45d342df883602b2129c4c9097626da116c669225a0caa104c6691c5507d6249848b150107162438a5c83372d2c2b48b6482ef22fc2b488c481db05dc076814187160502078c7f90fa103b60bb862d0502265c078819b038a259c0fa80ed08f6225a0faca31146503b60bb828101e2265c0cd81c512ce376c3c08739124207d430580ed0cd208141168209083614340c98ec8845b182c4b381770c4e255c2cf85bb1f0e0c14184843105be191414d8253241a2df417882f50caa08b216fca2b0ad228ba0cdc0f1132e05dc14082df12ce066c2388958833705dc14080ed132e066c104841b07fe3b1a0cdc17701e2265c14082df1242234422e40f1932e05dc14080f12262066a0fac4cd1be2167c1ff8208833705dc140899701e2066c3b58205086e25fc86181f504121af41ff84ae83eb16e40a0c7bb1ef903c60788177050203b44cb862f040a189c22e830502823674334865f0cc2167c26685570a0e14946834141a2fe1462078c99702ee0a0407682050bee03c40a0859f04120ffc20d8acb1ce905067ff878b0d02182c7c3830503ea117c0a089930ad2272a22fc8d70ad224020fac1770c4e255c0fa8f87060a3ffc3c586810c16117a0fac60b03ea131c5938f6c81e313544c2883301e2065c34c83050c1e376c50c814084130814313901b0412155c2f488a88bef265c0bb82810bed20a6414889908fe2962414c4710916226a29bcfcd1fc9117e153814113763ffc3c087390c1610c43c186ed0c4e2a8c4b9829b04a648346dc893b021a2df44db81d109620aa426685e308bd0a9e414887683eb131c2198fff0f06182c441887f0a2a07d43bc82a70a6d273e933847108fe23ea4cbc99702ed266e61f84c51809265e13887bb13030e049004967947615a45354959947215a452f4921949215a453d40ed81da071481848d18b3e495a0e2ccb518a5066e5b88569169903b607681c516be066c07681c516c608145f24833991a15a45de4519976215a462f44d5924215a4471414181e246640cb81410512339a076c0ed0c5a066c2368fff0f1a1c5c26a8990833703b4316846d033603b607685188ed72d4c2b48b828a3305dc22e830511a2410428c84c3130103b60bb862d01da2ecc07685f7932e1172076c45d060a081403782150506073419487130dda0ab40768958838b05dc14081c489ab0c141944461820a39e20e2c1c51322118465a90d288c307143b58f99054a041473c84bf106507160bb828112ce0b7c3168bb302ee117410281c50ad211844cb8b51169a13545a94461947e292426a8a3a88bb081431387bb05a608242008f7c838b259c16f820508ba07142fb42df840a189c68787bb08c107163168bb302ee189c10289571b52265c16982d11e923cd40e2834124323c8416f8eb2932f36a41028dab0c4e343c3dd8305132e01947088b610aae026c2dd8da292cf259c0bb4997840a08540e68ce49323081431391372101259e1be82050c4e1eec0378d0f042a0a0c87d8de712b306cc0aa45f794f629cc26a8a6a88bb2dec5b884d5170505de2fb81770ab61594631855b0aca1172358c7bb023a3e347f986b091bf12fc65f417782ee17dc2b4856507062eb42b4862d1321233e26388848e7727c42638c6282ef18b40bb85f70aca156c63185bd898a307222ec4c713e107667c583b482ef17dc2b289590e76117410286270bee15942b4862d0f7607640bb85bd169e237c76f847f17a610dc6698bc28b7b11742fb856502ee25643dd8627040a0df45e989e682ef076422e8959040a189c2fb856513ce181c1499177196a0b4c16b8b7d212e048c4f1801f01b6148c36d8177098e2c7a0bbc177098e285410c8c6883b311741028627132e17dc2b4862d1a1e076465e85bd0d7a29a44ca41d9840a189c68787bb03b23b7c230c6070526213c1698e11189911762fb8565132e44ac2b482a5119e32f422e8bb90b7a259a22ec8cf12b217dc2b2912b08ba03c423047db81ba405a230ccbd08fe15943ed900b163d11764cd85f70aca256426388f6886f10dc313846109b217f422e499b919e32f44cb8959040a189c2fb85650ad2343c2de86bd14d22c0a467c5f70aca15a44678bb903b2241c5df856516d6241a467c5f70aca15a44ac899b106217dc4ac85690aca266c89588cf098e23dc0cb8ec89337076457a4959840a189c2fb85650f7629b44e78b25133625641be8bd2964b31442fb8565164a11fc4424b2598a217dc2b28b251109338e10c8f2098a329b44cb85f70ad218b42de8e4e94db17dc2b28a6d139d2efe2458c3a96d744ac61d8b2781ea07d631a8dd120121e0c29885e303e9))))) (q (q (q (ReplayFast.packedGroup 6 0xc7a1bcc0ed099615a41bc8df51e691a4e265856916322dd40cd466196fe18be5ba8b3689833e7c5ba89db16610de6265856b0ad20a044cf8c5b097e32e2155c6070c8a0a54360915d03b607a407e8e110f55024e049851912420aac317848717ae2f848808a088557248474580ed0ad2296a049c09305560d962f1853d23250aae15585e3098203b42f18fff0f021bd41828e5b099a3e1c2cf862508ae3a4414581f30f2e155c0868fbe8127024c2f184cb090e22a2049c12b055615242f1809306ca132a049c0ed0982024c22b436586f20a0438083648bc715a426543798f7609fc1c583168557132c155856906f214f6249848711e10de62b48379098329444ac437981da115c145860b10a24022155c2ab06f2132a235c4c51fad0de607685690ad6121c1cf8abf18b60a040cd836d061a3cba155c4cb0256152407685690ad63ffc3c1878d0dda1c5c1bc84570126445c51940939ffe1e0437a8f830f061bb422c828b1dc20aac2358ec51c5e1dd47f1818f22ae4114049446b9ffe1e0c3768b652366261a22bcabf088b131c4b44379850229dc56d8c5b236627aa1b2c56b0ad203b4316894915b6287474f8b3886370464687820f02a10b7e06f810285b71114330415b89922662076c2df01da056c16d8e2103d60d94532855f063629821b2c0ed05b638840f5815b08ae157c1b28fca86370c6c07641e1a30a460416b415b82b603b4152846b0abe078409582db1c4207341b28e1b106618d43c186ed113e0ab21b2c0ed05b60c6e2c9851d0d3e19043028627040a0d0c8a289c885b711ac2af85e3048b1e2c39c41e185b611ac2b5855f02b60b7c07681e10a3a164c8ff824511e62ea45f884c1189e0de418d42459c4207b42c990430a3a1a7c32086050f76189c102834321122b244458e1483c30b6c235856b0abe056c07687bb0bc6386c63088f318ce2ea4122859b03c247fc34e90d70be2046413a82d516ce0c146ce8cea848b0b6c235855f0bc623cc2b58ba900de319c63085a302b60b7c2e080ed14260d941b58bf10982313c1bc831b0a7a091410a8ef91c821b7c11b8f24863701bc3dd869d0232054c8c3904d06363eba1b2c55f11e615ac5d4806f01da14bc7a28e09005e017c34488170e3e0cec1b242db88d61a4c16d855f0f150b6e0768e2103da164c821851d0d3e19040ad86050f76189c10290670b3e0d0c4e490891542222c56480e705b60c143588f8720411ac623888ed0976239a349c46b0abe178c44b846b0abe178c16f85c102b61a4c23884c5184a168c7ab46938abe13145ff45e381da419c20082df13cd150e12e80ac89db03d42458dd088d70b7c1e7845785be0f4626284c7135d0f3e5fa84c9138109ee32b869c82b70f3c07682df13e20f440ad827b0abe115a1e7c0ed07a2056c33789a484f703b416f827b07a227c431483cf0b8229946388c691d3a0a4c0f591770d8228544368b1f04323c921e7c0ed05be0f440ad84c5097219bc605427b81da0b7c4f883d108d6157c0ad827b079e122c22b43cf84f611ac2af815b01da0f4416f89f1079e115e3378c42879f03b41e882df13e2131425c8c2b01ea182c7ff906b1ba21e0c2f181cd0e6e115c1aa85470a86193c2fd851f079e302213dc0ed05be27c4235855f04f62202235c15b01da09ec16f89f10f7613b40f681dd0e76158c23585f709162eb45fa84bb188e1104270881088d70b7c07689f107a209ec39d860d09da073415285c108d62fbc6e8446b854a11aa276c15b01da0f4413d82df13e21cec2fb84ed09162fd425d8c470cdf3b9c12044ed8c1a18d43c187810ebe3e0c3378c7118d23d7c7f583b7093e13b2337c6350f061cdc07a84c5097240242f1845706aa151c2a1864f0bf6147c1e78c0a8bef233c47b44ed8482311a235c8f7125e24a42d481050afe3a0a0adc2df01da27c4235855f02b511ae16f881887a318a430287bb0c8214742c98e210d3e259c8ff904313ba446c3e883470536173a13dc11d0c5203b430287bb0bee07b40ee866f035201bc8ca81531d9611ac1bf837b211209ec276882707a214ec1da466f81da17dc0ee81ed03d6073408e82df13e218a430287bb0cde2e6c38a86b10a7e1924242829b0d2622942b18a7d18c6338459f84870f4d1ac6809834323151a4e2af856b178119be16f80ed13e219bc2af856b148519be46f8563157517de08e82df01da181431687f7035201bc358821502a619bc1008faf0bee166c34947f7823a03b416f89f10c5218143dd8a190c92195c03087150a861fdc03282c30686422250cc11d01da150416f871513e3181428d9067071208fc1c58bcd1392164c4f3c25d0b8927760f681dd004927263dd89bb9ba6410c0f68024932f3d7c2668cfa879f090477e83ce93270c6416849819ba6193c85883ad0a1d1fde08e87f702a1237e46f8c6292f3438c2018acb0a190b7e07685971e620b7c141841d146a1eec33490df13022f14334897921c526161c080ac92f3100c28345c9897a132460442df81da3cc433487bb05be47ec1418bc501da165c798866905be437c8fd88090ece17241fe897892ff132c2b1883492f3100c257897885bf09c41418f310f760b7a4bcc4cb134a158c62149678c0a190428e8bcc921f27244dc46618c52463a0d9c14f02a201ac0d9415b82b61982440d2811101) (q (ReplayFast.packedGroup 6 0x27d440a879916dd13d6243849311ba23ec46588af0c1613d2253c0931102129c3828809a2122ac2382c093101a1e0c37f91091012131c25c897b0e0a2752404cb1d137e42bc25e815722e63112253c093094e2b1c5758adf06ef2a4c50084b904322b4c5c98376894f024c30886310f061d4437f875f101227d440a8b21142e0a4410c84e705ce0edc25382411895202662f8a1f1676335425c82190522329c75582e68c5f2ddc5ba8b2a87a3024c40687811f06182c6fa83d10f3a18ba31ac09303361bc45638aeb11760d7431a46f18126184431887830f1a0a8c38b83071711115e5588457102a20220cac6ff215e065437882a38dfe1d4440a82a2832b065458c4881890e124c446853d11ba22bc46088fb0432184418790f4906b2aac81942ab907a0aaa394c7290c4e08141be8383106a01bc4278d0f18220094691883d189217ec040922b0f6520d61498627040a0b4c16b82f505fa0be486942bd857a2262358cc6d163a2dd45b442a385460af43584809a17a2b1a394c09306523cc46d98728863b2c7461c830f06391eae47d84c711111e6658089c48e930a5441e837d05890c1e18386f192f6131c58e4635902635a43a4860b0f122b1c24586368653024c2d685d30e0244d427e4307860e0ca21e8cdf518f908b684a88ce812703b42d6822d01261f4215ec5a30f31024e04983d0854731b45908b6f1bc6285a070c8e508fe2fa2049c0930f7622040f5827b0c0a0a8c31a851b106a374c3248657057a1a4c08187ab01c2037483e88ed097a1bc2151c7bb0126220480c81eb04f620242af8245119220d46e98657057a1a4c081870101c20374151907d12ea2dd427e46a58d4a0dec83d88cfa3b6007c88c48b58d4a0dec1ba48b38f7609ee0f5888105760adc07e827a914b33642ad8ce0912f16a43cc45bd8c5a16f2440c5fd052e0a6440090da90db32242ad8c8e858b0be4162915c908306ac69248398a361eec41a90db23aa0da484a47ed83d203fc59743d18a6e0f4431ac8090abe09121e8c7ed01263cc41e880ed101216b42e988390c6a21b4420887708fe0e0c4da484189162102436c4c70992239423f838317d118d630885d31dc218d40e687811ba63e0c3278507099a41a427e4841898a21d241cc0ed0b5a184441b870109ea13f241bc66d21891ac63588b6e906b07b4486483188e2272a404c22d079d20164188c3b0916241a3c5c78b090612444574803934a1bc42648739897a2faa330c0ed15b6156c57143d1845a024c1e7855f0ba614dc1e883830489174e2e98fd9137d174e26384c917e50f4611683cf012613f43f684050b46174c1d6855f01da16b41e884c5135642d433043d187a21ce2378c9a51081174e07685ad045a0f3c2af80930fda101441a83ad07a342c40e68f670de219fc2e943cf87a20f3a3fbc1ab02a91fce0aa80db02a51fbe74a81371bf51fb611687d18fa222a42b283ce8fa30f442b28d668f4f0ed41be837483df0c040f74797951a2a723c5c8b309162af2269cc7709a631fa3baca350802438a3b5cc670916249a39fc1ad0f511cde38092590b590a8e15187368e77319c2418cc08e6f0be40f5905901ba475a0cdc19b15bd1a6657286988e2306dc15c46859ef6131455b8b5d060e2c4a289cad5097e2b0a116c281012603b42d68f310c221074334870109fa0c3411685070d0a1c4227ec4fd098e144a380cf03098e13144be4379915e131c437417782ee0de2358c6b11405176619185d88d632bcc74f8b688bb30a5417c86c10bb20bb2349c297151d19f617b8ba28cc3131c26289a311fe25322d6c5ad0bc72aa426489648b5b131c26289628ac738743f940938996158c049897f0ed626f22d5cab9216115e66598b468a33329c2678c8c89832adc264896e8127132c04984c10ad60f3a27ac30d222e366467544c18996024c2b583d0888b11ec27a89b4812720240494379a20a2af20bbc4c71f91024e04984cb0ad215ac62d84cb0ad615a43804093812605dc2658569033f11ec2438c34832b400c5ba91ee82ef178c140819502ee1984454419b9706335450f8b3b0432387a049c093033e024c0cd85e317ae15ac13c8cd886cb0e2484a419f8bc609e4265856b090e316a0cecaa5090e2afa0cdc5e3032a3ffc3c68717222e024c2f18275113106560768abf01da1112049c09302ef14642f18e8a81270de41b28379012611643dd85e302ee29c40ca830501da115c22c84c1107220dc4788c5903361e6439f8e5b0b5a16ac0c2819d033e405404644c18982400a0cac0ed0bc61eec53884571c4a1b7c10b862508b21a4c33e8839106e23c40cd8f7f061a1e6439f87831cb6167c2d685ab032a06740cf875f0aae0234288849f0af11a4e5bf891b0e7e065c4f4467d81da115c330d2592005130633e8f7e82ef1ac414080ed1bea1cdc3498661098213cc0bb8b75200505de57b8177100a200c3cc873f171e396a39bca9b116a1fbc3f68abf15b22a2c93b90c114aa2e3c7c346b181da18b4265856b12922b6c50e8b391efe3fbc74f4379812603b43dd82ab099615a42b5837915be335462f8a1f1676336424382190502387c5c1437981da1eec04982ab099615ac2b48379073e121c55f8c5b16321ac4187836d1e5d0de607687bb01260aac265856b0ad20de43588a408e03131c4f546b18502) (ReplayFast.packedGroup 6 0x6fc35084c901de12f40be84a3087205cc44e867306161b8439590d121de3e3c273443ba0621c040498197025626a47a0827b8c221f3c914803b0c661e0c3af85530a2a1e0437a86ff0dda0a2c7f881cf0d4206fc02a84a5087210ec65441ef84f607bc24fc0a1014e0a1a248c15703d610fc3cf90ab002200741b7443fa3a207ac2fe916a867f0294937419787a60cfc0cb90b3116d0cfe0cb8379032e0f4c049862d0926122c17f8a970f1622ac563838315821e143c08f830f061d7c2d48f5f1fd63e241db849f04823b920cbc197054f16ec153419787a6024c2498701032e132c30880930c661e3438b84fd038e477c3fa41978c2218cc3c68717091612444dc81970fea315206bc0dd1669003e30886330f061bb47f89093006e1e0437a828b00aa1d7c28a85531ad2073c06b84c70ef203bc26484bd067e19d4007843f0e4a11ec1b040d7806e18cc3c1875f0a2a154c6b481cf0ef2035c19f8c9f19d91ac648181028d53055c3808683848a225c27e457f8afe2fbc47b46778b823d5a31ac2830e7d06fe7bf87810c220a2c0df44a59ed2128e01d85530a2a18441458ff1039e1a8402a833f01ae19dc33a86e5087e128c252912309ce251c12790d08c5f29d4439894a8bb3096410545bb898a131c43a45998b2e3e8a2bbc577099212f45fd4577a3ee271a162c295058914f628d87148a6b149c51445258c2a496a289cccb0b1114460168dba89eb0a4c5a044c180f62c5a25fc18b1d5d129e01587e089070614850447f827a1aa2189c1850625115e2ca9222889720cc5c243d381263d521e8c6690b310dde487848308ee26d2183c51b03d60c1c86d432da3c6049414c870a863b0c74238848b11850c76460847f1629055e0ab827506390ca61ae835b11c90c760ab827922ee071a0abc1570a3607ac86d8dd30cae0afc41c8343233d0c1e3fd82ab809a34c20e3c329079d05e68c887b282af055c14082ab038e05e2155c15705020aac0ab8093060e20f417c8295058a1b040118021002e14943b187490bb216ec101816922ce112425784cd09fa1c046f685ac860f0c7c04984fd0e0216b4173c30d1e710aae0ab828102ae024c3168f3105ce0aac20e82f589123d52155c66901260aac39b84fc85cf024c1c184fd0f0a1e0c3a884cb05ce22fc2e98701102a14541538e67134216b4186875285cf024c46e853d090e124c28a8dca857b0d7455442ab8c5a23344e782ff0a0e0c346eb42a386ba0d6c583415782ae0f3a0dfc5151ad2112c33d415781261ca40ab8627052608141698305037e403c0ce84fd0f3a174a0cec093033a06520e3c2930c4e081416981c704771b0486941c78c4e081414982d3038e086605388a0838f0a4c313820505a6425c6878d6f069a43ea0cac195177a11c45d841bf82ae0a4c313820505a60b5c18287290c0e024c11d81c705fa47244298cbd05ea25840df82ab0f3a1e5410c901705460204426849f00110aae8e481cd0526189c10282d305ae0bf417a860b060a024c15182ab09261ebc87887ac8557209487888228547189c102838917a5071e11d82930c4e081416982d7060a181c04990970546278c17a8b7d024617ec288852505f2036c0e383210e3623ac05581cd101a1e743ca8783099a1d4425883d30a6a002424f8ca485470a4c313820505a60b5c84b8607023e431c629883d05f2446211dc2930c4e081416b860702f20bf48e4885305ea258481082198c861f8c22091028337121c24988fa82f30a4c313820505a60b5c84b8c53107a0be436082f50526189c10282d70c0e047c86390fa82af1ca404984cb02ae05e40cd90bd0ba5067685e8bb68337223c0ce819b094e3cc20cec0930d8207340ca86310f061d444fa86472459066e447819503361bc4563917115d5065623d8487187d05e60ab87290996181c0ce8179032a08645dd8093111e18c415e878d0e2e08ec54f88b7065a065c4b5423b8f1219fc2d185d08433132c0ca8bc709810656447809308f6124c4858901120a2f243c24179911e132c04982ab0c621e0437a817922122ac415184c7139a220c341897a82f3024c44782ab0c6a27d40bc8ac722e22b7a0bcc2fd111e18c43c186ff0dce065450f8b3b0522086417389ef02f208ea155c47b0926242c46188b1112224044828291061e08642d185150aed06760ab8729099641e40ce8bc709820af40bb419d8126223c31887810dea067415591090a250aae0499109054612fc6408b330d06244a151c31d11e90676049888f0c621e0c3a8863505fa308c0ce8815032a2b1a0ced0f31985065644786310f061d4440a87cf187e23ec0e6911f23c60afa0abc7290996024c798845705561c140ce83071012024c406878307a20a8c35884b90c5e45cc0ab8194860f1c141558093033613d4378837715d5067638282ab090e13d43058307033a2a144ff8ac3152e0c245bc47058556129a183c60b01261c145b48e7d060d1c1630585a30e0a2eac5798a0322721d52382cdf51f1113d61558b2118da285c56382190dfa2dbc253d0e9133d115e79887290996024c253883d14e213d4260880d0f061d4422b82bd812620343c687170c160af45e48705098e445c4c44705812620343c68717222e2da215ec093101a1e3438b82bd222e2dfa260c4c10126184431887830f1a1d4438b922d0f56))) (q (q (ReplayFast.packedGroup 6 0x2b2237c20d05a10c5e16f81eb0f760bf4159846f001207a408180dd04fe0bbc18b8381039a0c14339c8bf079e091443e84fc88df3cc43dd82fd001209bc237826f0cda43a419c83ff164511be336885885bf00243038c270bfa3cc42fa85f905be01a4237826f0f760762335c48b01c118ee3e484848c3f03b44d845c784261ad20e1c529094a070c2e3461d8c0e026c5ea45d78d323f0448845c9985213244f945b99976130c4f645199c0e3b640998e9a89a716e4269855918ea1462269c4d3195a133c64945b98b9215642dc45c989a63302001c37d122e0d3c31580030c01027e4d688191362442481d40099e62027c00482fd04fe0dcc0d58213042209bc3dd8703154d0dce6b58071007e0afa097c12f1d29027e17e809f0bf20adc001908f013d0b6e01082da813f002404f862906e60cc485f43738bae3cc204fc7bb06e6002417e82b904fe09bc04f829921f60e1405643739e621eec04f85c904de3cc40f5804b133e040c0108373099609cc1bb45d78cda0bf410545c985fa0cc4336820b8c0e159a04fc26f04fe1eec00480ad0716082a001c003041a027a105cc27042a0a5c10545779dce388c587456b8d5e467409045678a1e142c06785d70aa70fd4214453999de0dda299c6410a4613667478bd10049128e6898ba088eb053c6c84325a3921b04192440d97c62e742068bca88a33d2c18a843996fa0b42199c6bd0a710c1e35e8d750dc5067e0cf863084cb300c61784d9181906761329079060d002635e833304ea345417e8439057e181c61385fd033a19042fa86d70d823f441408297053217fc3dd85710b9e193c2c9922b02ce132c1b6821122be2bfc275842500122ecc7aa84510a660e6c6bf856b0ddd11467828f6f1ca647cc795443984260cca09bcf13026e3a4a199c333033a0bf413a84390d26309c36082bf0bfa457c69880170d7a3e4c2c7443985020ccc0f586d70912090c19987bb04de09fc2288273015a0e1c21c445186661b5c3dd828105fa11443368afe88a3132c212848903d60db46bb443f8912090a199c3332392309c14b85fd0d82067413a826f22be085410586bd0aaa163a199c19d05fa181c199866b16590cce0f587ed05fa128c19981ab17661eec11684cb04fe11d4893856109210cce251820d02aa0acc21f866d06662ecc69281eb08a2090a21fc19d0c82054c17e83391a4a0b3c0ed87ed0fe610fa29ccd750b1d128e25190a90946109431d912706ed14ce2078c2d18de28f466244e7a49e162215ec2bd15591356131822a8977221443f888710de21dc3088538894b16242c58081043d11be02682de88730e3421c8fd4833b0a040ce43d39dda38cc11b8f0884632edc64a8c6b08de2f7a0cec5d3046218b40ce848907a512467b98e17073a47b47bb448f8042005c081447d9a620afa0cfc7890e96067a0cec231033a0bf410980610d82024c316826f1eaa2ecc192899e88f306ac798419d8462024c3168f55176621040ce82f185e205f223ac26f070e02b2228c62705a508f611e90ba887f0a4c3038a6f0136070a21cc3ff0fcd0dde1bb843907520e6c6fe44399c0e0e747a1432d8b461cf2183c307091e11d44844307922a11f46424291887e1142118c4bb092208c431f848884631b5c4ce82310dae10e417e8275060e2f1c14882930c4e081426a4291865a3a6414885671916247c0878adc85230a4423c8c3d021e2b12148c29111f111e623c810f094911e6263896c84631b5c637892d13ee03cc73c801504ea2f1c5128b450462338a148c47906f210cc30e889b0a2a0d746e384c7052221c225dc49109461282252c4c713a1128e17e866d23564994109884089231b5c4d84409881230b223dc4251ea111466418cc709b2328221fcc7919323282066c0cd085510ee15b82b900963ed221cc28f0ced0dde7a98e0107463cfa155c2ab057d0d7e30f8fec85e3121c23884b917862ee413dc629023a2e6a0e2c471090e13140e2866f172107d60fa8e14833f067c1af82f104f6153425e89b286bf12ec26489d90a9a274a178c5c9135509ee607854d1811094e39c89a0839f3f9c49d41c7838e132449e41c7927212f4506419f8c1e14cc25e91f6832f46c493c8ffa801f003c2d64055839a1d5a007c00f0ba500de1368710801f071c7988055032e003c0e7866f0e0200dc3dd843e806f269413d400f838e01540cb8f310c22024c33787010c661e047c1800f134a14dc01b8f65212500de1298bf91de22fc2007c12b012622fc29b800f006d01560cb80551e62067c24881c6837f265423d8576833f073c0cf80550c221c0404986330f0609ec3a884c7037d09ee30880930c661e0c37f88bf0a2a35a47c881cd0d8209ec2648a0b1bc62c1a13dc93f1bc625ca0e7c279038d06fe23889a306be272a0cfc6a900ab015429b417395fa11ec58a4055838e024c0cb805502e6067c30886330f061bb47f881bf08a2111426541bfa1260734856879e833f184431987830dda0ddc26491b317da11dc5f4417d987611ec5d641738a6e071c38080932126073402a90ad0d0501560cb809300aa14dc30886330f061bb4095800f115246cc41840ef833e0bc202ac701032e10ec29b8037812604ac27988bf0c2218cc3c186ed1fe2424c01b87810dea0a2c02a878d0e2e1d7c37f85152452154c13d90ed039e) (ReplayFast.packedGroup 6 0x5424782fd03a612247b041d38a461fac16f86070c4a136430086f9008a11043ed916122be3ebc823822d13fa074a17ec125117e0ca41ad82a306ba15a424982fd16aa328c4d043778a461df46b8858c864b13c428342fd92c62ad4456875315290a561c782950a520bf2172c2470725070e10f81c300fe129214acb0f071e0d3c1c28ba0848f02ac05282868467003c18f8518845b3c9c77d82371c85078e2e2807f063e21843e9880b10d2219c4c58d1c806f00dc74e8ea283b32e84055843a8387170410f85830af6029c0e140698a520cca01dc25d050d00de6388e6318d9000e01d86c1107a00dc16282950c0e3cc4034806f0c7e000a034cf31006e00ec41e82c500420a5432282df0c0e0d2c04d863f00d207643158fdd0975076614a81d880d300dc01d8f310c7e0a543228607107a0b1404d834d0696008417282df099607643158147070e078c035832500d212ea0f1d1e50a710766120832480070dec1a6800280d3188411480ac807701a467985fd23fe01a40f1803b0cca3cc20e9ce0b1c86362c6ac403b80d209e403481e3046a0b7c18f803702560a9401d839700de074c007898b048e0b941be81d883a73cc416f81d306f222fa0e9c03700d200ec2ca87b905ca0df4116403b80d200dc16f831f06da132c341803b001e04940e98561051e17047ba41d399e60a5c0f182e502560a942a48efb046a09ac88782331c863c9c01981bb03a61b3436790550d12376469c8f1b0422382a01dc2df006e01a40f187e50d060db479884f319e60a5c18f82e50b2a1ee411683770fb60ef411a812b0ac209dc15c8eff1d7e3d8c3518149028a00ec7248ee310f2281a1dec595086a0d2c1de443584ee2c32123c28f0b823c04707802d00be1a2436781d31b0a06ec78e8f791e5107663dd822c824b04941238c5c80d33cc431f80691e620b7c30381d90941103e20e88b50f3d1036037841d0f4d0b9e2c884f5057f16cc51a42b789c21dca034c03705be0b9430382e7153207ac15f82b701fa17fc2fc85f50bfa0a5c03484ba85cf22fc79882df05ce0de61e787010d0613f42d682450b4a19cc5d581cd0cca12821bbc2b304590dce90f8c6e85cf0b7c18f86d909420f3c38084fd0b5a159417343599ef644e4184830d1509018e037806304290b960f48d828573176410a42598042007412c42b3804209661e584492455091e1ac835d184104961ad835d17ed025e207840c80d31f042c991590b9d00de16f80370d8207a404b4037806e3cc431f82df024a33cc0f187e504f211f402280690942003c2ca82470566085c12c88cd05fe1bf418e425986f213f42dd870116ea2302034c0371e6218fc09281e30fca11f403482df063e0ae44c5904704b10ae601b8f310c7e04940f187e508fa01a4679827905be0c7c00785950566478c3418258856717f42fa838306fe2e8493d8faa83b3349c007412585be12ec79881250c0e349a092c2df063e07640f58125114e082e533889b0bee159479c412583b20b7c18f820b0d0607ac092821304b104964b08124841707640f581cd05be00dc1c1820b0ce50aae23782e484b31fbc79a420b9bea262c7e0879683b33cc401b82ab08fa0044034821504b20762088c92b118e24b44498d1d1261035e84e8fae81931564496406384b20a1a01bc2df006e0dcc0318d4d019211f40f5836d012e132c34180d6812f0a5404b915c81af3ccc79c839b1e5d00de01b829522ba1b040f482df012f035c0814037806e0b7c05081ad063e19da01bc2df063e3cc401b8cf303c61f9433290470d063cd424491cd07fe0f5a01bcf31006e0ae42fa8d4305be00dc15c85f5063e3cc41058def114e025c088420b85720a642b581bc8223122479a4037891e00dc0f582b7055642c482385c6806f123c798904b0c7e0b7c247831f06ee00dc565856b086a451c6838607022100de1bb82df091e0c7c79880370836451c1054111a39a3efc88c8e8f0221082e334820a812f2e6c474403785be0c7c8238b49114e1aec1bb848f1e62181c01b80970026446415985010acd0ace2ff84b10565025e1bb803705be0c7c8238b49114e1aec2478f310c0e040c34283f51f4a167404b838c8d0b47d4159437786ee132a341c7010d0a0c342d646758b82003c28cc98b051e3cea25dc00f09410ace18f82b313fa23a2159c8350d0a0c3c4ba40978996005418f86071a62025c0e682b30a66158428c86751dc6392475f81710975199633292648cef48c413ec27d00f601f46d388a70dee1e9233ac8a70aba146230ec00f1361171e1c89151239915763cb855d1be90e3e1c78d8d161e02ac0e444f59c46148c7ee85b322d90cce2c890e50b0d0c960b48b3485fb0e4c387833285bf1b5c25084f505be0024798806f0356054c4cf82fd059e277c3fb826f064a0acc0f587f30fda055c07685c70c3a00741ba881689eb3cc416f8009133e0bf403781ab02a60b3c13783250fee0acc3f986410f761872269c84308e2212217ec2fd05be3cc4137800900de1fb43dd88411f161a92237c8a50abe1594667429189a60a4221dc22b09cd0b7e14082fd1e62181c16f87fb0fca0ae42fc843b0cda439a21dc2df05fa0afc0f4915d05721eec84a82990bfe200c18bc3cb24550b7e17e831709ea00640048f310cda0b7c159843b08de0c647c5827f0df6)) (q (ReplayFast.packedGroup 6 0xcb20d9c003045a06cc00e80a9072906ce01281cb03b6000c1168e1b109e0a5422481b31dce48aa0d9c1cd05be03b407e81190ffe05440d980ef176e065410782d1060a43c417841cb800608b4012884f05be0a54149871b00c203f432881cb048e01f4040821909a61ef48c887bf053212cc6db84cd0286143c202842f099220b20e5c1fd22ca434c92881ca848f112491583b70e0222fc07684fd0ba609141e787611ebe35f4227875f06121db412342598c5a273c46288051aba112a012c02503ef1b040e681f6804b009412c8268804b181c16f800301da0a5401282610526190413481db03d218ec29485fb039a175c27082b723222042134c2df00060094030865104d212dc4c184cd10ae4084136ccdf048909a6001871b05be03b414a802504c2488479842618c5a273c18e88cd100a112c89985a50ee1096616f806b839a089a012c06b039a009416f822792ea2d5c81083090ce501ae001884f05be1c6c03080fd0cae09b48b0843b03fa08540358252804b000c427802503b6089c15a80fd04b201f403f8081014e02a43e484b519ea129212cc84f04b2153a113c1db109e400432b822704da1f240ed8449062e43ea113c119063605442f8820f08760b4413482610b11009600182df109e0a4c303871b00c203f432b826d0f920a8c2f9922b07920f2c01281fd0396089c55342a3911607f484281ca853320fc2388846852f310c25c8c32852b000c0768f5484fb18343e7424796422c6c119c5a50ba108b616f87e92302182210bc5fb2321082e56d855f15ad080e4b984c9160d07de45f8fc10489036606c84be83df494c82c41e38c0e349c79841d9848a16941e740ffa456200a078c80516e5035e5878ae10b0d018e1868cda8007000c32b806301ae03c403781d903d642b407f41d9800603c406b80631e6207dc00881b1881a103a097cbd9025d04466ba91ed0bb503c608882df00060be418080631e6218fc32b80f10975044600182df05f2018c798863f060213d425d40ffa0860ae2078cb0f071e008c03440d780c603fc06b81eb22d617f415d40d780c61e4c03180d705be18d408887f900c6000c18082f905be03c433c8023068a078a078c2df000606c408880ff01e2018c17c831f060209f40ec81db21f6446c0f1c0690c39076615d82970571035e08880f100c6035c1b68c0703d60ae2088c0630222074e16f814b8c6a3cc2097c917247a1004011834f0666438a088c0630b321e4c16f800305f203c42658111063e3cbc26582fd022315741ac8df506ba1e5c4c588a71bea3704841849320a103fe03182df1e6218d40018015056a03c40318283234a0ae2078c06301e20b7c00182f906020b9c328835f097503c616f80030ca20d7c03180ff0c3a0c0417c8e2301e235cc14b82ba81ff000c328835f00c60b7c18082f9002a1874078d15f1c45035e021828300e1018e0e980d705be07bc07f800306023cc4078806303d24762078c651083d035e16f800305f20c7c798863f01ae19d406b800301fe0c0417c865712a603c40ed81e90ff2446c13681d881e3254c06b80ff0296085a06bc2df000619440e980ff1e62082c31f830105f2192c30380d703c6044415a81db03d60abc097862501e1044631f800f13160c7c10a82030da60a1c7d78d3d0706044409389fc81af3cc416f80030ca2074c07f820b0c7e0be432b86070fd6254c06b82b503b607a41578533025d082e03681650385035e4a985230006195c3f58f3101fe0b7c17c83010c961944303820b057617fc2fa8b050b9e0d1433c821501ae289c287420b92a6052e026848f06e903fe00180ff0ca23eca07fc14b01fe170416f800305f208ca07fc2df00060be432b8fa3029603fc0e686830ce503fe0a582171e620b7c0e980030ca203fc037806d0762070e0d6850e81ff000c158814b0602192c16f860701fe18ac12390ea81ff000c0a58f3106020be432b82df2442082c07e80ff038614ac1238fab1741082e00a82b882970b7c25d81d30006195c16f83010a460a54001865703a60a647d1830105f20b7c3038383045a0abc0a5812f8d06049c18f812f04150a66291865706020be416f82b5045a0a560368252845b148c10a86d30aaa162210bc22d0575070e0e1821684db14ac0e1414b8a46192c32b8d7322c216247d8814b159a051a129d161050d074e798825303a60b7c00183011a8a0b92133ce2106d9094e16f84bb03a6000c18082f90cae0e3c0118294845b000c18082f90cae17f414b8217a2c210ea0e9c2df03a63cc488584ba83ff003c62041e3801e029c05481e283a7000c17c83010cae181c3f581d303b607a415783770a661af20e9c6070006195c17c83010a46074c15d85ff0c9617d42e7829712a60b7c79887eb0ae2152418f836d0d06094c1168f1b042e07fc26a8a62845b08b426542538a461b4c1338588845b181c32b82f90602148c2ff864b0bea173c35e826d22e6094a10bc299052e152478d8365002e07fc11580ab24ea0f320ffca87042d074e16f800305f2254c341831f06da074c0ff8f2e842f08b436a8f2683ff0be416f8953099603fc07e82b10a46195c3f582b303fe072c10b88bf06b60a8c1ae82bd0dfa2d52159c0250566094e45f835b06ba094a0e9c95306da000c18082df05f23cc488584cb0d060ac418f864b0cae) (ReplayFast.packedGroup 6 0x71208fc0ef004a027c198806f02a60b3410a40ef84ea000c0128e21013e047c0a58a8702ae459407741c5820a15fc0e28e711cbe39ac74282370066093c3c88a210af103be082902901dd070e710814b050207aa0abc29b10aa41dc36f801f0f0d047e33681ab106e055c1d981c30fed03be4358e7a813f027c710862d023e03bc246411f83c63cc2077c62d091219bc077409f823e3884856814b0c5a027c012811f215a07bc7b58837019e154a0f7c2050b5507ae2e983cf221213f20f4c29b05ee0c5442a86df0045078e7b58837019e333208fc2751c42000c08f81e322ca2a1c0a581051e5a3c1c72a8e81046e21aa08fcf31023e19b40d58157065e052c3028de10acd055e19c86570a8d047e7988e21023e06ac7f081e302ce0cc48b28a87004a052c0ab9029038d055e407925d024636da08fcfe103c638840ab8657023d055e336860502ae19242b3411f823e200a0f1ce21004a0a6c18a885520ee1b7c00f8c070a421514327895508f21e1a0f0c29d24d5076e08e853c823f047c2a041d3835604740a740e181c219ac23888e683871fcc74b415782ae200a012c0250502070a0e5c04307660dba0e1cf3103860f3a0e2c1050afe38620e1ce21004a052c27e85d30b461e1447e8789099a19fc76141bf800614da0d9c457009232c20d8cc97217a273a0cfc66923f1066e40687811f06200c2e98cfd048905b60cd8bb10916238a0abc66d23f1052e7108092828b164415f412f85921b8c11580ab1a2504961118512823f059c1a940ffa282387428740fd8d3e024a042c3ff24d900560928a448007000c311801480d707f4100843a80c30184036873e80d311cc62e4061867e1cfa00ac4a1002a45dc0014015802a07ac03086c100d2423432b80850a8a17c414982df00d60804401835306420d0416a4085802a07ac03086c10e36423432582930c0e021407e88b3009a0b0c60385f322b203fa042c01503d6018438d804d05261b0416f810301b6474c8c1406992a60052030c01503d60b7c012ce21001d0056012801502ae000c313820512ad0056001802500c2005414982f90d82076c8ae883d03de3cc421186690a0e138c7be4061800601a400a8061039a009416f822d1e6219bc31a80ed1e620214077c1c503e902162e988bf04fa0912034ce1b002a01840e680030c5a01a4042848901da174c3e788be810b01a40e9802480d30b7c00180ed002a01840e68f311c3607a401281b1052a03bc8988195176e191c3a78245038a3e0c2d48e6502e5018600a800301da0a4c012862d05be181c38d80610ca2192c14180690c5201ac0fe8201033e06cc3588011029606fc246898302da070a034c01500060184328865701da009416f80691e6204bc51a841d0f3e25e2034c085023e02141b680030e36005407684cb00d20edc902814505f600fc248414580061c6c16f80ed002a02142658069076e48142f9806b04020db41908491028a36da042c00300c2194432b8015004a3cc451a841d21c6138c1fe8084837f25d45ab9021061240842e98e7f052d06ce16f83210fd1067e4138eeb080d04be0df8e1b033e174a08fc4cb090e1112034c5d3117e09142a884fc804710e41774015800600540d9811f004603b431682f5000600540d9811f00d2457401281db0b22084c09786810ff2446c29485870b6a1754936412f8426164416f83b5102e245c1a78226823f07a40ed864105260b7c30386290c760b5c1698529023e086487d4069804a00540ed81e903c2008c00180ed0c5a0bd41098069102d008e001802305be1fa430481cb0432080401082c50641008e00a8023056a078c0124069922e01a2011c003004a164416f915d20021944097802283c31fe41ba911b00d106ce10680148047000c00a81e9004a16441068023094a16242f88d0e804700548ae8d72802b000c0d986290046018414986c10e36009416f8015091e457c03581e103ee434c415811f0206004446841f78b22162c86a86ac83c30804190882b068245cc79841b38046000c03086c10e3600942c882df002a123c8af81e1002600fc10a820103ee2f642c48321036507de91e86ac83c3000c38d82930046040c06d80190d8200548af80250b220b7c46885890be20782011c0030e3603f401181cb909e190414982df0c0e1fa4304821903fa087c24240238d82181c16f802500060a4c38d8061109e03f40e586510b2207dc011852b042e4354113cbd90b0d085e2c882270b0e085c2da84f0844f473c10b41f78d82181c16f802500060a4c38d8061109e03f4328859122be12940e581f6842f141c79841f78b6a2f641928f308397072c10f82a30be648141e48f7c8397085c3e141b382464612012c003004a0b7c0ab8641040a189c3038523228a0a4c169821900d6026c87d406b85260b4c16f823a804b0a5400180ed05be181c012806b036618a40e586450d8245740f486b08397009416f800301da0a5403581b3039607342eb866f044d072e16f800301da0a5403581b30c52009414986070e36018400a848f0ca2192c2968601104e12dc2318982836709844a8825880d707dc00182df00d61fa467881a480d70b7c0d9806b05be000c0768025036612dc0e5806082fb05f423884871771072e32888570396101428384cd04da13f20e5ce1b09fa25d45ab85d30612)))) (q (q (q (ReplayFast.packedGroup 6 0xb047368e731cb207e4737401f84ea11448af801f053a1e1a034c10500d1087e73c831d139e3af4414421784a2249447c88c7123e228c4848433051a17947fd41db90a21e842bf81fd1a1901a613a806901da076c7aa406984ea081433382511cf2112c140820d16e639ec7348559042e01a464542198cce11b430f8f54842f279444941778be605da0cec2c11e723c8c73d86c31d6903c6078866d042e06741978afe842f0cc40cec9910cce0a0421f417d9d6a07e479140f18cce067410b8d911c7a087c18c831523fa3b5410c862701e209d41158f2104263bcc7aa823701da05f210cc19d0431087e0ce89910431085e333819d042e08661408242842f189c1028cbd01e2264410b8f211d4a1b6a10bc2051e26380c160800520aa1a1c8aa8ed505c61182105c3c9095d07f62bf87a10b4a227a0cbc629032d07de1fd850c83eb351425041e58c0a07920f9c421038d07a634f8e2112ce0da44ee41e58c4e41d4102851b20ce08fc618406b80d6264c21d41d18b2e410c30286410a3a07442cb90431c42259c8a6911b0d3d078e28e84e683a7419c2008a8883a30a6c29f8541009e12120e3c591178a176a0ccccd10c5207a20cbc29f231905f650d88930332250a0bbc5fb0bfe30c2032c1ab00061f5c032411f823a3e3408f41739506156453f41578a46055a04bc097198a10245f1415b840a3eea0abc627040a2c342ab4145853a417208fcff3071602b2085c3151c4d03c600f829d03fa454a04fc52f013d03be11291bb0b7e408a04fc00300c207340a280f10a6e03bc02a855b0ad205dc7b386eb1dc20a2c04f810b09862d645ca8c1b07060c3408f8bfc8217269c4c784770706268a04fc061039a3d9c376871316b6304c4d58ff5061a027a078c0ef0a6e051403081cd0c5a055c2b285690502307c60b8ab309963b8423b8383180103be0a2806102ae15940ad810b0ab6024c07880ef1855056e0ab82810fa105167988061039a051429b87570aca3f041e78327001e018412280ef8cd203bc7ee85b30a4608348b34145899205140ad8565131a0a044fc415b82b6015602a806082b713144a741458c1601840e6814501263e4428a84c5137d05160ab856900c207347e087d10d6e09140a28f3082af01840e687570a6d0496344805e823f3e0c37a852480c307940018f3109fa049408f806101da078429b87010ba6480c0e7815702b642f41e7415b9b620f420abc7850f1a1c5c3c186ff0dda182c0ad897108aa2682092c11f00c203b40f085370e02480c0e78595024a055c27e4125853604920abc7850f1a1c5c3c186ff0dda055c0adc4c7032e2c1a0abc7850f023e0c305897113420a3475e815b089a19ea092ccb108ae0bcc2f7817d002605a430d84e30792117208fc003023e1314264806101da14dc27e92030f0a073c3c187890ea21d7c33f81250ba61454409815704f20f3a092c7850f1219fc2b88279079e49240b9411f80c203b408f84c9098a04920adcec106121772092c4fd12e6182c184902c823f0784380409fa072306a030cf3100c2027a085c9af098e2fd204fc0250fa207842d687010c2218cc3c68717222e13f2030c1e1001e01842ad8569013e03c46158145173d03c62b4855b001e1644078800316b6294c5578b9904f228d47eb859f03a231ea04fc56903c2003c04f80f1828a132a04fc7bb03c2003c2c888d70ad2156c0ad406184f2018404f8003024a295a04fc00303a614da030c06104f2000c08f920301e101860f0800f04f200940308145150e38fc1f0836d1e85018600181c70216027c3cf806082171e143c1875103c62f74085893683c7078c38441ef81da082a0f5c20521fd079601288be83a72f740e740658356074c4ef82db00ca0422085c7850f061d445ee84c9021625020f1c4c90216252a0f0c281004a1f440128275037e22fc90181cf88d6073a0edca11118a480c41441c78f0a1e0c0e385e1149506c62c981b0813f19a404f41c58a4e07820e1c6410b9d06ce0c581e4836302ac43d419b853a435a0cac3a30a2105f606084c082e726fc4e089bd044a482a0abc5a30ae904969018a0e81b30fbc06c411f89922572078c4c5142d03be20e8436813f107490d402580ce2324710802500ce42b404f90671a7a00ea06bc17308e21314584406780ce052c70d86330f121d2c71085d3048a153427e40679e62027c08f802501de03c42cd87c10a3a06cc06b812509462b2c272850907ee019a092c62924f5047e13c80ee81af259c28e87c1244a0474314859b1736049440080d681df388407785d3079e168412240ef9e62047c077809f0c5a055c31a848882af165c08f80ef1c42027c0018025029618142e98245100618dc0cf87830f121e0418184fd0ebe1d2c7c1829b0b52145c7af865d203a07cc1db84cd060a066c25985f31a01047e7108f3101e319bc40140ef9e6203bc710814b01e217042e983cf09fa168c7ae40f18b2e1074334877481df3cc4710814b01e203bc407880281df18b470d80ef046206540be85a31ac103c6012916b0a3e076c1c840ef9c3618c43c4867f079e13f40ec85d0813f027c79840238c52008a04fc09f01de03c4198898081e3009407783151c42027c0e18281063219b4001814b0a5e18b4198811f04ea40bc07881b10cde1ecc46d40f18ac61704078866f02d6) (ReplayFast.packedGroup 6 0x3a9a0d3c06d0596039409081a71a99030605280a3014203040ce41e9825604f48ad8e6d053606da060cf0b03b6060c0608e3300e6116403681d1019e3c44057805100523c4c27f813f0386490c343868d20ca1d64365824d061647c46c08ea71d260bac1a041c389fe04fc852924280db078405080a5014601b40ce41b9819e0f7c788406d818e37e40148f1300da07440678f1109fe490c09f86890d1a1a4434a86cb0e6647c475381c31e1a06e41ec81e8837307440678f11015e379404584111cda0f940dc41c3818e37e4789802903a2490c34887330d121a540678f1109fe01b41ee8d0901e237940e1417382e639b20fad2531d4d07ae261841083d33754787406b87d201aa036c0cf1e223c54036814789ee3c4a04ec02903a21a2c0f4406d83c23c5403681db019607ac787809d019e3c441f381d1015e35e46bd8ecd03ea1a1c34686910e861b2c39984151f56127426d84dd08b2169c48b8f19028e3c4c25691c102e23a9a0facecd005207440f441eb819e3c441f381d103c61cc434580c10196031c7198ecd1bf200a40f4d2431e25078e0e880cf1e2202bc20883d903c101b603681e1818238ca036c0a501460284036819d96463b32036c073019e3c4478a83e700da11640ce831300a2076e0638df8833b07440678f11015e1a1c396841107ba0f647868f0f0d7a3c4c1d78df900524902036cf15030a01cc0678f1107ce0744057806d0eb20234396849d08220f640ce406d8326074406780511bf201b4284882083a3033c7888f1303930e9478b41c39cda06e60b98f0e833b3eac787417d87563c5a0b9c17124123a9a0adc13f1e25055e2ab84011c6905164cb865c823f18bc41d411d959642740564119a1121dfa085c03d1c5904060b98a7880ef01dc69b40878f762a22035c5cd0825019e24e84ea80cb097c2c9851d244a000c016864100ca07a4710869d000a0a040ee829f0232056c0354065a44a000c3208067000a259c032406780ce48940e9830680cf164c28e9225005a07447c6814503a610ea032d2250b261a74333801d0006190400281d103a6019c4ee80030c824894032800480cf019c246815680cb18a401684430b2614743028ebb23fe070a00ec003005a19040328305063200743dd80051a8a0a048268a8909ca0e2c0828101010e042c7c58508820301943dd80030c8200740028a8907160a0418c802d0b2607d40f18d7303c1021e0ed8250803b000c8d58275010e006c008922503e20a0400e8d2b00c221a43ef886710ba275c42f401da44a02a4050808100f600740088fad03d60dc42148061148e20ba043c065065e3442032c66d005a09fc13a8065010e25dc0d5865704de1eec5448101039241c40fb41019a52100c2864087800619040028019024646148bd87c880cb09fc080808700ca0474168820107f202b208ec02d068245cc08080871f560192085c5611cf5040608e81ab2022054a043c003003609d4912801103e200646a28573020239a403087de80cb021c08f8064810f09043148d450cda09d413f8003005a0c9c1608281020a021c2ff85ed0bfa0a746a781c30b2609bc8af858f015a270c586810b0ac23c5c0be8f38810f000c082827505020904314827f005a0c9c41582d32056080436980ad010e042e1028d4500060dfc2b08e7b24c222540ce402d8c820a6c17b8315245e000c0168f3112ee0014314824113c101766de8e3e805b32f41408855206e3d2c18a866705ba0c9c2c2810b0cda170c1138337037201740168e211df23bdc777865b0555017614d922f1e960c54112402d800608447108061199208ac76d8e091eba00b405b8cd700ba1a3c3a0822d222215ba116c5b90ab2288a115c3ef0cb63b4479c8dfb030a335c01680b700ba1a3c3a0822b0cc6216c43285590ce108ae2d385af0ad906e61608f371eb63bd476b818304aa0c44383868b214e06e478a82111c423d6470280ed19ae00b488a4227853648bc7a58315041a08961688eb107922a22085c85505ee0a042c2858104523d2c18a8571067241bc13f8c9d062a0b74160884b1b6a36b46d28d9b1b62173412a83ef195e196c3864023862a0bdc14d80230215088e10f909283cf079c012421f839a009210cc0931c99085e04990bc83fb3cc40f2c1e50102165c33485db07fa3df20f2c59703ca07e20e0c601038203a488d41f99dd241cc6e241e58d3e14740f285971089079620e8f30838f10640e341b1810e06c46b8417781e244346ff40f187ca0f543b440698e3237fa00fc02f00b61f1405b8ece800b007c078845102ee0e5c14081e500d203b4002821300cd001678b82c1042a381c6b98f23000a415434391c5209238fa0bbc0f1003e1144333817701da0a040e98489020a087c0fe8d751ead05de3338489020a094473c4157812e11ea078c01f00d20814106806680d3199c250401f820a007c078821902ae0c64198806d015a3e2c1ff8508803f01a400f415781e20864034801f15120cbc198827f050209d418c8f8b060a1144333817701da39ec42887a10afe21ac0ed90bd182a055c526417787c60e5c1288d2d1cda37ac73b8e6102ee07e445e8381042d07e66968b7d059e048c4b08e5923ce39a403a817f1cde00b4125923e803f199c19382d104ea2df4140801f03f2094442887a10afe21ac60a853683f3)) (q (ReplayFast.packedGroup 6 0xb7424e84f3000a00046bc8d7b07e62514124803502120be47168fa71c6601cc8de80b10d0e361c0468f0f07de0d2c2be8f18806b092479884f3000a01140258e331dda01cc8de80b10d0e023436e83ef1a8e00d478c4041820e3c54789845b021a006478680051d9a04546fc8153005e0104081804b00c1041e0868de9036e494c787849d01e6041c0a98115807e070a083c0191e1a3cc4279850302923c440bb8df881e70414081804b0d8103a6017924281cb1a3436591f1009903460018a2c80db46f40368e32803300640fb4075800a3c4c1d391bd0d221ccc34686cb01623cc4279841107ce0f9478a8f0f1bd2020475391f1018a3b3200cc001009a036c74980dd1d4e061c03a805300320d0c7898005000235e46bd80cd072e0ebc1d68df91e2202c48de868720ca1edc8f48f1508b20ffc0b180ad1e3209240af40cd81b63a4c06e8ea7030e03447898f3109e60014011811320da3f3c364868d23e23b347e88df902fa46f2064cf3109e6001403587c522261da2014c0291e2103068de80b102b9022e6fc800500bd01b600086a280d700041ee804d8d4638ca020c4f90932490a011c45908b60e341ff8f14801b13dc78a83ff09d10026004891d123d00262ad80c8800b022c76680231bf23c4c09e8e6d000a000409581ad00120412002c08b1d9a0014788812b0002003420e81ae801b022c76680051e2204ac0008041082e365c1ab80051e22022c76685031e2a13cc0118df9026e3c4c09e8e6d1652116435780db001a38cc058805102563c2c9348af9049a03042588fab1d4e06cc787404181163b340028f1107e60332011c0051e220ec40118f13000a3c440958001246a01c47368013000604c408f8e930926048c6a28250804704ac01180571cd900d61318f088047022c7668f1302623ee4749400d81163b341e2800c800b00141e2800501163b34006c0410f1e39b2002c0051d260034786808b1d9a3c4c09b81311bf239b41d78fd0800b008c095808b1d9a048c00c8d7b024e000400180050359008e0068f0d025600040118121208e004c7368f13027a426c6fc40239c6600d4011404180da37e2011ce6d032e0b040458ecd025600046bc8d7b035a0c9c19880231e1649a40b3829d1d4e05d43618f0904ae364c8af859505c100d60068f0d032e022c766812b000235ec3dd8035068e0d248a59178806b01341ab8118805337e41d38f12801b003400fc39b1e2d003671983dd006a003400f802901023c3c19e836100060064008812b0faa041c07a8e6c805337e41ee803501163b340628e4715ce1a2434a84c31a11007e0068df91c661c94014400d9c6600340088041007e3bb47368f170a620f7401a808b1d9a031400f872106ce114c789401f87ba02d40458ecd02561cc420884f323f9003671983dd006a02d478b82131dda14c40068f190b9a01ac39887210eb60d9c2b7848b1e2500360458ecd1e2e1eec095800100e2031471982131dda007c298800307ba00d42028d791af6465c07286d10e4237dc8e383670676003478781d503ae0f4c07a8d891cda058c22f40e587ba02d434b873103d63422062c3e907ce3c648cb8f14803f1eec000801f07c60fa41eb8f7d151200ec78c401f81163b3478b853107ba00d405a812b018a007c2799154818b022c7668003025600040d784f30822392c3988e6d0e4203cc1b340af96223c52045c08b026902861ee869a8117022c736813b1e25022e0ad8df90256036c001877680af000c08240338006041a014c691238900060f080011e2a032c76680cf1e2213ec1f381d1015e06e4208872f0d2a015c045803300523bb404ec2131bf1015e04e8e6d01963b3402b817103e902760678f1100023c540658ecd09f60f9c0e880af006205ec00f8f0d013a3e6c045409d80ae033c78880a507b2344c787406d827a3c4a02bc00100da17fc25881e100da0ba478580e902ce0bac78480011e2a06440678f1107ce02bc06580c71d9a37e4028809d1f29007e1ee8f9b1a1100060e880cf1e2202840008f0d018e37e4062801f0d121a5402b8d0903c1015e0f080011e1a074406780a1018e03146fc801f0d0e1c64766806d1e2205c409f8ea71e1e03a40b4849d1bfd00060ed80a11d9a033c7888057018a000474981811e2613fc08a868d0d221b2c39986b301ca3c3c0f0813f82f605ca072c0cf1e220f940f1400180ae0284000806d01ca048c0aa806d0002039409482931d2d028605080a501462c8a062cdf9000201b42fe85f51af235ec09589e3026d030678981e9026d00060678f1108b2030478680c5018e37e43e2868720ca1c642338f131d2600048f48f0b1d4e1f347369253093a12ac6ff8f0e818b04fc0628ecd08ce04d678981351d2504fe6fc8467026d030622c80cf1e2203041f28f0f08ce3a4c0638df9026e029405180a1033a37e408a868720ca1d748f480d11bd23a9a08acdf903a243da060cf13018201b40d38df9022a04fc09b813d1d9a0b2c3578e6c834f01b4050804306860a84844901e822b03040368df9034e045474982cb01ca06f40fbc04d0387000c0844115834e3b340e880011f9e1a3487b4001834e3b340c0845900da07440678f11015e04543ae91e9058200047538d55064e070a0d3c45900da074405280a309ae38cc8de868720ca069c74991e905d2) (ReplayFast.packedGroup 6 0x37e40b28067a386053a00fcf1302fa02dc00c8e6d00563c54000805907ea355c78992430d121a542688e3302f6022400f83d280b33c540058e33000201ec1ff8b1680af3c4c00c839707323644786804981d6053a005c0191cda05ec00540479bba019c6ff40298f7600042e68fc31e31009e7888df9017201440008e311e1606340628d971f2a3c22009c0131c66009c01e8056804f011c78a80131c660edc0148026808f004c7198001012a012478680131c660014000823500b2005c01e8047219637e47768571193a09241108f0903760874370868b0f8a009e0138f1080b3004c71980578002416a024c01300da38ca022c43d1e1900a66fc80b90089004e78980191cda00c40098ecd016605ec046800b1e2a00a475384ab1f2e3c3422991bf1d2604b427985c28053004c76680191cda05ec0058f1301aa05fc02b86ab0c32012478686c71f2e414c4ad4013876e01640458f15000232741fd8df91e26020400c834b00523a9c2558c9102d205ac8df80130452054433e811c80530d2c05880191cda05d423f806b00523c3202cc0011af235ec02c83f91e2600647368f11001605d475380991d2602bc05a83e708b601ca04cd1bf1f8e1f9c7dc408d876e022c00c8e6d000235e46bd817b001601661d88058811737e4058804480b30d2c1fc8fd3161e1af47738fab0852109c1a885230aee45cc270860105d61dca013c0011af2009c1d88098804f3eac1a583f90d7a030c21386691b7e067c01380fe808b3c3c0228df91e263c441d380191cda0014015805b0d221ccc27b83e700663c5a022c0191cda37e4015800500020fc40228427072e016c343872724e60fc4000842b1e26006473680051e1a114c77380591d9a055427c88ee80b315c42e58081000202b412485b71e320fbc2d8865b1c623c2a022c4f307e213347898081003239b46fc802b000a000402c86870d1a419439a913b1d26022c78683a108a6125424d84591dce3eac1a589171e2e148c0768d35161a0112045c3f1068a41cc045841d1b7e211428e836c811700041d690c881073c5c0418df901160852041c2350016020c1d9821307a6301c13390768117007c03ac3ab1e25007e04e87bb001600647368031000a46f43b28689046a40f400f8ea701aa03e4152821b1a5201d2027d0710b0d007e027801f20c201d629d83ad06860fcc8b18fa0803f00041fb825d1289002e0058f11003239b40188005003e00a404580751bf1022e005801f00860ebc567401f8016001400c8e6d00623c447898f0f07b2007c4708df8803f0e9c060400b9e223c3400f8f111e1a001400c8e6d1e26342434b86ab016a114c676800b014101ae0408005237a3eac922849d00d63a9a03ac3df018101b6000843c809b2f3c0974029805201b47898df9009a07247884029872e01d41cb834507f23f4c58780011af235ec77383510a4607040148f11219242b41b64029880a0e5c91d802880e701cc00c8e6d000a0004069818f1a9609244a2407591a61af2036c3970d7a000478983a71e223e5c2559173174901ae00c8e6d02ea035434383b902c2062c0c48f151e160fec7184049803239b40b780d5000a3c4c0248ced1bf201347864057803239b406a817f0d7e058424e8faa809b0d140e54049803239b40bf8cb71e22012405b91c108fe3c548e18f0c809305fc00c8e6d01aa3a4c0248df9016e129c23f86bf1e1a058424e8f968093064c00c814f1d2639b406a800502ca3c3467686a720ca47a422c8d48808b45cc25883950be6155a020c3d906de012471940338f76000420a85cd19563c62017c7c5222603c200cc00100323c340198e9301b600bc788806b1c2637e403a80c91c660f9c1f2807b008a40948e58f151e1e3edc08184670696077c692402f805e00cc74980191e1a3c4c7098df907420102017c3f300663a4c06d8d791af600bc068838d1fa6119470987bb00ad00be344871f00323c347988001072e0ec420e8df90d463c5c31f802f1c66013419d834b06fa3c3c1ed8c1f06c501363dd83b100663a4c06d8d791af601342ff85f500af3ff410a404d876237e40008f310d4638cc05887bb00a21a34365868b0d0e0fcc0198e9309e600140268ecd23e23a9c758834124c609240368f1500ae491c2568f0e80db119c46c82d90c4e10c202bc0331d263cc4931824906823ac400087bb009a3b341d88df90d4638cc058807300a23c5428584af030a19443368ee720fe08a41f78c1905da1ec478c404d87e62ca405686af0286140c282898308d20c64169403380323c347898f3109e60014000803301ba3a9c036804d1bf200bc02b8f1101161a1c34690650d961edc78a85030d463b348f88e3280af01346fc803301ba3a9c00c8f0d000a35e46bd80c90f8a0fa43438f1920ca058c22c91e8809b00cc02b806f00020084066804c80db0064025cf0d007f3c4c01ac39f1e2d00ce00c8f0d1e2600cc1d0804a806700d47538033007e012e08a8df8807f3b3400c8f0d1e263cc4279800500020394074403380323c34798800100963c542818f1100d600cc6fc8075009900ce01f81490065012e01a8ea71e2600143db8fcf0d1a01046fc814900ad0106002806c806b014c00c8f0d1e26041c78a845b031e01040db80f3029237e401a8f1107ce032201ac1b724a603cc0a48df91e62))) (q (q (ReplayFast.packedGroup 6 0x65477680010e3e0d841ed8d511c65007e0068df9003e3c340138021003e3c3400680071d9a004c78780191cda00140008f1308a623540a8846900460f6c719802f07aa33dc788402f9a862ebc0488060804700840028019003e39b47868f1308a6235400681510236004c78780231e2a0fac19e8df900560d84019871c8047008400f8f0d001a37e400c8e6d000a119c0a880231e2500860038ecd005e3c4401880211e2a140c2774031803e012a013c3a11e25008600c8e6d001a37e4015800500be004c78783eb0062009c1c68021003e3c3419e868700671c641e08d5f093a05a47534031804e0e3400b801f1e1a004c787800107b6416c719402f80263c3c00f8f0d001a37e4002839d0f8a00bc343868909e61c640238dff0f363c52013c01f1e1a00346fc80131e1e00141f983ff1e223c541ce87c5005e345c34384cf00d1007e00c8e6d001a37e401580131e1e00141a1801f08b238341c68f1107c60ffc05c8f151e260e9c27b805b0d221ccc0208410803f00346fc80011e2e007c78880271d2610f47198075003239b406987bb001a37e400291bd0d0e419408987cd031e3c2c6998f14804f3e8470683f31e2e1eec1a1800d1bf203ac03a91dd004e34a47858f151e32458c32d851b24a22f9c04f8bd6804f0fcc3dd80071c623b3200fcf17003239b40068df90056004c787800507ca02e41d4805b0d221ccc00f8e9301d600cc0a38f14803f00140068df91e2e0ea400c8e6d005602e402d868720ca1a2c20287bb000e3b348ab818f1e2a0ffc013400d91c23c4c00f8f1100263c3c00c8e6d000a3c3401c833d07320f5422983611b1e1c74391849d0e321cd41e185711e2e024c24d849709e61164006401f876222e400c8e6d1e263c3422983b107e6000478b842d073e000c5d7809301da1a7c04f8bda80170f6405f8e32800f000400f800b1c66011400f800b1c66001c78884fb00263c3c002802f078a37e200fcf13003e3c340098f0f003239b4003803d1d4e010c03c83eb030a00c402c8df9006a00fc24e8eb08087004c7878079003e3c3400383eb030a00c402c83b11bf100fe0098f0f00f2007c786800707d606140188f1300b237e41d88f13003239b40098f0f000e007c786803d1d4e01e41f58185006201646fc833d006a010c24187451bba00fa021c4cd002635e46bd84591a6a0fcc6838393069a35042578e56807f01cc1e0403d81aa05bc25486191a3208ba018c24900024932011c4530742235200fcf130046001c0c2800509f200c40d180b3003d00c6363869509a2006473680231c66020c1df4023803239b40bd801f89a238ca003c19300263c3c00c8e6d1e2a3c4c00383e51e2200c400f8df90056490c3439065007a3c341d680eb06863a4c01191a8807b064c78a80131e1e001c1f28f1107da3c640188f13003239b400f8df90056490c344871f08a60cf41b083db1c6601ec694401f83263c540098f0f000e0f9478880311e26006473683b1003e3c34229803508ce347c68386d900423c5c5d780ed025100d600c8e6d1e26114c0c980131e1e0014749814f01a6364403b8e3280633c4c00c839702fa37e400f80351e19007e0248164800f3c4c78a8193000e05f46fc801f1e22002c02b8e32803f3c4c003817d1bf20e5c78a81930032007c0218f0c803f3c4c01a800780623c6400f8f0b03063c4c78a80131e1e01e400c8e6d0002001c6fc802b016e00fc028400780623c6400f8f0b1e2a00040338007007a00fe3ec824c800f3c4c78a819300263c3c00c8e6d00a6001c749806b1e22002c719803f1e1a114c1ea807c80d7014c7498f13003239b48e183b11e1a114c40e4067817602cc788810b1c6500f678a80311e32100c00f8f0b0306004c7878079000243843ac86950d8a00f4719807b0a8500f60c180191cda00140bd800b077e068411a832717b100c600f8f0b03063c4c78a819300263c3c03c80191cda095401e8f0d00da38cc01880b30016019c035805180a20222033c0191cda01b4719817b016600f4786801f1e1609540c18f131e2a004c7878079072e019c6fc805120fe129c0758e9280cf0e5c0368e330016006401e8f0d1e2a064c021c0010086019c0384089a04e490a036c03d00da3c3201fc3af01d611d201ec01f1e1609540c18f1300263c3c03c80191cda114c02c8df9007a014c0038e93007e01f41ea8f110762207203ec0131e1e0cf400c8e6d007200141b0871d0e461c6426f83c101f612740b78eb11d4d01de1ed8746807b3c4c01a80131e1e01e4789801f1e16060c12a80591bf20064736845306aa01dc05d80b31e2238cc01e81591e2e0ec41098eed0a8e48ca03bc0131e1e01e40c1825500b237e419e80191cda114c01c907f0e420d84039c3db078a38ca02cc051074202dc81380e8803f3c4c78a819300263c3c00c8e6d000201641fa8d571e12007c786803908a60cf40398df902aa01441d080b701d21a1c344868b0e321c7c1b083db1c6601ec6908f1900ee0f1c0bf8181093a3a9c749902b01c60cac0904073803239b4789801f1e1a114c78a80131e1e001400080731e3202f46908e3300fa0f6c3a380d51d4d01ce00c8e6d003e3c3401c8f15000201641fa8d571e12064c0098f0f049e34cc03e807b1d4e1ed471987a307b61dea00fcf1500b2064c00c801f00d7) (ReplayFast.packedGroup 6 0x19343298cf9007204e44fd803c8017032c6d8800b012600141c080cb0076180c6d8800b012600141f180ab072e17240228001041a08446b68cf9008e0a0421081b51b4a13cc84880b92226015a022c54b080236d2002c5e90bce2a247be80ad21320014028400b8bd2194c8b086030c0e00ec6d880cb001a181432a864d015a012c5828055009e011400580091b5a369401e811716523b4c68d8d3b006a099434083dd1b3d015e20a84110b9613148f5404f814a02ac2f486531a52013a02ac5e90ca6441a025c0a5038d01162f5820a80770034037803b1e6202940558417130a0214499403b808a17a42f385ed0ca63cc4907921700760f5c0d2825321320b4c007403b9e62485c907804507ae17a42f385ed0caa180c3298287034a00ec12990991b2e00140254045951209bc0228f8b106d01166d88281001a0e0430285eb122e0ffc25782911b5900e60228d3a801b003401c838b010d01261cd8d9e8027181432a864d0c06194c3038012801b00e40a0800d0072127c0298faf00920152029c5e90bce015a024c49f0bd2179c0678d2922920a1a006c00d00a609ac191400d8072014c13b826b00b2366c301805d1316017c031804907061814301800c809319542f68fdb0092016a031c6050c06018c5c0405f8c062db41868c7280b7181402d405d9b3618142f6800f0bde027c6fa405b89960db41ae8d9e80b3194c02c800f0fd60eec41a40598c06366c2f6865515da262c5628af101de2ba42d18f311b6a12e4756824115a1014e01c85e90bce014c053805781560012029c053028200e2029c0390bda014c0658205201e06b2029c0390706014c02ad21d1e61014e0678273015210a2028c5e90bce17b432a86030ca6096c12b916104ba012e16982ed13160a3c6e140478c06181400586550c9a194c3038105007900e602386050c0636c401c87bb00961582022ccf90266356a01ccf31008a00e2024c27704d6319201cc4590c0e041401c40458c0601242e480470c0a36c415586130ac21eec2f485ed0caa194c0d4920f06fe354c6cb8fad07ae16241768cdd15221fc4022404b86fe2a22024cdb1008e18142de91ea808f1eec141827104e6206a021c615061e1ae2020c0ed00a900c62e889c0805f277403787f2800f001c017864505361814313809b1b5d00be00381bf005e1e0c3768031004e035a018c031037e00bc3c186ed004a073485b8b07000e146c302862709720aa458582890c8618042238dae806306fc01787830dda00940e690b7000e3cc426282a900222bf458f85df24e2102a017c0ed0f0a00c4017860f133500c6017860d01da18dc3c2804100621cea020c0ed0f0a010407686370f0a18b41c184808083408407686370f0a09ec1c1816c806300bc30680ed0c6e1e143b58c6704f63fda00fc1cd01da00c4374876f003d00c6142874d00620aa201cc0411b510036212836d012e005479f40078a36181431387bb001a001c29f8649040a45141be89dc800f189c00683af03f60da400387bb06d6422469f80ed0a36181436c803913b9003600380ed0f76146c302862722d6010c8588dd3121a38841b4864915420ebc01c8801040e055c0e24007a0ce36cc28d86050c4e0df42aa9145000e164c91289ba800f36cc313851b0c0a419c2aa914506fa00347738f4d008e3d4c02483af042a412411e80068093146c29f90b11e86193c4ee83d506be20ba023c3970a3614bc1d883ad1c0e42c431e8f43011e017201cc0e701be37bc0a88a66801b011c28d80251b661814313837d0aaa451400189dd001a00e2023c51b004a189c2ab8535041e011c3028039076a164c91286e306d6066c4458faa808f0eb434f8038808b2e2c5c6898b15f6281468e8b8680870d7c3278dd280830534696403f843e3d9a009c10500250036912800c8027004c01ecd2d1a5e196201ccf31007a00e445f403d80c2174c27e81cd0a2a086201cc0110ba613f410b83ce806b00e42b280350cc100e601c81ef021e321a01cc55b0abe07bc01ac10f10d9002e0048003001603d41b98c570fb900260048923123215942e4403383620092018c5df005f03b4319402d861e422a015c571042d00a6016819880471844682830d039a008a013c21f216d008e0a5902c804318cc3c187890dce19fc00fc239146e174200dc9dd0049004e128809f10a1004600887a90026165c3b381e5095e138c8c88f7c8033257c1564013802600445cb40138032165c3348013015213c200cc4e50f663df2009cd631aca3f12008c5970cd2004428187bb2429001e1608f531c0e3d5471f8f2300020e9c00340118b2e3b1c00881f90032004c20d87bb1c6100662cb8605209e3e9a009c2090022165c3348507083a106c00980190356006c001904304f241dc1819005128a3ac47de401b803206ac2cb80110cd2141c20e80130c7e07fa00cc335041206b2009c1f9149d00460fe922511a21b8a006c01b00fe004404081f10b2a1632005d2110201001e57791c4800b028c12e91a68003004c78780071d9a007c0008f0d075a3c440058005001a37e400f8397003239b401580011e1a0eb478880b900b61a4439980131e1e0f9478b8f130822104c27b80291e29000600f8397003239b40068df90056001409280191cda3c4c2298005001a37e40098f0f067a007c01583971e2e)) (q (ReplayFast.packedGroup 5 0x1c07e84ed1dc2121c2658369005216ea003c00b0011001627e8009037e00143c287830dda00fc00384fd000a000426380030c1600240068025005e24d2006c1bf0002131c0048003004a007c31c4007801200441e74005801213f400081bf0296073407684c7098a258c682897c8007024c00481bf000600940e690930b59000e00284fd00120044001886301261e143c4867f04661744015859f20ce2cf2001c4fd01261e143c186ed00060022002c4fd01261e143c08f830f061d7c3768001001200440df8645053601840e681dd03da0ab407b84b9000a001c69f85d3028a0912003c7850f1219fc2208449000e1f1c11987ca8017088c0df4003804e06fa000c4fd0012003c38080130b260004004800f0e02004c00e8025039a000c00881bf00321bac7c182030016076401685ac801700240088013004a06c428e8593100e06fc00480110026003c3808003003a00940e680190c5a1bcc3c68203051a06c42c98ebb1ffe1bac84f86f51f0648942798029001a12741c180e105fe0a9c264800a8027003c3808009037e024c3c287830dda004c01281cd216e00540e980170ff900560048025039a024c3c287830dda06fc7b385ac8027002400880370b82024c7ae400f8012004400980930f0a1e0c3c487810ebe19fc7c1800f0bf6146c01b80230042318c63481450009003e193800f001200c40039067071208fc1c580150b8a029c00d4031806e0f3c011c09320c5008625e80308027002400880230bc6002401281cd0c1603b400984c9039e00844e04023804606fa004c009117d00667b390b7003100be0e68020805306ac0174017862a0bdc4bb80288013000c00485368003000489e401580022f32009cbf50042282a006c02500661a7c0ee804c8017185c1878ff9008642bc32f80d9058d0026020809e800b26945f584c9136d0006006800109960014005801304ba36c420090f9002a33fc1398008802b003400980011f26005c20080c700e200542ea91a0802b3694000800d0026100487c8db10092132a009c01300020034302864d0c06194c08885611b61004e2f485e70aae194c2f4800d00021af42c3800b0c0a180c1088d0b01260db400a8cfe80171814000836d0996002c1d5881e801737241d18dde80130e8c1cd8d02800b17ac0bc40018f76180c01d8db10016003400980090072031c1088001006a17240228004806b003401d800b1b62004c00480390c0a17a4326865301da024c09391611a7648e40258034801300ec302864d0c06299c004809304e20a0c0f940138016180c01d8db1001a00f401c8a6701da004a01ec053070248e201ccd5b0caa) (ReplayFast.packedGroup 1 0x1e6218fc250800903ce3cc40048003000a01942d680090006001401281cd244a13f43058001037e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28039 : (runProg 6 (evenMask 217) (s28039,get4 s28039 0) p28039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h78 h79 h84 h88 h92 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s28039 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4396,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z948 84),(R Z5221 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5722 u102 102),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2964 121),(R (R Z6843 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4746 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5411 u127 127),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2253,Z5798,Z2253,Z2253⟩,⟨Z3337,(R (R Z7168 u108 108) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z487 u78 78),Z4870,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u126 Z1544 126),Z5526,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2488,Z6008,Z2488,Z2488⟩,⟨Z3593,Z7538,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z710 7),(R Z4982 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 Z1797 99),Z5641,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2755,Z6432,Z2755,Z2755⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4485,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1053,Z5304,Z1053,Z1053⟩,⟨Z2075,(R Z5741 u102 102),Z2075,Z2075⟩,⟨(R u121 Z3047 121),Z6911,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4796,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),Z5441,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2299 46),Z5820,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3385,Z7298,Z3385,Z3385⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z4893 u127 127),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z5550 u106 106) u127 127),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u121 Z2542 121),Z6084,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,(R (R (R Z7648 u28 28) u92 92) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z779,(R (R (R Z5002 u78 78) u102 102) u106 106),Z779,Z779⟩,⟨Z1833,(R Z5663 u106 106),Z1833,Z1833⟩,⟨Z2826,(R (R Z6546 u28 28) u92 92),Z2826,Z2826⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4584 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1114 88),Z5357,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u121 Z2121 121),(R Z5761 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7000 u28 28) u92 92),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z4816 u106 106),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1341,(R Z5468 u106 106),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5846 u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3446,Z7369,Z3446,Z3446⟩⟩,⟨⟨(R Z569 u28 28),(R Z4932 u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1680 u35 35),(R Z5580 u127 127),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R Z2608 u116 116),Z6212,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3742,(R (R (R Z7744 u28 28) u92 92) u108 108),Z3742,Z3742⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5018 u78 78) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z5682,Z1893,Z1893⟩,⟨(R Z2872 u127 127),(R Z6596 u116 116),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4716,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1169 71),(R Z5377 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2213 u35 35),(R Z5779 u106 106),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7072 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4847,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,Z5499,Z1464,Z1464⟩,⟨Z2428,(R Z5867 u127 127),Z2428,Z2428⟩,⟨Z3521,(R Z7457 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z621,(R Z4953 u78 78),Z621,Z621⟩,⟨Z1734,(R Z5609 u106 106),Z1734,Z1734⟩,⟨Z2672,Z6328,Z2672,Z2672⟩,⟨Z3805,(R Z7772 u108 108),Z3805,Z3805⟩⟩,⟨⟨Z897,(R Z5039 u78 78),Z897,Z897⟩,⟨(R u46 Z1942 46),(R Z5704 u127 127),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z2946 57),(R (R Z6696 u108 108) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4313⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4412,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z961,(R Z5257 u127 127),Z961,Z961⟩,⟨Z2041,(R Z5727 u102 102),Z2041,Z2041⟩,⟨Z3018,(R (R Z6847 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z268,(R (R Z4750 u78 78) u127 127),Z268,Z268⟩,⟨Z1235,Z5424,Z1235,Z1235⟩,⟨Z2257,Z5804,Z2257,Z2257⟩,⟨Z3352,Z7179,Z3352,Z3352⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4874,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1557,(R Z5533 u102 102),Z1557,Z1557⟩,⟨(R (R Z2502 u108 108) u110 110),Z6020,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3610,(R (R Z7568 u28 28) u92 92),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z719 7),(R Z4987 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 Z1805 99),(R Z5649 u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2767,Z6448,Z2767,Z2767⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4524 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1064,Z5319,Z1064,Z1064⟩,⟨(R Z2079 u102 102),(R Z5745 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z3060 121),(R Z6928 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4800,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5454 u102 102) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z5828,Z2310,Z2310⟩,⟨Z3413,(R (R Z7333 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4898,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5559,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6108,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,Z7659,Z3663,Z3663⟩⟩,⟨⟨Z802,(R (R Z5006 u78 78) u102 102),Z802,Z802⟩,⟨Z1837,(R Z5667 u106 106),Z1837,Z1837⟩,⟨Z2836,(R (R (R Z6554 u28 28) u92 92) u108 108),Z2836,Z2836⟩,Z3996⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4620 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z5362 u127 127),Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z5766 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3197 126),(R Z7007 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4825 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1365 u28 28),Z5479,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5852 u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3471,(R Z7394 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z583,(R Z4939 u78 78),Z583,Z583⟩,⟨(R u65 Z1695 65),(R Z5586 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6232,Z2613,Z2613⟩,⟨Z3756,(R (R (R Z7755 u28 28) u92 92) u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z856 65),(R Z5022 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1911,Z5690,Z1911,Z1911⟩,⟨(R Z2877 u127 127),(R Z6614 u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4732 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1175 71),(R (R Z5381 u106 106) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u99 Z2235 99),(R Z5783 u106 106),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u126 Z3304 126),(R (R Z7085 u28 28) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4851 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,Z5504,Z1485,Z1485⟩,⟨(R Z2449 u79 79),(R Z5872 u127 127),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3530,Z7465,Z3530,Z3530⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4960 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1741,(R Z5613 u106 106),Z1741,Z1741⟩,⟨Z2680,Z6348,Z2680,Z2680⟩,⟨Z3825,(R Z7785 u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u84 Z904 84),(R Z5043 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1987 7),(R (R Z5708 u102 102) u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z6725,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4440,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5268 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2052,(R Z5732 u102 102),Z2052,Z2052⟩,⟨(R u57 Z3022 57),Z6869,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4775,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u57 Z1248 57),Z5429,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2261,Z5809,Z2261,Z2261⟩,⟨Z3359,Z7209,Z3359,Z3359⟩⟩,⟨⟨Z514,Z4884,Z514,Z514⟩,⟨Z1574,(R Z5539 u102 102),Z1574,Z1574⟩,⟨Z2507,Z6032,Z2507,Z2507⟩,⟨Z3614,(R (R Z7592 u28 28) u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4992 u78 78) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5654 u102 102),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u126 Z2800 126),Z6476,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4556 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1074,Z5340,Z1074,Z1074⟩,⟨Z2083,(R Z5753 u106 106),Z2083,Z2083⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6942 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4804,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1320,(R Z5460 u102 102),Z1320,Z1320⟩,⟨(R Z2344 u110 110),(R Z5834 u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3425,(R (R Z7356 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨Z550,(R Z4903 u127 127),Z550,Z550⟩,⟨(R u88 Z1640 88),Z5566,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2576,Z6152,Z2576,Z2576⟩,⟨Z3691,(R (R Z7735 u28 28) u92 92),Z3691,Z3691⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R (R Z5010 u78 78) u102 102),(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨(R u99 Z1851 99),(R (R Z5671 u106 106) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2849,(R (R (R Z6562 u28 28) u92 92) u116 116),Z2849,Z2849⟩,(R Z4056 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4644,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5367 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2149 46),(R Z5771 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 Z3203 126),Z7026,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z387,Z4836,Z387,Z387⟩,⟨(R Z1388 u92 92),Z5486,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2403,Z5857,Z2403,Z2403⟩,⟨Z3491,(R (R Z7444 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4944 u78 78),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u65 Z1703 65),Z5591,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u99 Z2651 99),Z6260,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3776,(R (R (R Z7759 u28 28) u92 92) u108 108),Z3776,Z3776⟩⟩,⟨⟨Z882,(R Z5027 u78 78),Z882,Z882⟩,⟨(R Z1921 u102 102),Z5694,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),(R Z6660 u108 108),(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩,Z4224⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4737 u78 78),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5396 u127 127),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2245,(R (R Z5787 u106 106) u127 127),Z2245,Z2245⟩,⟨Z3317,(R Z7116 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z452,(R Z4862 u106 106),Z452,Z452⟩,⟨Z1497,(R Z5508 u127 127),Z1497,Z1497⟩,⟨(R (R Z2453 u79 79) u127 127),Z5972,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3568,(R (R Z7525 u28 28) u92 92),Z3568,Z3568⟩⟩,⟨⟨Z654,(R (R Z4968 u78 78) u102 102),Z654,Z654⟩,⟨(R Z1761 u102 102),Z5619,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2719,Z6384,Z2719,Z2719⟩,⟨Z3829,(R Z7812 u108 108),Z3829,Z3829⟩⟩,⟨⟨Z915,(R Z5048 u78 78),Z915,Z915⟩,⟨(R u71 Z2007 71),(R (R Z5712 u102 102) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z6758,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4468 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R Z5291 u127 127),Z1032,Z1032⟩,⟨Z2062,(R Z5736 u102 102),Z2062,Z2062⟩,⟨(R u57 Z3032 57),(R (R Z6891 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4789 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1271 121),Z5435,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2267,(R Z5815 u127 127),Z2267,Z2267⟩,⟨Z3378,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z522,Z4889,Z522,Z522⟩,⟨Z1584,(R Z5545 u106 106),Z1584,Z1584⟩,⟨(R u57 Z2521 57),Z6056,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3620,(R (R Z7596 u28 28) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z771,(R Z4997 u78 78),Z771,Z771⟩,⟨Z1829,(R Z5658 u102 102),Z1829,Z1829⟩,⟨(R u126 Z2813 126),Z6492,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4567 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5353 u106 106),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u57 Z2097 57),(R Z5757 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6995 u28 28) u92 92),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4811,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1337 u92 92),(R Z5464 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5840,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3437,Z7364,Z3437,Z3437⟩⟩,⟨⟨Z557,(R (R Z4926 u78 78) u102 102),Z557,Z557⟩,⟨(R Z1655 u92 92),Z5574,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6188,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3716,(R (R (R Z7739 u28 28) u92 92) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5014 u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1873,Z5677,Z1873,Z1873⟩,⟨Z2857,Z6580,Z2857,Z2857⟩,(R Z4072 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4672 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5373 u106 106),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2189,(R Z5775 u106 106),Z2189,Z2189⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z7058 u28 28) u92 92),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4842,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1392 u92 92),Z5495,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2413,(R Z5861 u127 127),Z2413,Z2413⟩,⟨Z3503,(R (R (R Z7451 u28 28) u92 92) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z602,(R Z4949 u78 78),Z602,Z602⟩,⟨Z1723,(R Z5601 u102 102),Z1723,Z1723⟩,⟨Z2667,Z6304,Z2667,Z2667⟩,⟨Z3789,(R (R (R Z7766 u28 28) u92 92) u116 116),Z3789,Z3789⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5035 u78 78) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1928,Z5699,Z1928,Z1928⟩,⟨(R u88 Z2924 88),Z6680,(R u88 Z2924 88),(R u88 Z2924 88)⟩,Z4284⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4742 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u88 (R u84 Z1221 84) 88),Z5406,(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,⟨Z2249,Z5793,Z2249,Z2249⟩,⟨Z3326,(R (R (R Z7133 u28 28) u92 92) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z461,(R Z4866 u106 106),Z461,Z461⟩,⟨(R u126 Z1533 126),Z5516,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2461,(R (R Z5990 u28 28) u92 92),Z2461,Z2461⟩,⟨Z3575,(R (R Z7530 u28 28) u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u46 Z661 46),(R Z4973 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u99 Z1792 99),(R Z5631 u127 127),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6410 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3835⟩,⟨⟨(R Z942 u20 20),(R (R Z5055 u78 78) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2960 121),(R (R Z6808 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4397,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z950 84),(R Z5237 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2023 71),(R Z5723 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z247,(R Z4747 u78 78),Z247,Z247⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5415,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2254,Z5799,Z2254,Z2254⟩,⟨Z3339,(R Z7169 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4871,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1547 u78 78),Z5529,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2489,Z6010,Z2489,Z2489⟩,⟨Z3594,Z7540,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z713 7),(R Z4983 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 Z1799 99),(R Z5642 u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2758,(R Z6436 u108 108),Z2758,Z2758⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4492,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1056,Z5305,Z1056,Z1056⟩,⟨Z2076,(R (R Z5742 u102 102) u127 127),Z2076,Z2076⟩,⟨(R u121 Z3048 121),(R (R Z6922 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4797,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),(R Z5444 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2300 46),(R Z5822 u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3386,(R Z7303 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z4895,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5551,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 Z2544 121),Z6092,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3637,(R (R (R Z7650 u28 28) u92 92) u116 116),Z3637,Z3637⟩⟩,⟨⟨Z780,(R (R Z5003 u78 78) u102 102),Z780,Z780⟩,⟨Z1834,(R Z5664 u106 106),Z1834,Z1834⟩,⟨Z2827,(R (R Z6548 u28 28) u92 92),Z2827,Z2827⟩,(R Z3898 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4588 u106 106) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1116 88),Z5358,(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u121 Z2123 121),(R Z5763 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7001,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4817,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,(R Z5469 u106 106),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5849 u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3447,Z7371,Z3447,Z3447⟩⟩,⟨⟨Z573,(R Z4935 u78 78),Z573,Z573⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5583 u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2610 u116 116),Z6216,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3750,(R (R (R Z7746 u28 28) u92 92) u116 116),Z3750,Z3750⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5019 u78 78) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z5684,Z1894,Z1894⟩,⟨(R Z2873 u127 127),Z6598,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4720 u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1171 71),(R Z5378 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u99 Z2226 99),(R Z5780 u106 106),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 Z3301 126),Z7073,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4848 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5500,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2429,(R Z5868 u127 127),Z2429,Z2429⟩,⟨Z3522,(R Z7459 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z623,(R (R Z4955 u78 78) u102 102),Z623,Z623⟩,⟨Z1735,(R Z5610 u106 106),Z1735,Z1735⟩,⟨Z2674,Z6332,Z2674,Z2674⟩,⟨Z3806,(R Z7774 u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u84 Z901 84),(R Z5040 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1977,Z5705,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z6700 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4416,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u67 67),(R (R Z5258 u102 102) u106 106),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2042,(R Z5729 u102 102),Z2042,Z2042⟩,⟨(R u57 Z3019 57),Z6848,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z269,Z4768,Z269,Z269⟩,⟨(R u57 Z1239 57),Z5425,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2258,Z5805,Z2258,Z2258⟩,⟨Z3353,(R (R Z7192 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4875 u127 127),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1558,(R Z5534 u102 102),Z1558,Z1558⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6022 u116 116),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3611,(R (R Z7588 u28 28) u92 92),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z720 7),(R Z4989 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 Z1808 99),Z5650,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2769,(R (R Z6456 u28 28) u92 92),Z2769,Z2769⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4535 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,Z5328,Z1070,Z1070⟩,⟨(R Z2080 u102 102),(R (R Z5746 u102 102) u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z3069 u127 127),(R (R Z6936 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4801,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5456 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2336,Z5829,Z2336,Z2336⟩,⟨Z3415,Z7334,Z3415,Z3415⟩⟩,⟨⟨Z546,Z4899,Z546,Z546⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5562,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z6112,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3665,(R Z7678 u108 108),Z3665,Z3665⟩⟩,⟨⟨Z803,(R (R Z5007 u78 78) u102 102),Z803,Z803⟩,⟨Z1838,(R Z5668 u106 106),Z1838,Z1838⟩,⟨Z2839,(R (R (R Z6556 u28 28) u92 92) u108 108),Z2839,Z2839⟩,(R Z4012 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4624,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R (R Z5363 u102 102) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2141 46),(R (R Z5767 u106 106) u127 127),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3199 126),Z7010,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4828 u106 106),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1379,(R Z5480 u127 127),Z1379,Z1379⟩,⟨(R u46 Z2370 46),Z5854,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3472,Z7405,Z3472,Z3472⟩⟩,⟨⟨(R Z593 u92 92),(R Z4940 u78 78),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5588 u106 106),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2620,Z6236,Z2620,Z2620⟩,⟨Z3757,(R (R Z7756 u28 28) u92 92),Z3757,Z3757⟩⟩,⟨⟨Z859,(R Z5023 u78 78),Z859,Z859⟩,⟨Z1914,Z5691,Z1914,Z1914⟩,⟨Z2878,(R Z6622 u116 116),Z2878,Z2878⟩,(R Z4112 u78 78)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4734 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1209 84) 88),Z5384,(R u88 (R u84 Z1209 84) 88),(R u88 (R u84 Z1209 84) 88)⟩,⟨(R Z2238 u108 108),(R Z5784 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3305 126),(R Z7093 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4859 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1490,(R Z5505 u127 127),Z1490,Z1490⟩,⟨(R (R Z2450 u79 79) u127 127),Z5956,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3563,Z7474,Z3563,Z3563⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4962 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1754,(R Z5614 u106 106),Z1754,Z1754⟩,⟨Z2683,Z6356,Z2683,Z2683⟩,⟨Z3826,Z7786,Z3826,Z3826⟩⟩,⟨⟨(R u84 Z905 84),(R Z5044 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1992 7),(R (R Z5709 u102 102) u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),(R (R Z6738 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4444,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z5272 u106 106),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2053,(R Z5733 u102 102),Z2053,Z2053⟩,⟨(R u57 Z3029 57),Z6871,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4782,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u121 Z1265 121),(R Z5430 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2262,(R Z5810 u127 127),Z2262,Z2262⟩,⟨Z3372,(R (R Z7217 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z515,Z4885,Z515,Z515⟩,⟨Z1579,(R (R Z5541 u102 102) u127 127),Z1579,Z1579⟩,⟨(R u57 Z2509 57),Z6036,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R (R (R Z7593 u28 28) u92 92) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z758,(R Z4993 u78 78),Z758,Z758⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5655 u102 102),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u126 Z2803 126),(R Z6480 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4560 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,Z5346,Z1075,Z1075⟩,⟨(R u57 Z2086 57),(R Z5754 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6961 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4806,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1322,(R Z5461 u102 102),Z1322,Z1322⟩,⟨(R Z2345 u110 110),(R Z5836 u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3427,(R (R (R Z7358 u28 28) u92 92) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z551,(R Z4921 u78 78),Z551,Z551⟩,⟨(R u88 Z1641 88),Z5568,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6172,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3696,(R (R Z7736 u28 28) u92 92),Z3696,Z3696⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R (R (R Z5011 u78 78) u102 102) u127 127),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1857,Z5673,Z1857,Z1857⟩,⟨Z2852,(R (R (R Z6564 u28 28) u92 92) u116 116),Z2852,Z2852⟩,(R Z4060 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4648 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5368 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,(R Z5772 u106 106),Z2151,Z2151⟩,⟨(R u126 Z3204 126),(R Z7027 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4837 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1389 u92 92),(R Z5487 u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2404,Z5858,Z2404,Z2404⟩,⟨Z3498,(R (R Z7447 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4945 u78 78),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u65 Z1704 65),(R Z5597 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u99 Z2656 99),Z6284,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3778,(R (R (R Z7761 u28 28) u92 92) u116 116),Z3778,Z3778⟩⟩,⟨⟨(R Z885 u20 20),(R Z5031 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1923,Z5695,Z1923,Z1923⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z6664,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4739 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 Z1217 88),Z5397,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2246,(R (R Z5788 u106 106) u127 127),Z2246,Z2246⟩,⟨Z3321,(R (R Z7128 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z453,(R Z4863 u106 106),Z453,Z453⟩,⟨Z1498,(R Z5511 u106 106),Z1498,Z1498⟩,⟨Z2454,Z5976,Z2454,Z2454⟩,⟨Z3570,(R (R (R Z7527 u28 28) u92 92) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4969 u78 78) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1762 u106 106),Z5623,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2735,Z6392,Z2735,Z2735⟩,⟨Z3830,(R (R Z7813 u108 108) u116 116),Z3830,Z3830⟩⟩,⟨⟨Z917,(R Z5049 u78 78),Z917,Z917⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5713 u102 102) u106 106),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2956 121),Z6773,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4472 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,Z5296,Z1044,Z1044⟩,⟨Z2064,(R (R Z5737 u102 102) u127 127),Z2064,Z2064⟩,⟨(R u57 Z3033 57),Z6892,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4790,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),Z5437,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2268,Z5817,Z2268,Z2268⟩,⟨Z3380,(R (R (R Z7255 u28 28) u92 92) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z523,Z4890,Z523,Z523⟩,⟨Z1590,(R Z5546 u106 106),Z1590,Z1590⟩,⟨(R u121 Z2535 121),(R (R Z6062 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3627,Z7597,Z3627,Z3627⟩⟩,⟨⟨Z774,(R Z4999 u78 78),Z774,Z774⟩,⟨Z1830,(R Z5660 u102 102),Z1830,Z1830⟩,⟨(R u126 Z2816 126),(R (R Z6534 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4568 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z5354,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u57 Z2099 57),(R Z5758 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z6996 u28 28) u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4812 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1338 u92 92),(R Z5465 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5841,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3441,(R Z7366 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z559,(R (R Z4927 u78 78) u106 106),Z559,Z559⟩,⟨Z1659,(R Z5576 u127 127),Z1659,Z1659⟩,⟨Z2596,(R (R Z6194 u28 28) u92 92),Z2596,Z2596⟩,⟨Z3722,(R (R Z7740 u28 28) u92 92),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5015 u78 78) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z5678,Z1879,Z1879⟩,⟨Z2858,Z6584,Z2858,Z2858⟩,(R (R Z4080 u78 78) u102 102)⟩⟩,⟨⟨⟨Z163,Z4687,Z163,Z163⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5374 u106 106),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2196,(R Z5776 u106 106),Z2196,Z2196⟩,⟨Z3231,Z7059,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z415 65),Z4843,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,Z5496,Z1393,Z1393⟩,⟨Z2423,(R Z5862 u127 127),Z2423,Z2423⟩,⟨Z3505,(R (R Z7452 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z609,(R Z4950 u78 78),Z609,Z609⟩,⟨Z1724,(R Z5603 u102 102),Z1724,Z1724⟩,⟨Z2668,(R (R Z6310 u28 28) u92 92),Z2668,Z2668⟩,⟨Z3795,(R (R Z7767 u28 28) u92 92),Z3795,Z3795⟩⟩,⟨⟨(R u84 Z892 84),(R Z5036 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1931,Z5700,Z1931,Z1931⟩,⟨(R Z2925 u116 116),Z6688,(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4292⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4743 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u88 Z1223 88),(R Z5407 u127 127),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2250,(R Z5795 u127 127),Z2250,Z2250⟩,⟨Z3327,(R (R (R Z7135 u28 28) u92 92) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z462,(R (R Z4867 u106 106) u127 127),Z462,Z462⟩,⟨(R u126 Z1535 126),Z5519,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2463,(R (R Z5992 u28 28) u92 92),Z2463,Z2463⟩,⟨Z3579,Z7531,Z3579,Z3579⟩⟩,⟨⟨Z663,(R Z4975 u78 78),Z663,Z663⟩,⟨(R u99 Z1793 99),Z5632,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2746,(R (R Z6412 u28 28) u92 92),Z2746,Z2746⟩,Z3839⟩,⟨⟨Z943,(R (R Z5056 u78 78) u127 127),Z943,Z943⟩,⟨(R u71 Z2018 71),(R Z5717 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R (R Z6839 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4380 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4399,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z952 84),Z5245,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2030,(R (R Z5724 u102 102) u127 127),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6845 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z259,(R Z4748 u78 78),Z259,Z259⟩,⟨(R u88 Z1228 88),(R Z5421 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2255,Z5800,Z2255,Z2255⟩,⟨Z3341,(R Z7172 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z4872,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨Z1553,Z5530,Z1553,Z1553⟩,⟨Z2500,Z6012,Z2500,Z2500⟩,⟨Z3608,(R Z7557 u108 108),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z714 7),(R Z4984 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 Z1802 99),(R Z5646 u127 127),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2761,Z6440,Z2761,Z2761⟩,Z3860⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4500,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1058,Z5310,Z1058,Z1058⟩,⟨(R Z2077 u102 102),(R Z5743 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z3058 121),Z6923,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4798 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1288,Z5448,Z1288,Z1288⟩,⟨(R u46 Z2302 46),Z5824,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3388,Z7314,Z3388,Z3388⟩⟩,⟨⟨(R Z543 u67 67),Z4896,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5553,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6096 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,(R (R Z7651 u28 28) u92 92),Z3641,Z3641⟩⟩,⟨⟨Z783,(R (R Z5004 u78 78) u102 102),Z783,Z783⟩,⟨Z1835,(R Z5665 u106 106),Z1835,Z1835⟩,⟨Z2830,(R (R Z6550 u28 28) u92 92),Z2830,Z2830⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1118 88),Z5360,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u121 Z2125 121),(R Z5764 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7003,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4820,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),(R Z5471 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5850,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3469,(R Z7384 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z574,(R Z4937 u78 78),Z574,Z574⟩,⟨(R u65 Z1692 65),Z5584,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z6220 u108 108),Z2611,Z2611⟩,⟨Z3752,(R (R Z7747 u28 28) u92 92),Z3752,Z3752⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5020 u78 78) u106 106) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,(R Z5686 u127 127),Z1895,Z1895⟩,⟨(R Z2875 u127 127),Z6600,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4723,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u71 Z1172 71),(R Z5379 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u99 Z2230 99),(R Z5781 u106 106),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3302 126),Z7076,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4849 u102 102) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5502 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2432,Z5869,Z2432,Z2432⟩,⟨Z3524,Z7460,Z3524,Z3524⟩⟩,⟨⟨Z625,(R (R Z4956 u78 78) u106 106),Z625,Z625⟩,⟨Z1736,(R Z5611 u106 106),Z1736,Z1736⟩,⟨Z2677,(R Z6336 u108 108),Z2677,Z2677⟩,⟨Z3818,Z7782,Z3818,Z3818⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z5041 u78 78) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1981 7),(R Z5706 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6704 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4420 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5260 u102 102),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2044,(R Z5730 u102 102),Z2044,Z2044⟩,⟨(R u57 Z3020 57),Z6850,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z270,Z4772,Z270,Z270⟩,⟨(R u57 Z1242 57),Z5426,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,(R Z5806 u127 127),Z2259,Z2259⟩,⟨Z3355,Z7193,Z3355,Z3355⟩⟩,⟨⟨Z493,(R Z4882 u127 127),Z493,Z493⟩,⟨Z1560,(R Z5535 u102 102),Z1560,Z1560⟩,⟨(R Z2504 u110 110),(R Z6024 u116 116),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3612,(R (R Z7589 u28 28) u92 92),Z3612,Z3612⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4990 u78 78) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5652 u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2770,Z6460,Z2770,Z2770⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4544 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,(R Z5330 u106 106),Z1072,Z1072⟩,⟨Z2081,(R Z5750 u102 102),Z2081,Z2081⟩,⟨Z3071,Z6937,Z3071,Z3071⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z4802 u102 102),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5458 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2339,(R Z5831 u127 127),Z2339,Z2339⟩,⟨Z3417,(R Z7339 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z547,Z4901,Z547,Z547⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5563,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2556,(R (R Z6130 u28 28) u92 92),Z2556,Z2556⟩,⟨Z3689,(R (R Z7683 u108 108) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R (R Z5008 u78 78) u102 102),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R u99 Z1845 99),(R Z5669 u106 106),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2840,(R (R Z6558 u28 28) u92 92),Z2840,Z2840⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4636,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R Z5365 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z2143 46),(R Z5768 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3200 126),Z7022,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4829,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1384,Z5483,Z1384,Z1384⟩,⟨Z2401,Z5855,Z2401,Z2401⟩,⟨Z3488,(R (R Z7413 u28 28) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4941 u78 78) u102 102),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5589,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2634 u35 35),Z6248,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3763,(R (R (R Z7757 u28 28) u92 92) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z864,(R Z5025 u78 78),Z864,Z864⟩,⟨(R Z1919 u102 102),(R Z5692 u127 127),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2884,Z6628,Z2884,Z2884⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4735 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u88 Z1210 88),Z5387,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2243,(R (R Z5785 u106 106) u127 127),Z2243,Z2243⟩,⟨(R u126 Z3306 126),(R (R Z7097 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z440,(R Z4860 u106 106),Z440,Z440⟩,⟨Z1495,Z5506,Z1495,Z1495⟩,⟨(R (R Z2451 u79 79) u127 127),Z5964,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3564,(R (R Z7491 u28 28) u92 92),Z3564,Z3564⟩⟩,⟨⟨(R Z651 u79 79),(R Z4964 u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5615 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2691 u20 20),(R (R Z6362 u28 28) u92 92),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3827,Z7795,Z3827,Z3827⟩⟩,⟨⟨(R u84 Z906 84),(R Z5045 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1993 7),(R (R Z5710 u102 102) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z6742,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4456,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5274 u106 106),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z2055,(R Z5734 u102 102),Z2055,Z2055⟩,⟨(R u57 Z3030 57),Z6873,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4785,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u121 Z1268 121),(R Z5432 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2264,Z5812,Z2264,Z2264⟩,⟨Z3373,(R (R Z7248 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z518,Z4887,Z518,Z518⟩,⟨Z1580,(R Z5542 u106 106),Z1580,Z1580⟩,⟨(R u57 Z2512 57),Z6040,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,(R (R Z7594 u28 28) u92 92),Z3616,Z3616⟩⟩,⟨⟨Z764,(R Z4994 u78 78),Z764,Z764⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5656 u102 102),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u126 Z2807 126),Z6484,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4564 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,Z5350,Z1076,Z1076⟩,⟨(R u57 Z2091 57),(R Z5755 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6992 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4807,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1331,(R Z5462 u102 102),Z1331,Z1331⟩,⟨(R Z2346 u110 110),(R Z5837 u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3428,(R (R (R Z7360 u28 28) u92 92) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z553,(R Z4922 u78 78),Z553,Z553⟩,⟨(R u88 Z1646 88),(R Z5571 u127 127),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6176,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3703,(R (R (R Z7737 u28 28) u92 92) u108 108),Z3703,Z3703⟩⟩,⟨⟨(R Z809 u79 79),(R (R Z5012 u78 78) u106 106),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5674,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2854,(R (R Z6566 u28 28) u92 92),Z2854,Z2854⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4660,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5369 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2154 46),(R (R Z5773 u106 106) u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3206 126),(R (R Z7032 u108 108) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4839 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1390 u92 92),Z5490,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2407,(R Z5859 u127 127),Z2407,Z2407⟩,⟨Z3500,(R (R (R Z7449 u28 28) u92 92) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4946 u78 78),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1712,(R (R Z5598 u102 102) u106 106),Z1712,Z1712⟩,⟨(R u99 Z2658 99),Z6292,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3780,(R (R (R (R Z7764 u28 28) u92 92) u108 108) u116 116),Z3780,Z3780⟩⟩,⟨⟨(R Z887 u20 20),(R Z5032 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1925,Z5696,Z1925,Z1925⟩,⟨(R u88 Z2914 88),(R Z6668 u116 116),(R u88 Z2914 88),(R u88 Z2914 88)⟩,(R Z4272 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4740 u78 78) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 (R u84 Z1219 84) 88),Z5403,(R u88 (R u84 Z1219 84) 88),(R u88 (R u84 Z1219 84) 88)⟩,⟨Z2247,Z5790,Z2247,Z2247⟩,⟨Z3323,(R (R Z7131 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z456,(R Z4864 u106 106),Z456,Z456⟩,⟨Z1499,Z5513,Z1499,Z1499⟩,⟨(R u46 Z2458 46),Z5980,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3572,(R (R Z7528 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨Z657,(R Z4971 u78 78),Z657,Z657⟩,⟨(R (R Z1763 u102 102) u106 106),Z5626,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6400,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3832,(R Z7817 u116 116),Z3832,Z3832⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5053 u78 78) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2012 71),(R (R Z5714 u102 102) u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),(R (R Z6783 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4473 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,Z5300,Z1046,Z1046⟩,⟨Z2073,(R Z5738 u102 102),Z2073,Z2073⟩,⟨(R u57 Z3034 57),Z6895,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4793,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),Z5438,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z5818,Z2295,Z2295⟩,⟨Z3382,Z7259,Z3382,Z3382⟩⟩,⟨⟨Z529,Z4891,Z529,Z529⟩,⟨(R Z1600 u79 79),(R Z5547 u106 106),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u121 Z2538 121),Z6068,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3632,Z7604,Z3632,Z3632⟩⟩,⟨⟨Z775,(R Z5000 u78 78),Z775,Z775⟩,⟨Z1831,(R Z5661 u102 102),Z1831,Z1831⟩,⟨(R Z2821 u102 102),(R (R Z6536 u28 28) u92 92),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4571 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1103 88),Z5355,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u57 Z2100 57),(R Z5759 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z6997 u28 28) u92 92) u108 108),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4813,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1339,(R Z5466 u106 106),Z1339,Z1339⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5842 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3443,Z7367,Z3443,Z3443⟩⟩,⟨⟨Z561,(R Z4929 u78 78),Z561,Z561⟩,⟨(R u1 Z1666 1),Z5577,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,(R (R Z6196 u28 28) u92 92),Z2605,Z2605⟩,⟨Z3729,(R (R Z7742 u28 28) u92 92),Z3729,Z3729⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5016 u78 78) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,(R Z5679 u127 127),Z1885,Z1885⟩,⟨Z2863,(R Z6588 u108 108),Z2863,Z2863⟩,(R (R Z4084 u78 78) u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4688,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5375 u106 106),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R Z2210 u35 35),(R Z5777 u106 106),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7064 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4845,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,Z5497,Z1447,Z1447⟩,⟨Z2425,Z5864,Z2425,Z2425⟩,⟨Z3517,Z7453,Z3517,Z3517⟩⟩,⟨⟨Z611,(R (R Z4951 u78 78) u127 127),Z611,Z611⟩,⟨Z1726,(R (R Z5607 u102 102) u127 127),Z1726,Z1726⟩,⟨Z2669,(R (R Z6312 u28 28) u92 92),Z2669,Z2669⟩,⟨Z3799,(R (R (R Z7768 u28 28) u92 92) u116 116),Z3799,Z3799⟩⟩,⟨⟨(R u84 Z894 84),(R Z5037 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1937,Z5702,Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R Z6692 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4296⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4744 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 Z1224 88),Z5409,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2251,Z5796,Z2251,Z2251⟩,⟨Z3333,Z7139,Z3333,Z3333⟩⟩,⟨⟨Z469,Z4868,Z469,Z469⟩,⟨(R u126 Z1539 126),(R Z5522 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u46 Z2467 46),Z5996,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3589,Z7533,Z3589,Z3589⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4980 u78 78) u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u99 Z1794 99),(R Z5637 u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2748,Z6416,Z2748,Z2748⟩,Z3841⟩,⟨⟨(R u84 Z945 84),(R Z5198 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2019 71),(R Z5718 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R (R Z6840 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4384 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4408,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z958,(R Z5248 u106 106),Z958,Z958⟩,⟨Z2032,(R Z5725 u102 102),Z2032,Z2032⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R (R Z6846 u28 28) u92 92) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z267,(R Z4749 u78 78),Z267,Z267⟩,⟨(R u88 Z1232 88),Z5423,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2256,Z5802,Z2256,Z2256⟩,⟨Z3351,Z7173,Z3351,Z3351⟩⟩,⟨⟨(R Z490 u106 106),Z4873,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1554,(R (R Z5532 u102 102) u106 106),Z1554,Z1554⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6016 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3609,(R (R Z7562 u108 108) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z716 7),(R Z4985 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 Z1803 99),Z5648,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2766,(R Z6444 u116 116),Z2766,Z2766⟩,Z3861⟩⟩,⟨⟨⟨Z35,(R (R Z4516 u102 102) u106 106),Z35,Z35⟩,⟨Z1062,Z5313,Z1062,Z1062⟩,⟨(R Z2078 u102 102),(R Z5744 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3059 121),Z6926,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4799,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1296,(R Z5453 u127 127),Z1296,Z1296⟩,⟨(R u46 Z2304 46),(R Z5827 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3412,(R (R Z7322 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z4897 u127 127),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1606,Z5556,Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z6100,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,Z7652,Z3661,Z3661⟩⟩,⟨⟨Z801,(R (R Z5005 u78 78) u102 102),Z801,Z801⟩,⟨Z1836,(R Z5666 u106 106),Z1836,Z1836⟩,⟨Z2834,(R (R Z6552 u28 28) u92 92),Z2834,Z2834⟩,Z3988⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4604,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,Z5361,Z1127,Z1127⟩,⟨(R u121 Z2126 121),(R Z5765 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3195 126),(R Z7005 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4824,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R Z1364 u28 28),(R (R Z5472 u106 106) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5851 u127 127),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3470,(R Z7386 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z577,(R Z4938 u78 78),Z577,Z577⟩,⟨(R u65 Z1694 65),(R Z5585 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u116 116),Z6224,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3754,(R (R Z7754 u28 28) u92 92),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z854 65),(R Z5021 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,Z5688,Z1897,Z1897⟩,⟨(R Z2876 u127 127),Z6610,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4104 u78 78)⟩⟩,⟨⟨⟨Z182,Z4724,Z182,Z182⟩,⟨(R u71 Z1174 71),(R Z5380 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u99 Z2233 99),(R (R Z5782 u106 106) u127 127),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 Z3303 126),(R Z7078 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4850 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5503,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2438,(R Z5871 u127 127),Z2438,Z2438⟩,⟨Z3528,(R Z7464 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4959 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1738,(R Z5612 u106 106),Z1738,Z1738⟩,⟨Z2678,Z6340,Z2678,Z2678⟩,⟨Z3823,Z7784,Z3823,Z3823⟩⟩,⟨⟨(R u84 Z903 84),(R Z5042 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1986 7),(R Z5707 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),Z6708,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4328 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4432 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z999 84),(R (R Z5267 u102 102) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2047,(R (R Z5731 u102 102) u127 127),Z2047,Z2047⟩,⟨(R u57 Z3021 57),Z6855,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4774 u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1245 57),Z5427,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2260,Z5808,Z2260,Z2260⟩,⟨Z3357,Z7196,Z3357,Z3357⟩⟩,⟨⟨Z503,Z4883,Z503,Z503⟩,⟨Z1566,(R Z5538 u102 102),Z1566,Z1566⟩,⟨(R (R Z2506 u108 108) u110 110),Z6028,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3613,(R (R Z7591 u28 28) u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4991 u78 78) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5653 u102 102) u106 106),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2771,Z6472,Z2771,Z2771⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4548 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1073,Z5334,Z1073,Z1073⟩,⟨(R Z2082 u102 102),(R (R Z5752 u102 102) u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3079,Z6940,Z3079,Z3079⟩⟩,⟨⟨Z334,(R Z4803 u106 106),Z334,Z334⟩,⟨Z1319,(R Z5459 u102 102),Z1319,Z1319⟩,⟨(R Z2342 u110 110),Z5832,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3422,(R (R Z7353 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z548,(R Z4902 u127 127),Z548,Z548⟩,⟨(R u88 Z1634 88),(R Z5565 u127 127),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2560,(R (R Z6132 u28 28) u92 92),Z2560,Z2560⟩,⟨Z3690,(R (R Z7733 u28 28) u92 92),Z3690,Z3690⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5009 u78 78) u102 102),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u99 Z1848 99),(R Z5670 u106 106),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2843,(R (R Z6560 u28 28) u92 92),Z2843,Z2843⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4640,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),(R Z5366 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2147 46),(R Z5769 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 Z3201 126),Z7024,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4835,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨Z1386,Z5484,Z1386,Z1386⟩,⟨Z2402,(R Z5856 u127 127),Z2402,Z2402⟩,⟨Z3489,Z7418,Z3489,Z3489⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R (R Z4942 u78 78) u106 106),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5590,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2635,(R (R Z6256 u28 28) u92 92),Z2635,Z2635⟩,⟨Z3775,(R (R Z7758 u28 28) u92 92),Z3775,Z3775⟩⟩,⟨⟨Z873,(R Z5026 u78 78),Z873,Z873⟩,⟨(R Z1920 u102 102),Z5693,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6656,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4120 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4736 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5395,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2244,(R Z5786 u106 106),Z2244,Z2244⟩,⟨(R Z3315 u127 127),(R (R Z7108 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z446,(R Z4861 u106 106),Z446,Z446⟩,⟨Z1496,(R Z5507 u127 127),Z1496,Z1496⟩,⟨(R (R Z2452 u79 79) u127 127),Z5968,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3566,(R (R Z7522 u28 28) u92 92),Z3566,Z3566⟩⟩,⟨⟨Z653,(R (R Z4965 u78 78) u127 127),Z653,Z653⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5616 u106 106) u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2692 u20 20),Z6380,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3828,(R Z7808 u108 108),Z3828,Z3828⟩⟩,⟨⟨Z908,(R (R Z5046 u78 78) u127 127),Z908,Z908⟩,⟨(R u7 Z1997 7),(R (R Z5711 u102 102) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),(R (R Z6754 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4460,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z5276 u106 106) u127 127),Z1023,Z1023⟩,⟨Z2061,(R Z5735 u102 102),Z2061,Z2061⟩,⟨(R u57 Z3031 57),(R (R Z6879 u108 108) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4787,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u121 Z1270 121),(R Z5433 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2266,Z5814,Z2266,Z2266⟩,⟨Z3375,(R (R Z7251 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z519,(R Z4888 u127 127),Z519,Z519⟩,⟨Z1581,(R Z5543 u106 106),Z1581,Z1581⟩,⟨(R u57 Z2518 57),Z6044,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R (R (R Z7595 u28 28) u92 92) u116 116),Z3619,Z3619⟩⟩,⟨⟨Z770,(R Z4996 u78 78),Z770,Z770⟩,⟨Z1818,(R Z5657 u102 102),Z1818,Z1818⟩,⟨(R u126 Z2809 126),(R Z6488 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4565 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,(R Z5352 u102 102),Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R Z5756 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6993 u28 28) u92 92),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4809,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1336 u92 92),(R (R Z5463 u102 102) u127 127),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5838,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3430,Z7362,Z3430,Z3430⟩⟩,⟨⟨Z555,(R Z4925 u78 78),Z555,Z555⟩,⟨(R u88 Z1652 88),Z5573,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6184,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3708,(R (R Z7738 u28 28) u92 92),Z3708,Z3708⟩⟩,⟨⟨Z811,(R (R Z5013 u78 78) u106 106),Z811,Z811⟩,⟨Z1871,Z5676,Z1871,Z1871⟩,⟨Z2855,(R (R Z6568 u28 28) u92 92),Z2855,Z2855⟩,(R Z4068 u78 78)⟩⟩,⟨⟨⟨Z141,Z4664,Z141,Z141⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5372 u102 102) u127 127),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R Z2160 u58 58),(R Z5774 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3208 126),(R (R Z7043 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4840,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1391 u92 92),Z5494,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2412,Z5860,Z2412,Z2412⟩,⟨Z3501,(R (R Z7450 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z599,(R Z4947 u78 78),Z599,Z599⟩,⟨Z1717,(R Z5600 u102 102),Z1717,Z1717⟩,⟨(R Z2661 u116 116),Z6300,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3783,(R (R (R Z7765 u28 28) u92 92) u108 108),Z3783,Z3783⟩⟩,⟨⟨(R Z888 u20 20),(R Z5034 u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u46 Z1926 46),(R Z5697 u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u88 Z2920 88),Z6672,(R u88 Z2920 88),(R u88 Z2920 88)⟩,(R Z4276 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4741 u78 78) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 (R u84 Z1220 84) 88),Z5405,(R u88 (R u84 Z1220 84) 88),(R u88 (R u84 Z1220 84) 88)⟩,⟨Z2248,Z5791,Z2248,Z2248⟩,⟨Z3325,(R (R Z7132 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z459,(R Z4865 u106 106),Z459,Z459⟩,⟨(R u126 Z1530 126),Z5515,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2459,Z5984,Z2459,Z2459⟩,⟨Z3574,(R (R (R Z7529 u28 28) u92 92) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u46 Z659 46),(R Z4972 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5628,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6404,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3833,(R (R Z7844 u108 108) u116 116),Z3833,Z3833⟩⟩,⟨⟨(R Z940 u20 20),(R Z5054 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2013 71),(R (R Z5715 u102 102) u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2958 121),Z6787,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4476 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,(R Z5302 u127 127),Z1049,Z1049⟩,⟨Z2074,(R Z5740 u102 102),Z2074,Z2074⟩,⟨(R u121 Z3046 121),(R Z6897 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4794,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),Z5439,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2297 46),Z5819,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3384,(R (R Z7297 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z535,Z4892,Z535,Z535⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5548 u106 106),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u121 Z2541 121),Z6080,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,(R (R Z7646 u28 28) u92 92),Z3633,Z3633⟩⟩,⟨⟨Z777,(R (R Z5001 u78 78) u127 127),Z777,Z777⟩,⟨Z1832,(R (R Z5662 u102 102) u127 127),Z1832,Z1832⟩,⟨Z2825,(R (R Z6538 u28 28) u92 92),Z2825,Z2825⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4572 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1105 88),Z5356,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2105,(R (R Z5760 u106 106) u127 127),Z2105,Z2105⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z6999 u28 28) u92 92) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4814,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1340 u92 92),(R Z5467 u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5844,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3445,(R Z7368 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z564,(R Z4931 u78 78),Z564,Z564⟩,⟨(R u1 Z1668 1),Z5578,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2607 u116 116),Z6200,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3732,(R (R Z7743 u28 28) u92 92),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5017 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,Z5681,Z1888,Z1888⟩,⟨Z2864,Z6592,Z2864,Z2864⟩,(R Z4088 u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4704,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1167 71),(R Z5376 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,(R (R Z5778 u106 106) u127 127),Z2212,Z2212⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7066 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4846,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R Z5498 u127 127),Z1461,Z1461⟩,⟨Z2427,Z5866,Z2427,Z2427⟩,⟨Z3519,Z7455,Z3519,Z3519⟩⟩,⟨⟨Z620,(R Z4952 u78 78),Z620,Z620⟩,⟨Z1729,(R Z5608 u106 106),Z1729,Z1729⟩,⟨Z2671,Z6316,Z2671,Z2671⟩,⟨Z3803,Z7770,Z3803,Z3803⟩⟩,⟨⟨Z895,(R Z5038 u78 78),Z895,Z895⟩,⟨(R u46 Z1939 46),Z5703,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z2941 57),(R (R Z6694 u108 108) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4308⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4745 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5410,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2252,Z5797,Z2252,Z2252⟩,⟨Z3335,(R Z7141 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z480,Z4869,Z480,Z480⟩,⟨(R u126 Z1541 126),Z5524,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2472,Z5998,Z2472,Z2472⟩,⟨Z3591,(R Z7537 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4981 u78 78) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 Z1796 99),Z5639,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2751,Z6428,Z2751,Z2751⟩,Z3854⟩,⟨⟨(R u84 Z947 84),(R Z5212 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5720 u102 102),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2963 121),(R (R Z6842 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4392⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28039 ok28039)
