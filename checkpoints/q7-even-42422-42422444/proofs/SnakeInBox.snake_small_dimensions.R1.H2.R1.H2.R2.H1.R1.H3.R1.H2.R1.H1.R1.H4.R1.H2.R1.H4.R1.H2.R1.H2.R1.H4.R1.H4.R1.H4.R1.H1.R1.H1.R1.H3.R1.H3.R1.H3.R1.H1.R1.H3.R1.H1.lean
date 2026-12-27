import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s25104 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116976278525280280) (lf 90117) (lf 90117)) (node (lf 10847144912193109417990) (lf 981902372551442490) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 936859236700815496) (lf 1130534359092019232) (lf 936859236700815496) (lf 936859236700815496)) (lf 25233924214)) (node (node (lf 94568470126724) (lf 8265042150715703230492) (lf 94568470126724) (lf 94568470126724)) (node (lf 4228243499) (lf 128656283091016) (lf 4228243499) (lf 4228243499)) (node (lf 14967038151) (lf 16443277380) (lf 14967038151) (lf 14967038151)) (lf 3277079)) (node (node (lf 10256777044238822162438) (lf 8634058105779951190060) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 15704342612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181492323) (lf 855785094202769428) (lf 7181492323) (lf 7181492323)) (lf 3178833)) (node (node (lf 1826971) (lf 8633941017687197483062) (lf 1826971) (lf 1826971)) (node (lf 5033730115) (lf 134702523580428) (lf 5033730115) (lf 5033730115)) (node (lf 61030076833871) (lf 909831590682116158) (lf 61030076833871) (lf 61030076833871)) (lf 126450682920971))) (node (node (node (lf 1597603) (lf 123155503644696) (lf 1597603) (lf 1597603)) (node (lf 828759099600830600) (lf 1053968763756265530) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921869) (lf 138001058676774) (lf 44535388921869) (lf 44535388921869)) (lf 1941693)) (node (node (lf 5435957257) (lf 1116978477548601372) (lf 5435957257) (lf 5435957257)) (node (lf 16174686381) (lf 1035947767908483148) (lf 16174686381) (lf 16174686381)) (node (lf 136354475868312) (lf 16846143582) (lf 136354475868312) (lf 136354475868312)) (lf 3309861)) (node (node (lf 10268893333) (lf 8633895980591412068404) (lf 10268893333) (lf 10268893333)) (node (lf 16711622809) (lf 136354072559706) (lf 16711622809) (lf 16711622809)) (node (lf 1603336999258325028) (lf 882806692101259286) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424613)) (node (node (lf 12953329821) (lf 1026920777310175286) (lf 12953329821) (lf 12953329821)) (node (lf 46734412161093) (lf 1130525562193559572) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507191877809) (lf 111063425695806) (lf 132507191877809) (lf 132507191877809)) (lf 8633778871607937433624))) (node (node (node (lf 13221568645) (lf 8264952078723155656732) (lf 13221568645) (lf 13221568645)) (node (lf 11544125602) (lf 963875879145603136) (lf 11544125602) (lf 11544125602)) (node (lf 62127843418185) (lf 1130517867088445482) (lf 62127843418185) (lf 62127843418185)) (lf 3285391)) (node (node (lf 14161207443) (lf 7084360466799689891884) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 15435874380) (lf 12282388627) (lf 12282388627)) (node (lf 794709) (lf 891813890416492552) (lf 794709) (lf 794709)) (lf 3309873)) (node (node (lf 10404224881745549475850) (lf 98961684267060) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1564735) (lf 131956831289446) (lf 1564735) (lf 1564735)) (node (lf 135805726941351) (lf 891813892027105312) (lf 135805726941351) (lf 135805726941351)) (lf 3391859)) (node (node (lf 12013887651) (lf 9150611981338590085174) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 1130517865746268182) (lf 56630151028807) (lf 56630151028807)) (lf 2007267) (lf 8633886957998994522136))) (node (node (node (lf 79791760533807327459983364) (lf 85767007715356) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739125901) (lf 8634103152771341254720) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134467) (lf 138001998348358) (lf 14430134467) (lf 14430134467)) (lf 3195149)) (node (node (lf 99516339658901) (lf 105564659515436) (lf 99516339658901) (lf 99516339658901)) (node (lf 30239992635415) (lf 14630469716) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967070935) (lf 828759097855049740) (lf 14967070935) (lf 14967070935)) (lf 3350935)) (node (node (lf 88521223397517) (lf 117659824472116) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421873) (lf 1103489669972656136) (lf 106115691421873) (lf 106115691421873)) (node (lf 9224444023324234498250) (lf 122056797306916) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 83568521052171)) (node (node (lf 12148121765) (lf 13422362682) (lf 12148121765) (lf 12148121765)) (node (lf 126458200121538) (lf 1130525562596212762) (lf 126458200121538) (lf 126458200121538)) (lf 2007221) (lf 8265006119719660945432)))) (node (node (node (node (lf 286727) (lf 1035911484024717336) (lf 286727) (lf 286727)) (node (lf 127005875298467) (lf 1008926169741606970) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 138001058660388) (lf 58829979639883) (lf 58829979639883)) (lf 16712130745)) (node (node (lf 94568470126724) (lf 1008892084881031196) (lf 94568470126724) (lf 94568470126724)) (node (lf 7449600047) (lf 125351037141068) (lf 7449600047) (lf 7449600047)) (node (lf 9076798001593970114710) (lf 16443293766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490073)) (node (node (lf 14429905047) (lf 8855446056262632734764) (lf 14429905047) (lf 14429905047)) (node (lf 12953526455) (lf 119861129461846) (lf 12953526455) (lf 12953526455)) (node (lf 15772459235) (lf 7453340371076686266388) (lf 15772459235) (lf 15772459235)) (lf 3342675)) (node (node (lf 999903581619568790) (lf 100061195894838) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 13624713411) (lf 1130525561656688652) (lf 13624713411) (lf 13624713411)) (node (lf 131957436268774) (lf 891820490707484740) (lf 131957436268774) (lf 131957436268774)) (lf 117653516222475))) (node (node (node (lf 1409359877) (lf 125354526933016) (lf 1409359877) (lf 1409359877)) (node (lf 101166882275464) (lf 16107044922) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436465227) (lf 1103496269055787046) (lf 5436465227) (lf 5436465227)) (lf 17249018049)) (node (node (lf 1204243) (lf 9150566931048665137180) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1026943867054456908) (lf 1466419) (lf 1466419)) (node (lf 6107586635) (lf 7453115184498247565320) (lf 6107586635) (lf 6107586635)) (lf 3260711)) (node (node (lf 12416393367) (lf 98961684119604) (lf 12416393367) (lf 12416393367)) (node (lf 32439015923739) (lf 128657893703776) (lf 32439015923739) (lf 32439015923739)) (node (lf 1099008066820260004) (lf 1071957876451164182) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359079)) (node (node (lf 106113677893785) (lf 8043744286519220420662) (lf 106113677893785) (lf 106113677893785)) (node (lf 55531042021381) (lf 1130488178931875862) (lf 55531042021381) (lf 55531042021381)) (node (lf 1153054011731837104) (lf 108864805060676) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 7084324427007554584600))) (node (node (node (lf 11074183301) (lf 819740897981153308) (lf 11074183301) (lf 11074183301)) (node (lf 15704875170) (lf 1053947873035190336) (lf 15704875170) (lf 15704875170)) (node (lf 132506252353737) (lf 1130534359763107882) (lf 132506252353737) (lf 132506252353737)) (lf 3449251)) (node (node (lf 29139004465171) (lf 819749695282135084) (lf 29139004465171) (lf 29139004465171)) (node (lf 169328347856916) (lf 16643981388) (lf 169328347856916) (lf 169328347856916)) (node (lf 696349) (lf 107761266884616) (lf 696349) (lf 696349)) (lf 3506485)) (node (node (lf 14698127515) (lf 1026919677798481972) (lf 14698127515) (lf 14698127515)) (node (lf 34638576148527) (lf 1130480481410842632) (lf 34638576148527) (lf 34638576148527)) (node (lf 1071983720075411622) (lf 108862389141536) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408249)) (node (node (lf 55528357404707) (lf 8855491097756464660534) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217785703672605851654) (lf 1130534358420930582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023651) (lf 100065759117336))) (node (node (node (lf 13490135177) (lf 1008892084880883740) (lf 13490135177) (lf 13490135177)) (node (lf 130303739076749) (lf 8855491103254022799424) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933445) (lf 2007224) (lf 5704933445) (lf 5704933445)) (lf 3162383)) (node (node (lf 702645114753925252) (lf 1053936877918847020) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11437512784544503578646) (lf 1080987063388209236) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332689952801) (lf 891813890684928012) (lf 53332689952801) (lf 53332689952801)) (lf 3522881)) (node (node (lf 88521223348365) (lf 128654940913716) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744817) (lf 1130525561388253192) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175177963) (lf 104464745218086) (lf 16175177963) (lf 16175177963)) (lf 98961684070411)) (node (node (lf 15369412773) (lf 126450682921018) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 1130494776672829472) (lf 44535120453641) (lf 44535120453641)) (lf 8121147447) (lf 900803493458673688)))) (node (node (node (node (lf 548883) (lf 10201235480) (lf 548883) (lf 548883)) (node (lf 11208532105) (lf 1026943867054456890) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233317385788735498) (lf 1130512369127571492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2105595)) (node (node (lf 647175) (lf 10469605404) (lf 647175) (lf 647175)) (node (lf 62126769446957) (lf 136347495596108) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430052505) (lf 1130525565817438282) (lf 14430052505) (lf 14430052505)) (lf 3293467)) (node (node (lf 13745439023113) (lf 9150611975841031946284) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 131955757547606) (lf 12953526453) (lf 12953526453)) (node (lf 15504007363) (lf 8191264177221939052564) (lf 15504007363) (lf 15504007363)) (lf 3408215)) (node (node (lf 53330676293661) (lf 1026920777310109750) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 1130488178797658132) (lf 14161600707) (lf 14161600707)) (node (lf 16108085478) (lf 13289062470) (lf 16108085478) (lf 16108085478)) (lf 1080989262411497483))) (node (node (node (lf 2483134469) (lf 131951596797976) (lf 2483134469) (lf 2483134469)) (node (lf 58827026571307) (lf 105558754033728) (lf 58827026571307) (lf 58827026571307)) (node (lf 5302214727) (lf 16845684774) (lf 5302214727) (lf 5302214727)) (lf 1157561459784024256)) (node (node (lf 1812127763) (lf 9150593952646429409308) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 15033172044) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 81372987424776) (lf 122610245001371) (lf 122610245001371)) (lf 3195179)) (node (node (lf 12416393365) (lf 8043645206227906461748) (lf 12416393365) (lf 12416393365)) (node (lf 1414162721943142426) (lf 9150621013826612281444) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1892455) (lf 114359276273686) (lf 1892455) (lf 1892455)) (lf 3391851)) (node (node (lf 1335331) (lf 117659958689846) (lf 1335331) (lf 1335331)) (node (lf 125357748953282) (lf 1130496975025029142) (lf 125357748953282) (lf 125357748953282)) (node (lf 1153054011597390000) (lf 122059347443786) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 8486276976612030644248))) (node (node (node (lf 73735) (lf 7896026204447548293148) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 8486466149786613104704) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429430984) (lf 1130514568956166192) (lf 131956429430984) (lf 131956429430984)) (lf 3383707)) (node (node (lf 46732801155093) (lf 864785690750566444) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447573) (lf 1053959967663112276) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332690034775) (lf 82472767504396) (lf 53332690034775) (lf 53332690034775)) (lf 3424567)) (node (node (lf 18143888236565) (lf 963869282075836468) (lf 18143888236565) (lf 18143888236565)) (node (lf 1432179320012849198) (lf 1130491476527284232) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1925227) (lf 93469494558756) (lf 1925227) (lf 1925227)) (lf 3506553)) (node (node (lf 10773132750418740527108) (lf 900825483422728250) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118210990497987) (lf 1130496975293464602) (lf 118210990497987) (lf 118210990497987)) (lf 2056403) (lf 1026904284635545624))) (node (node (node (lf 352267) (lf 10469457948) (lf 352267) (lf 352267)) (node (lf 8707709976289488486540) (lf 963880277192048712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1531270608053633044) (lf 1130512370872401982) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293455)) (node (node (lf 1237015) (lf 963864884029325356) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 1080989262411497556) (lf 105015777091735) (lf 105015777091735)) (node (lf 17248821457) (lf 104463000387596) (lf 17248821457) (lf 17248821457)) (lf 3162439)) (node (node (lf 846763051944411276) (lf 981884780365168694) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7121298999747529801888) (lf 1130484879725854732) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16175177901) (lf 855785095679164458) (lf 16175177901) (lf 16175177901)) (lf 12214255623)) (node (node (lf 125906229436549) (lf 622650) (lf 125906229436549) (lf 125906229436549)) (node (lf 110514274869385) (lf 1130507970812559392) (lf 110514274869385) (lf 110514274869385)) (lf 16712130791) (lf 8633977029991542095896)))) (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (node (lf 12416589989) (lf 1053967664244621370) (lf 12416589989) (lf 12416589989)) (node (lf 15705260235) (lf 16845668388) (lf 15705260235) (lf 15705260235)) (lf 2105581)) (node (node (lf 3288473613) (lf 1026906483659014172) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 1053959967663112268) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136354475983048) (lf 1130525566220091472) (lf 136354475983048) (lf 136354475983048)) (lf 3277089)) (node (node (lf 1261021641035644936) (lf 131952938975276) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16711622837) (lf 126458467762266) (lf 16711622837) (lf 16711622837)) (node (lf 8634112179769926238370) (lf 828750302432985110) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342687)) (node (node (lf 10625756950164750401552) (lf 1116992771199696950) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8338874188302428700867) (lf 1130496974890811412) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 202317723713616) (lf 14899675230) (lf 202317723713616) (lf 202317723713616)) (lf 702645109854011416))) (node (node (node (lf 4630814725) (lf 8855211860285916020764) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 1035933474257207360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 1130507971483648042) (lf 7449731143) (lf 7449731143)) (lf 3219847)) (node (node (lf 10403094675) (lf 8855491083462813499420) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 15301640268) (lf 12282405043) (lf 12282405043)) (node (lf 794715) (lf 7453205256490795139080) (lf 794715) (lf 794715)) (lf 3178801)) (node (node (lf 12416393353) (lf 105565196386356) (lf 12416393353) (lf 12416393353)) (node (lf 12685058221) (lf 128658162139236) (lf 12685058221) (lf 12685058221)) (node (lf 13208400242012121219142) (lf 12349292570) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3309935)) (node (node (lf 3422904355) (lf 8855446061760190873654) (lf 3422904355) (lf 3422904355)) (node (lf 125357547602052) (lf 1130511268676403222) (lf 125357547602052) (lf 125357547602052)) (lf 679987) (lf 810731500911099928))) (node (node (node (lf 1122313) (lf 8486322014807327686684) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 8855419045659984740416) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151171) (lf 16845766704) (lf 5839151171) (lf 5839151171)) (lf 3260681)) (node (node (lf 83418980840614172431630340) (lf 11543199788) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 1026940568519524436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1576312102422495310) (lf 90169349013516) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3440955)) (node (node (lf 18143888187405) (lf 1035926877187506228) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 1130496974085505032) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630361895557480490) (lf 12349374500) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3416479)) (node (node (lf 11611185315) (lf 981890277923356730) (lf 11611185315) (lf 11611185315)) (node (lf 117661167575234) (lf 1130511268944838682) (lf 117661167575234) (lf 117661167575234)) (lf 1728691) (lf 864774696439644184))) (node (node (node (lf 80999653353768227677749252) (lf 8855301932278463594524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 963880277192114248) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856248672278) (lf 16443228222) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3277077)) (node (node (lf 10256632912558071889926) (lf 11543412780) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925158) (lf 1117019159478976596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859683) (lf 828744804740546580) (lf 1859683) (lf 1859683)) (lf 3293511)) (node (node (lf 1564833) (lf 7379562420672666271798) (lf 1564833) (lf 1564833)) (node (lf 9445602264933327044768) (lf 1130493675819008012) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 62129856929895) (lf 12349472816) (lf 62129856929895) (lf 62129856929895)) (lf 105558753935371)) (node (node (lf 56628540203047) (lf 128649974677562) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 1130517866417356832) (lf 14027399365) (lf 14027399365)) (lf 16577781943) (lf 1026904284635693080))))) (node (node (node (node (node (lf 155653) (lf 10201169944) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 1008923970718318650) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1130494776941264932) (lf 1663051) (lf 1663051)) (lf 25233924214)) (node (node (lf 10470137988) (lf 109961632350236) (lf 10470137988) (lf 10470137988)) (node (lf 7449468971) (lf 117653516222540) (lf 7449468971) (lf 7449468971)) (node (lf 16577716439) (lf 1130534361507938372) (lf 16577716439) (lf 16577716439)) (lf 3293463)) (node (node (lf 12282175639) (lf 8855419034664868462636) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719541) (lf 16107044948) (lf 106115288719541) (lf 106115288719541)) (node (lf 7181459523) (lf 891813891221798932) (lf 7181459523) (lf 7181459523)) (lf 3244369)) (node (node (lf 1564823) (lf 105565330604086) (lf 1564823) (lf 1564823)) (node (lf 5570601027) (lf 138001058463756) (lf 5570601027) (lf 5570601027)) (node (lf 61030076833839) (lf 999903583229689918) (lf 61030076833839) (lf 61030076833839)) (lf 131948912148491))) (node (node (node (lf 106663500726404) (lf 8486529178191163850776) (lf 106663500726404) (lf 106663500726404)) (node (lf 101166882275492) (lf 15435874362) (lf 101166882275492) (lf 101166882275492)) (node (lf 42336231399437) (lf 1130507971215212582) (lf 42336231399437) (lf 42336231399437)) (lf 1153058959936815292)) (node (node (lf 3288604689) (lf 10469670940) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 1053962166686400588) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 1130534363252768862) (lf 1794139) (lf 1794139)) (lf 3162407)) (node (node (lf 88520954929289) (lf 9150404814656219037748) (lf 88520954929289) (lf 88520954929289)) (node (lf 9150449853405433594008) (lf 125359358771296) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 195719848296484) (lf 891813891356016662) (lf 195719848296484) (lf 195719848296484)) (lf 3457381)) (node (node (lf 15100813469) (lf 1053942375477051446) (lf 15100813469) (lf 15100813469)) (node (lf 55530505183301) (lf 16442884116) (lf 55530505183301) (lf 55530505183301)) (node (lf 132507057660081) (lf 114361960628286) (lf 132507057660081) (lf 132507057660081)) (lf 85772107743256))) (node (node (node (lf 10000375941) (lf 8412526031313100505116) (lf 10000375941) (lf 10000375941)) (node (lf 128654404575394) (lf 1008911876090396736) (lf 128654404575394) (lf 128654404575394)) (node (lf 62128917192777) (lf 1130525563669954602) (lf 62128917192777) (lf 62128917192777)) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 810742496027377708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 819754100241744018) (lf 1117021358502264908) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 794701) (lf 12349145096) (lf 794701) (lf 794701)) (lf 3375413)) (node (node (lf 10404368996933625331722) (lf 963869282075770932) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 35738356244535) (lf 136354877866086) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143297191) (lf 12349341728) (lf 131407143297191) (lf 131407143297191)) (lf 3424627)) (node (node (lf 15235113123) (lf 125356540198966) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 1130525562327777302) (lf 56630687899719) (lf 56630687899719)) (lf 2007251) (lf 8855247886883911794712))) (node (node (node (lf 9740205138888510980100) (lf 85767544586268) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 8855464081656258527296) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 138002266783818) (lf 14430134419) (lf 14430134419)) (lf 3244301)) (node (node (lf 99516071190661) (lf 94563637755948) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638307581975) (lf 1026943867054456916) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269373654) (lf 96766418878476) (lf 123160269373654) (lf 123160269373654)) (lf 3375425)) (node (node (lf 103914654638235) (lf 8634058110177997701172) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691389105) (lf 1130512367248523272) (lf 106115691389105) (lf 106115691389105)) (node (lf 9224444023324234498218) (lf 909828290939273254) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 94561892663303)) (node (node (lf 11611185285) (lf 5637767226) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 16845586458) (lf 1646665) (lf 1646665)) (lf 2023543) (lf 8412580072309605793816)))) (node (node (node (node (lf 286731) (lf 1053925882802634776) (lf 286731) (lf 286731)) (node (lf 126456052375714) (lf 1053962166686400570) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829979607107) (lf 1130507971080994852) (lf 58829979607107) (lf 58829979607107)) (lf 1153058410315284664)) (node (node (lf 139271) (lf 1026906483658948636) (lf 139271) (lf 139271)) (node (lf 1450033) (lf 126450682986572) (lf 1450033) (lf 1450033)) (node (lf 15101255881) (lf 16845946950) (lf 15101255881) (lf 15101255881)) (lf 3162395)) (node (node (lf 963870386017198226) (lf 123156845821996) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 136902151184567) (lf 123159664394326) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789635) (lf 7674701299961603538964) (lf 15369789635) (lf 15369789635)) (lf 3391829)) (node (node (lf 1318945) (lf 963870381587398710) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 16442818572) (lf 14161584323) (lf 14161584323)) (node (lf 131957436268774) (lf 999906881764573252) (lf 131957436268774) (lf 131957436268774)) (lf 126450682986507))) (node (node (node (lf 2483101701) (lf 8855473066865280729112) (lf 2483101701) (lf 2483101701)) (node (lf 101166882259080) (lf 16643981370) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436465223) (lf 1130517866820010022) (lf 5436465223) (lf 5436465223)) (lf 17248952545)) (node (node (lf 1543675923) (lf 119857237147676) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1053965465221333068) (lf 3691421747) (lf 3691421747)) (node (lf 6107586587) (lf 828743704423596040) (lf 6107586587) (lf 6107586587)) (lf 3309863)) (node (node (lf 88520954912905) (lf 12080070708) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414164371814629418) (lf 131956428636256) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1099004218327990436) (lf 104463671476246) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408231)) (node (node (lf 123705863938201) (lf 8412679167994082541622) (lf 123705863938201) (lf 123705863938201)) (node (lf 97926090784102505085681668) (lf 1130491477466808342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1085498367919390896) (lf 114362363281476) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 774702704428941336))) (node (node (node (lf 13221666949) (lf 7379517370382741323804) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1080969471202066496) (lf 1417261) (lf 1417261)) (node (lf 131956429430984) (lf 138001058758704) (lf 131956429430984) (lf 131956429430984)) (lf 3482023)) (node (node (lf 29139004497941) (lf 8043600165833586163756) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 981902372551442516) (lf 101716973740197) (lf 101716973740197)) (node (lf 630813) (lf 108860778528776) (lf 630813) (lf 630813)) (lf 3522869)) (node (node (lf 120407060603027) (lf 1053941275965358132) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732417495893935570990) (lf 1130484879457419272) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1108012517094375590) (lf 111061412429856) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424633)) (node (node (lf 55528894275619) (lf 128655075131446) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821732469624815622) (lf 1130491477735243802) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2023635) (lf 864774695634288664))) (node (node (node (lf 109961364447364) (lf 1035913683047759900) (lf 109961364447364) (lf 109961364447364)) (node (lf 6936768500368374268044) (lf 128655746220096) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704933397) (lf 2056376) (lf 5704933397) (lf 5704933397)) (lf 3211535)) (node (node (lf 810733705035423890) (lf 1080958476085723180) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11437512780695877238806) (lf 1117015860944044116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321425) (lf 12349177868) (lf 15101321425) (lf 15101321425)) (lf 3547567)) (node (node (lf 720662262378037388) (lf 131953475846196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115557105825) (lf 16442785800) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906726117) (lf 111061815083046) (lf 15906726117) (lf 15906726117)) (lf 864791188308672523)) (node (node (lf 15369281669) (lf 128649974612026) (lf 15369281669) (lf 15369281669)) (node (lf 44535120437257) (lf 1130496975696117792) (lf 44535120437257) (lf 44535120437257)) (lf 7986798679) (lf 900803493995544600)))) (node (node (node (node (lf 548899) (lf 8043744270026546003992) (lf 548899) (lf 548899)) (node (lf 12416589991) (lf 1080987063388209210) (lf 12416589991) (lf 12416589991)) (node (lf 129207314768067) (lf 1130514568150859812) (lf 129207314768067) (lf 129207314768067)) (lf 2056429)) (node (node (lf 9961593105863934033926) (lf 963856087936303132) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 62125695672337) (lf 688204) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711950537) (lf 16443326538) (lf 16711950537) (lf 16711950537)) (lf 3178785)) (node (node (lf 18143619768329) (lf 125355869110316) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288703129) (lf 136353804124246) (lf 106115288703129) (lf 106115288703129)) (node (lf 15504007331) (lf 111060607123476) (lf 15504007331) (lf 15504007331)) (lf 3178845)) (node (node (lf 35736342700049) (lf 1035927976699068470) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235342531) (lf 1130491477332590612) (lf 15235342531) (lf 15235342531)) (node (lf 16040935654) (lf 13557497930) (lf 16040935654) (lf 16040935654)) (lf 1080992560946429963))) (node (node (node (lf 4630618117) (lf 136349643374616) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 963875879145537600) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1130534359494672422) (lf 6375989323) (lf 6375989323)) (lf 3162371)) (node (node (lf 5570224147) (lf 123155772080156) (lf 5570224147) (lf 5570224147)) (node (lf 3691405347) (lf 1035953265466703948) (lf 3691405347) (lf 3691405347)) (node (lf 1126021967331868874) (lf 828744803935240200) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3244331)) (node (node (lf 101715631349897) (lf 8265006135112823734324) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559221) (lf 126459138850916) (lf 12953559221) (lf 12953559221)) (node (lf 61029808365607) (lf 122055857782806) (lf 61029808365607) (lf 61029808365607)) (lf 3441003)) (node (node (lf 2617548835) (lf 8486484158687564480566) (lf 2617548835) (lf 2617548835)) (node (lf 109964384813188) (lf 1130500273559961622) (lf 109964384813188) (lf 109964384813188)) (node (lf 974947) (lf 130855440597066) (lf 974947) (lf 974947)) (lf 94568200896536))) (node (node (node (lf 188423) (lf 8043600157037493141532) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 8855401031261475225664) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1103496269726875696) (lf 5839167571) (lf 5839167571)) (lf 3178761)) (node (node (lf 46732801187861) (lf 94563637608492) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 1080981565829988436) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690034767) (lf 7453178237092054122508) (lf 53332690034767) (lf 53332690034767)) (lf 3522871)) (node (node (lf 18143888236557) (lf 981883680853753908) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575607) (lf 1103472077786349576) (lf 12953575607) (lf 12953575607)) (node (lf 61030076604459) (lf 828759099465662500) (lf 61030076604459) (lf 61030076604459)) (lf 3539321)) (node (node (lf 10773348927599370608674) (lf 105558217064506) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127007083520195) (lf 1130500273828397082) (lf 127007083520195) (lf 127007083520195)) (lf 2056371) (lf 1035911484024504344))) (node (node (node (lf 614411) (lf 864776895462899740) (lf 614411) (lf 614411)) (node (lf 8707709974640019669132) (lf 1008916274136842312) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 1130514569895690302) (lf 1761367) (lf 1761367)) (lf 3326223)) (node (node (lf 47830433718291) (lf 1026915279752036396) (lf 47830433718291) (lf 47830433718291)) (node (lf 101717107859607) (lf 1117018059967332436) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101206689) (lf 108861046964236) (lf 15101206689) (lf 15101206689)) (lf 3211591)) (node (node (lf 846764701413179532) (lf 1035927976698921014) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602264933595545776) (lf 1130485979237498892) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676909) (lf 12349423658) (lf 15906676909) (lf 15906676909)) (lf 5100748811)) (node (node (lf 8412526040113556504708) (lf 117653516222522) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 1130512368859136032) (lf 14027399367) (lf 14027399367)) (lf 16712130775) (lf 109961363914776)))) (node (node (node (node (lf 1597573) (lf 8486484142194890063896) (lf 1597573) (lf 1597573)) (node (lf 11879620745) (lf 1080989262411497530) (lf 11879620745) (lf 11879620745)) (node (lf 128657491845314) (lf 1130534359360454692) (lf 128657491845314) (lf 128657491845314)) (lf 2105533)) (node (node (lf 5435957261) (lf 1035913683047972892) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491191824) (lf 1080981565829988428) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123159665246360) (lf 16443375696) (lf 123159665246360) (lf 123159665246360)) (lf 3195173)) (node (node (lf 1261025489527685128) (lf 136350985551916) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 136901614280857) (lf 8855491117547673960538) (lf 136901614280857) (lf 136901614280857)) (node (lf 1876069) (lf 87970996813846) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 10625756967207516209168) (lf 12214435894) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1613893) (lf 1130500273425743892) (lf 1613893) (lf 1613893)) (node (lf 202317723713584) (lf 15973417070) (lf 202317723713584) (lf 202317723713584)) (lf 702645110390882328))) (node (node (node (lf 9463472261) (lf 94568469331996) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 1053947873035124800) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1130511270018580522) (lf 7449862223) (lf 7449862223)) (lf 3227907)) (node (node (lf 12013707411) (lf 128653330300956) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 1053968763756265548) (lf 12148170915) (lf 12148170915)) (node (lf 745557) (lf 87970057289736) (lf 745557) (lf 745557)) (lf 3211569)) (node (node (lf 6789122479188201341064) (lf 900818886621462580) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685058205) (lf 131956697071716) (lf 12685058205) (lf 12685058205)) (node (lf 13208400242012121219110) (lf 108861986488346) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457393)) (node (node (lf 11208532131) (lf 123157516910646) (lf 11208532131) (lf 11208532131)) (node (lf 125357748953220) (lf 1130512368188047382) (lf 125357748953220) (lf 125357748953220)) (lf 1666396739890462770) (lf 810731501447970840))) (node (node (node (lf 13745036271621) (lf 8633895967397272535068) (lf 13745036271621) (lf 13745036271621)) (node (lf 97318390292621) (lf 119859653066816) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151123) (lf 1130534360165761072) (lf 5839151123) (lf 5839151123)) (lf 3293449)) (node (node (lf 99516071190675) (lf 864785692092792876) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 1035947767908483156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025195735) (lf 828755799320117260) (lf 123710025195735) (lf 123710025195735)) (lf 3473723)) (node (node (lf 2214830101) (lf 1053941275965423668) (lf 2214830101) (lf 2214830101)) (node (lf 175926223028272) (lf 1130500272620437512) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407546245323) (lf 7231979450987862016036) (lf 131407546245323) (lf 131407546245323)) (lf 3383707)) (node (node (lf 12148056227) (lf 1026926274868150330) (lf 12148056227) (lf 12148056227)) (node (lf 126457260597442) (lf 1130512368456482842) (lf 126457260597442) (lf 126457260597442)) (lf 9224480056518695862450) (lf 864774696976515096))) (node (node (node (lf 81000833945388945089052676) (lf 105563585773596) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 1080973869248577608) (lf 4228259887) (lf 4228259887)) (node (lf 12618104419007622332438) (lf 16845881406) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3162391)) (node (node (lf 10256777027746147745798) (lf 8043744281021662281772) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653869361651925142) (lf 15435874388) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913040483) (lf 82473304375316) (lf 6913040483) (lf 6913040483)) (lf 3342663)) (node (node (lf 1826977) (lf 864791189114060854) (lf 1826977) (lf 1826977)) (node (lf 9445602263833815416992) (lf 1130494775330652172) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129856929871) (lf 104465416306736) (lf 62129856929871) (lf 62129856929871)) (lf 1053947873035026439)) (node (node (lf 10846928735012479320070) (lf 131948912214074) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455598217) (lf 1130525562998865952) (lf 114912455598217) (lf 114912455598217)) (lf 16577650871) (lf 1035911484024651800))))) (node (node (node (node (node (lf 286725) (lf 963853888913047576) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 1080981565829988410) (lf 15503515811) (lf 15503515811)) (node (lf 50032947060803) (lf 1130496975964553252) (lf 50032947060803) (lf 50032947060803)) (lf 25233924214)) (node (node (lf 11543879812) (lf 85767544733724) (lf 11543879812) (lf 11543879812)) (node (lf 4228243495) (lf 119852807913548) (lf 4228243495) (lf 4228243495)) (node (lf 16577650887) (lf 1130514570432561222) (lf 16577650887) (lf 16577650887)) (lf 3326231)) (node (node (lf 14429659287) (lf 119858310889516) (lf 14429659287) (lf 14429659287)) (node (lf 12416639157) (lf 16643981396) (lf 12416639157) (lf 12416639157)) (node (lf 7181459491) (lf 12349243412) (lf 7181459491) (lf 7181459491)) (lf 3342673)) (node (node (lf 1826967) (lf 900819986669961270) (lf 1826967) (lf 1826967)) (node (lf 5033746499) (lf 1130507969470382092) (lf 5033746499) (lf 5033746499)) (node (lf 13503521126143398363182) (lf 12752191550) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 136347495530507))) (node (node (node (lf 1089541) (lf 8855464059666025971736) (lf 1089541) (lf 1089541)) (node (lf 96768164659336) (lf 1080992560946430010) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436448837) (lf 1130512369261789222) (lf 5436448837) (lf 5436448837)) (lf 17249018097)) (node (node (lf 5436088337) (lf 8486466129995403804700) (lf 5436088337) (lf 5436088337)) (node (lf 16174817457) (lf 1117012562409111628) (lf 16174817457) (lf 16174817457)) (node (lf 6376087627) (lf 16443621486) (lf 6376087627) (lf 6376087627)) (lf 3211559)) (node (node (lf 101715094462601) (lf 100067638165556) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576115755) (lf 126458870415456) (lf 34638576115755) (lf 34638576115755)) (node (lf 125909316706469) (lf 909828289865531414) (lf 125909316706469) (lf 125909316706469)) (lf 3506533)) (node (node (lf 12953329817) (lf 1080963973643927606) (lf 12953329817) (lf 12953329817)) (node (lf 55531042054213) (lf 16845537300) (lf 55531042054213) (lf 55531042054213)) (node (lf 141303419117745) (lf 122058542137406) (lf 141303419117745) (lf 141303419117745)) (lf 6641602569237720039448))) (node (node (node (lf 11074117765) (lf 8486313007608072929308) (lf 11074117765) (lf 11074117765)) (node (lf 15704883371) (lf 1026926274868314176) (lf 15704883371) (lf 15704883371)) (node (lf 101553310987325458780586000) (lf 16443064362) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3318163)) (node (node (lf 1220629) (lf 810742496564248620) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 15704342604) (lf 1482805) (lf 1482805)) (node (lf 794653) (lf 1071957875511640072) (lf 794653) (lf 794653)) (lf 3391797)) (node (node (lf 10404369013426299748362) (lf 981883680853688372) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 35738356244527) (lf 136355146301546) (lf 35738356244527) (lf 35738356244527)) (node (lf 1108016365720846534) (lf 1071957877122252832) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3252619)) (node (node (lf 8338730055520019054755) (lf 8634112154473037873206) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 16442900502) (lf 56630687948871) (lf 56630687948871)) (lf 2007219) (lf 98966247473176))) (node (node (node (lf 9740205143287027277830) (lf 963856087936090140) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130304007577741) (lf 125357211287616) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 138002669437008) (lf 14698569923) (lf 14698569923)) (lf 3260685)) (node (node (lf 99516339626117) (lf 963864884029259820) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 1035951066443415636) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843297) (lf 855785093665898508) (lf 1843297) (lf 1843297)) (lf 3408193)) (node (node (lf 86322065875085) (lf 125356405981236) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389089) (lf 1130514566271811592) (lf 106115691389089) (lf 106115691389089)) (node (lf 9224435015574619766954) (lf 12349390886) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1053936877918584843)) (node (node (lf 15369347237) (lf 117653516156986) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453701) (lf 1130534358689366042) (lf 44535120453701) (lf 44535120453701)) (lf 8121147495) (lf 8486367048604578218008)))) (node (node (node (node (lf 548875) (lf 1080947480969510936) (lf 548875) (lf 548875)) (node (lf 11879637157) (lf 1080983764853276730) (lf 11879637157) (lf 11879637157)) (node (lf 99739700883462732043010058) (lf 1103489671851704356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056427)) (node (node (lf 385041) (lf 1080949679992700956) (lf 385041) (lf 385041)) (node (lf 62126769446959) (lf 128649974677580) (lf 62126769446959) (lf 62126769446959)) (node (lf 16711950551) (lf 1130534361642156102) (lf 16711950551) (lf 16711950551)) (lf 3195163)) (node (node (lf 1253401) (lf 8634103141776224976940) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 8486529212276024311894) (lf 12416639129) (lf 12416639129)) (node (lf 15369789603) (lf 104463537258516) (lf 15369789603) (lf 15369789603)) (lf 3490133)) (node (node (lf 35736342732825) (lf 981884780365316150) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235326147) (lf 1130534357749841932) (lf 15235326147) (lf 15235326147)) (node (lf 131957436268774) (lf 13154844740) (lf 131957436268774) (lf 131957436268774)) (lf 136347495596043))) (node (node (node (lf 4630585349) (lf 126454038577176) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 900825484228100160) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1130525563401519142) (lf 6376005711) (lf 6376005711)) (lf 17248952513)) (node (node (lf 1812111379) (lf 8412724189696705167388) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 1080987063388209228) (lf 3959857203) (lf 3959857203)) (node (lf 6107521051) (lf 7010429355525432049672) (lf 6107521051) (lf 6107521051)) (lf 3326247)) (node (node (lf 10805780629) (lf 864790090139303988) (lf 10805780629) (lf 10805780629)) (node (lf 1414164371814629402) (lf 8634112179761805312100) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9003074083391570215076) (lf 107762206408726) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457383)) (node (node (lf 123708011454621) (lf 8486466144289054965814) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571876035) (lf 1130493676490096662) (lf 125907571876035) (lf 125907571876035)) (node (lf 9445818464107209818288) (lf 111063962566726) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 7895981166252251250712))) (node (node (node (lf 13221798021) (lf 819740899189112860) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 12885590080) (lf 26941055131685) (lf 26941055131685)) (node (lf 15034097864) (lf 1130507971886301232) (lf 15034097864) (lf 15034097864)) (lf 3514795)) (node (node (lf 46731190542357) (lf 9150404810258172526636) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740181) (lf 1026938369496236116) (lf 101716973740181) (lf 101716973740181)) (node (lf 12839366270349736509468) (lf 114358336749576) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3359031)) (node (node (lf 119857237680274) (lf 1080962874132234292) (lf 119857237680274) (lf 119857237680274)) (node (lf 1432179870104240174) (lf 1130485978969063432) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 1108016365720617126) (lf 122056528871456) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3449251)) (node (node (lf 55528894341157) (lf 131953610063926) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 1130493676758532122) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2023603) (lf 83567984459800))) (node (node (node (lf 106507) (lf 1053928081825677340) (lf 106507) (lf 106507)) (node (lf 8707709976289488486564) (lf 131954281152576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 46734814781461) (lf 138004682702958) (lf 46734814781461) (lf 46734814781461)) (lf 3244303)) (node (node (lf 810731505810817156) (lf 1116987273641558060) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957911) (lf 15033172052) (lf 101717107957911) (lf 101717107957911)) (node (lf 17248821471) (lf 1071957875780075532) (lf 17248821471) (lf 17248821471)) (lf 3178821)) (node (node (lf 846764701413228692) (lf 864791188308705334) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115288670369) (lf 16845438984) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906726061) (lf 828759099868315690) (lf 15906726061) (lf 15906726061)) (lf 100060658843659)) (node (node (lf 125906229502117) (lf 131948912148538) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 1130500274231050272) (lf 114912455614661) (lf 114912455614661)) (lf 7986798647) (lf 8043681219631762702360)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486466127796380549144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 15033172026) (lf 11879637129) (lf 11879637129)) (node (lf 14631395522) (lf 1130525563267301412) (lf 14631395522) (lf 14631395522)) (lf 2056381)) (node (node (lf 1140957193) (lf 981870486714220572) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446929) (lf 1026938369496236108) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101141145) (lf 16845979722) (lf 15101141145) (lf 15101141145)) (lf 3211553)) (node (node (lf 18143619751945) (lf 126455380754476) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184565) (lf 123159932829786) (lf 136902151184565) (lf 136902151184565)) (node (lf 15772442819) (lf 8781559987581718446100) (lf 15772442819) (lf 15772442819)) (lf 3277151)) (node (node (lf 53330676293657) (lf 1053942375476985910) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 1130493676355878932) (lf 14161633475) (lf 14161633475)) (node (lf 1974385) (lf 13960151120) (lf 1974385) (lf 1974385)) (lf 702645108646051864))) (node (node (node (lf 2483200005) (lf 7895981168451274506268) (lf 2483200005) (lf 2483200005)) (node (lf 58827831894059) (lf 1008911876090331200) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 1130500274902138922) (lf 7449731147) (lf 7449731147)) (lf 3187075)) (node (node (lf 5570256915) (lf 125354795368476) (lf 5570256915) (lf 5570256915)) (node (lf 3691405331) (lf 1080989262411497548) (lf 3691405331) (lf 3691405331)) (node (lf 1126021967331868826) (lf 82472499068936) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3309867)) (node (node (lf 10805780617) (lf 8486367063997741006900) (lf 10805780617) (lf 10805780617)) (node (lf 12953559213) (lf 8855491123045232099428) (lf 12953559213) (lf 12953559213)) (node (lf 65428391780391) (lf 93468823470106) (lf 65428391780391) (lf 65428391780391)) (lf 3457387)) (node (node (lf 2885984291) (lf 8855419040162426601526) (lf 2885984291) (lf 2885984291)) (node (lf 1026930679425286276) (lf 138001058545686) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 811091) (lf 810731499703140376))) (node (node (node (lf 319495) (lf 8264961085922410414108) (lf 319495) (lf 319495)) (node (lf 1351106279510458404) (lf 117660629778496) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5704933443) (lf 1130525564072607792) (lf 5704933443) (lf 5704933443)) (lf 3211529)) (node (node (lf 83417800140907063963435012) (lf 981879282807029804) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759972) (lf 14362001492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1576312652513886286) (lf 7453205258689818394636) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3359035)) (node (node (lf 2214830107) (lf 1008905279020630068) (lf 2214830107) (lf 2214830107)) (node (lf 12886466742) (lf 1130493675550572552) (lf 12886466742) (lf 12886466742)) (node (lf 1630363545429098570) (lf 96768029491236) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3187075)) (node (node (lf 10773348923200854310916) (lf 105558753935418) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023060679) (lf 138001058578458) (lf 127008023060679) (lf 127008023060679)) (lf 1859795) (lf 1080947480969297944))) (node (node (node (lf 1155085) (lf 864776895999770652) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 1080973869248512072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641372183) (lf 1130517868430622782) (lf 52232641372183) (lf 52232641372183)) (lf 3178773)) (node (node (lf 47832447000599) (lf 1080958476085788716) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 15301640276) (lf 135802102669463) (lf 135802102669463)) (node (lf 17248821409) (lf 111060070252556) (lf 17248821409) (lf 17248821409)) (lf 3227975)) (node (node (lf 1319067) (lf 1053942375476838454) (lf 1319067) (lf 1319067)) (node (lf 9445602264933595545760) (lf 1130488178260787212) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1080994218402152620) (lf 7231979454286396899370) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 5637619719)) (node (node (lf 1368103) (lf 123151745450042) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 1130514567882424352) (lf 114912455614601) (lf 114912455614601)) (lf 16712130743) (lf 83568521478168)))) (node (node (node (node (lf 1335443) (lf 8634058094784834912280) (lf 1335443) (lf 1335443)) (node (lf 12416491657) (lf 1117018059967332410) (lf 12416491657) (lf 12416491657)) (node (lf 128657491845314) (lf 1130496976098770982) (lf 128657491845314) (lf 128657491845314)) (lf 2007277)) (node (node (lf 2214731785) (lf 1053928081825890332) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333678096) (lf 14362001484) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 136354475983000) (lf 1130534362313244752) (lf 136354475983000) (lf 136354475983000)) (lf 3227941)) (node (node (lf 84122774184073) (lf 819754093328646196) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 128657491050586) (lf 12953526425) (lf 12953526425)) (node (lf 195719848542276) (lf 90170020102166) (lf 195719848542276) (lf 195719848542276)) (lf 3375461)) (node (node (lf 10625756967207516176400) (lf 963870381587464246) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 55530236715075) (lf 1130507970007253012) (lf 55530236715075) (lf 55530236715075)) (node (lf 202317723467824) (lf 107764890763326) (lf 202317723467824) (lf 202317723467824)) (lf 8412417942723020161048))) (node (node (node (lf 10000343173) (lf 810733699934355484) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 1080969471202000960) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 1130512369530224682) (lf 1712209) (lf 1712209)) (lf 3252619)) (node (node (lf 14161191059) (lf 131951865233436) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 1080990361923141708) (lf 12148170899) (lf 12148170899)) (node (lf 745549) (lf 855785093397463048) (lf 745549) (lf 745549)) (lf 3244337)) (node (node (lf 1269787) (lf 900818887158333492) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 136354743648356) (lf 12684992669) (lf 12684992669)) (node (lf 131407143526599) (lf 855785095008075808) (lf 131407143526599) (lf 131407143526599)) (lf 3482023)) (node (node (lf 11476967587) (lf 8634103147273783115830) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1130514567211335702) (lf 1630279) (lf 1630279)) (lf 2023669) (lf 8412526029114077249560))) (node (node (node (lf 40133852274697) (lf 8855256896282189807644) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460059301) (lf 8855446067257749012544) (lf 103915460059301) (lf 103915460059301)) (node (lf 102157552558725185994768402) (lf 138001461477438) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3326217)) (node (node (lf 99516339626131) (lf 7896071249239915102252) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 1053962166686400596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101321435) (lf 7010528436916257636364) (lf 15101321435) (lf 15101321435)) (lf 3244351)) (node (node (lf 1946329101) (lf 1080962874132299828) (lf 1946329101) (lf 1946329101)) (node (lf 175926223028256) (lf 138001058430984) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407411962059) (lf 104464611000356) (lf 131407411962059) (lf 131407411962059)) (lf 83567984181255)) (node (node (lf 15369281699) (lf 1053947873035026490) (lf 15369281699) (lf 15369281699)) (node (lf 1035945575462789314) (lf 1130514567479771162) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 2040053) (lf 7896071238244798824472))) (node (node (node (lf 81000834017446539126980612) (lf 900805692481929244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 13422461000) (lf 7449485359) (lf 7449485359)) (node (lf 14430134471) (lf 1130534361105285182) (lf 14430134471) (lf 14430134471)) (lf 3211543)) (node (node (lf 10256777044238889312274) (lf 8855401020266358947884) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 9076626847213796245654) (lf 1080992560946430036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181475939) (lf 828750302298767380) (lf 7181475939) (lf 7181475939)) (lf 3195211)) (node (node (lf 1269911) (lf 864791189650931766) (lf 1269911) (lf 1269911)) (node (lf 1597507) (lf 1130496974353940492) (lf 1597507) (lf 1597507)) (node (lf 62129856929839) (lf 882809992917844030) (lf 62129856929839) (lf 62129856929839)) (lf 12885426183)) (node (node (lf 10847144907794593103878) (lf 136347495596090) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495625) (lf 16442982432) (lf 13490495625) (lf 13490495625)) (lf 1117028512710705334) (lf 1053925882802569240))))) (node (node (node (node (node (lf 548869) (lf 1026904284635758616) (lf 548869) (lf 548869)) (node (lf 15503646887) (lf 14362001466) (lf 15503646887) (lf 15503646887)) (node (lf 58829979623499) (lf 1130500274499485732) (lf 58829979623499) (lf 58829979623499)) (lf 3080313)) (node (node (lf 11544002701) (lf 963856087936237596) (lf 11544002701) (lf 11544002701)) (node (lf 7449468967) (lf 123151745450060) (lf 7449468967) (lf 7449468967)) (node (lf 14430036119) (lf 1130525565549002822) (lf 14430036119) (lf 14430036119)) (lf 3408153)) (node (node (lf 118209782161559) (lf 8412724198492798189612) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 8634058128869695373398) (lf 101717107974297) (lf 101717107974297)) (node (lf 15504023779) (lf 7231979442191768993812) (lf 15504023779) (lf 15504023779)) (lf 3277139)) (node (node (lf 1827007) (lf 109963377180726) (lf 1827007) (lf 1827007)) (node (lf 13356277955) (lf 1130514566540247052) (lf 13356277955) (lf 13356277955)) (node (lf 132507192090855) (lf 1071961177267748926) (lf 132507192090855) (lf 132507192090855)) (lf 117653516222471))) (node (node (node (lf 872488965) (lf 9150611964845915668504) (lf 872488965) (lf 872488965)) (node (lf 101166211170440) (lf 15704342586) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388872717) (lf 1130514568285077542) (lf 44535388872717) (lf 44535388872717)) (lf 17249018081)) (node (node (lf 5436219409) (lf 8265123215508996046876) (lf 5436219409) (lf 5436219409)) (node (lf 131954281685164) (lf 14630469708) (lf 131954281685164) (lf 131954281685164)) (node (lf 6376087579) (lf 16846274670) (lf 6376087579) (lf 6376087579)) (lf 3227943)) (node (node (lf 10268893321) (lf 864790088797077556) (lf 10268893321) (lf 10268893321)) (node (lf 34638576050203) (lf 8855491120846208843872) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099008066820260036) (lf 12349259798) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3539301)) (node (node (lf 15101075617) (lf 12214501430) (lf 15101075617) (lf 15101075617)) (node (lf 55531042086981) (lf 1130534358286712852) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153054011731837136) (lf 130854635290686) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 774702702684110872))) (node (node (node (lf 13221601413) (lf 98966515908636) (lf 13221601413) (lf 13221601413)) (node (lf 128654404575394) (lf 1035933474257272896) (lf 128654404575394) (lf 128654404575394)) (node (lf 101553901350691461298454544) (lf 16845717546) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326211)) (node (node (lf 29138736029715) (lf 98967589650476) (lf 29138736029715) (lf 29138736029715)) (node (lf 169328347856932) (lf 16107044940) (lf 169328347856932) (lf 169328347856932)) (node (lf 696397) (lf 104462731952136) (lf 696397) (lf 696397)) (lf 3424565)) (node (node (lf 10537361555) (lf 1008905279020564532) (lf 10537361555) (lf 10537361555)) (node (lf 35738356211759) (lf 136355548954736) (lf 35738356211759) (lf 35738356211759)) (node (lf 1108016365720846502) (lf 104464342564896) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375481)) (node (node (lf 1351717) (lf 126456051843126) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 16845553686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2056439) (lf 819738700165857304))) (node (node (node (lf 13490004101) (lf 981870486714007580) (lf 13490004101) (lf 13490004101)) (node (lf 103915460010125) (lf 126456722931776) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569875) (lf 138003608961118) (lf 14698569875) (lf 14698569875)) (lf 3293453)) (node (node (lf 6641530511650192507012) (lf 1026915279751970860) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11437512784544503578662) (lf 1053965465221333076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338081) (lf 882806691430170636) (lf 6510338081) (lf 6510338081)) (lf 3440961)) (node (node (lf 103914386186389) (lf 126455917625396) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691323553) (lf 1130517864806744072) (lf 106115691323553) (lf 106115691323553)) (node (lf 9224444022773874507946) (lf 7231979452087373643814) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 98961147199499)) (node (node (lf 12148056197) (lf 125351037075514) (lf 12148056197) (lf 12148056197)) (node (lf 40136939708425) (lf 1130493677161185312) (lf 40136939708425) (lf 40136939708425)) (lf 8121147479) (lf 105563317338136)))) (node (node (node (node (lf 286739) (lf 1116976278525345816) (lf 286739) (lf 286739)) (node (lf 12416508069) (lf 14630469690) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385855918090) (lf 1130511269615927332) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2056411)) (node (node (lf 385035) (lf 1116978477548535836) (lf 385035) (lf 385035)) (node (lf 35737416605713) (lf 131948912214092) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101255833) (lf 1130517869235929162) (lf 15101255833) (lf 15101255833)) (lf 3244315)) (node (node (lf 18143619768341) (lf 8855464070661142249516) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622839) (lf 126458199326806) (lf 16711622839) (lf 16711622839)) (node (lf 15772475619) (lf 108861583835156) (lf 15772475619) (lf 15772475619)) (lf 3359063)) (node (node (lf 53328528777241) (lf 1008906378532192310) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624729795) (lf 1130485979774369812) (lf 13624729795) (lf 13624729795)) (node (lf 16108085482) (lf 909835988728627270) (lf 16108085482) (lf 16108085482)) (lf 688139))) (node (node (node (lf 1409392645) (lf 128653061865496) (lf 1409392645) (lf 1409392645)) (node (lf 32438747504683) (lf 109964048269376) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449747535) (lf 16443031590) (lf 7449747535) (lf 7449747535)) (lf 17248821441)) (node (node (lf 5570207763) (lf 8855446047466539712540) (lf 5570207763) (lf 5570207763)) (node (lf 3557187603) (lf 1117015860944044108) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 7453151213295266594824) (lf 52232909840411) (lf 52232909840411)) (lf 3162411)) (node (node (lf 10268876937) (lf 7896071253637961613364) (lf 10268876937) (lf 10268876937)) (node (lf 1414164371814563866) (lf 8855473108646722584676) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1099008066820014244) (lf 111060741341206) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359083)) (node (node (lf 123708011454617) (lf 8855401025763917086774) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907571875973) (lf 1130494776001740822) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153054011731607728) (lf 114362497499206) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 8412490000317058220056))) (node (node (node (lf 7231862348606289805445) (lf 819740899725983772) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 8412679173491640680512) (lf 26941055131661) (lf 26941055131661)) (node (lf 16107839688) (lf 1130512369932877872) (lf 16107839688) (lf 16107839688)) (lf 3547567)) (node (node (lf 29138736029701) (lf 100067101294636) (lf 29138736029701) (lf 29138736029701)) (node (lf 99517816152213) (lf 1035945568885194836) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 122054918258696) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 1286173) (lf 12080218164) (lf 1286173) (lf 1286173)) (node (lf 1432179870104207406) (lf 1130488177992351752) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 9076870067985174806694) (lf 828755800930730020) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473785)) (node (node (lf 55528357404677) (lf 136351656640566) (lf 55528357404677) (lf 55528357404677)) (node (lf 98531217821735768159698950) (lf 1130494776270176282) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056419) (lf 83568521330712))) (node (node (node (lf 221195) (lf 1080949679992553500) (lf 221195) (lf 221195)) (node (lf 8707655931444491223180) (lf 136352327729216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704818709) (lf 1130511271360757822) (lf 5704818709) (lf 5704818709)) (lf 3260687)) (node (node (lf 810733705035423876) (lf 11543347244) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 105015777091751) (lf 1053967664244621396) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321377) (lf 7231979437793722482700) (lf 15101321377) (lf 15101321377)) (lf 3227973)) (node (node (lf 846764701413228684) (lf 100060658876470) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197630113) (lf 1130534357481406472) (lf 141300197630113) (lf 141300197630113)) (node (lf 16175177957) (lf 96768432144426) (lf 16175177957) (lf 16175177957)) (lf 100061195714571)) (node (node (lf 125905692565637) (lf 136347495530554) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 138001058627616) (lf 13490512069) (lf 13490512069)) (lf 7986667575) (lf 8412616101106624823320)))) (node (node (node (node (lf 1204357) (lf 8634040080386325397528) (lf 1204357) (lf 1204357)) (node (lf 12416508041) (lf 1035953265466703930) (lf 12416508041) (lf 12416508041)) (node (lf 15705137346) (lf 16443015204) (lf 15705137346) (lf 15705137346)) (lf 2105589)) (node (node (lf 2214731789) (lf 1008892084881096732) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 1035945568885194828) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711950489) (lf 1130534361910591562) (lf 16711950489) (lf 16711950489)) (lf 3244321)) (node (node (lf 1261025489527685140) (lf 128654404042796) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12416622745) (lf 125358956118106) (lf 12416622745) (lf 12416622745)) (node (lf 15772442787) (lf 122055723565076) (lf 15772442787) (lf 15772442787)) (lf 3318163)) (node (node (lf 10625612834976674545680) (lf 1080963973643862070) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 15235375299) (lf 1130494775867523092) (lf 15235375299) (lf 15235375299)) (node (lf 62129856716849) (lf 1071971072872398928) (lf 62129856716849) (lf 62129856716849)) (lf 7379400274593406222360))) (node (node (node (lf 4630683653) (lf 8043555121041219354652) (lf 4630683653) (lf 4630683653)) (node (lf 58827831861283) (lf 1026926274868248640) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 138001058709546) (lf 6375989319) (lf 6375989319)) (lf 3195139)) (node (node (lf 10134659219) (lf 126454307012636) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 1117018059967332428) (lf 3959840787) (lf 3959840787)) (node (lf 1126020317460381850) (lf 828750301493461000) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3391789)) (node (node (lf 12416458905) (lf 8633941016587685855284) (lf 12416458905) (lf 12416458905)) (node (lf 12953559197) (lf 9150639028225121796196) (lf 12953559197) (lf 12953559197)) (node (lf 61029808136231) (lf 882806692369694746) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)) (node (node (lf 2886000675) (lf 119858981978166) (lf 2886000675) (lf 2886000675)) (node (lf 1026930679425286276) (lf 1130507970141470742) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 811059) (lf 7084360455804573614104))) (node (node (node (lf 581639) (lf 8412535038512355262492) (lf 581639) (lf 581639)) (node (lf 1351106279510458380) (lf 8634058116775067467840) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5704933395) (lf 16443113520) (lf 5704933395) (lf 5704933395)) (lf 3227913)) (node (node (lf 83418980732527781374738436) (lf 1053936877918699564) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759956) (lf 1008926169741606996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1576312652513853518) (lf 828752500785184780) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3391803)) (node (node (lf 15944730714125) (lf 1026919677798547508) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 1130494775062216712) (lf 1581121) (lf 1581121)) (node (lf 1630363545429098538) (lf 855785095276511268) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3219847)) (node (node (lf 88255274414894044026257412) (lf 963875879145439290) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023044291) (lf 1130507970409906202) (lf 127008023044291) (lf 127008023044291)) (lf 1859763) (lf 10201022488))) (node (node (node (lf 42334217805837) (lf 8265006121918684200988) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 13422395464) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856248672326) (lf 1130525565012131902) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195157)) (node (node (lf 47832446984211) (lf 1116987273641623596) (lf 47832446984211) (lf 47832446984211)) (node (lf 7010591510958326464662) (lf 1080990361923141716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1153045214564843680) (lf 122055186694156) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3260743)) (node (node (lf 1319063) (lf 12214288438) (lf 1319063) (lf 1319063)) (node (lf 9445602264933595480224) (lf 1130491476795719692) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1957999) (lf 855785096081817648) (lf 1957999) (lf 1957999)) (lf 5637619723)) (node (node (lf 56628540137507) (lf 125351037141050) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490512009) (lf 1103496268653133856) (lf 13490512009) (lf 13490512009)) (lf 16577781975) (lf 963853888912982040)))) (node (node (node (node (lf 1597587) (lf 119856968712216) (lf 1597587) (lf 1597587)) (node (lf 12416589961) (lf 15301640250) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921925) (lf 1130500274633703462) (lf 44535388921925) (lf 44535388921925)) (lf 2007229)) (node (node (lf 3288473609) (lf 1080949679992766492) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 1026940568519524428) (lf 12953460909) (lf 12953460909)) (node (lf 136353804779672) (lf 16443490398) (lf 136353804779672) (lf 136353804779672)) (lf 3260709)) (node (node (lf 101715094462613) (lf 819754093865517108) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711688377) (lf 131956025983066) (lf 16711688377) (lf 16711688377)) (node (lf 195719848542244) (lf 855785094336987158) (lf 195719848542244) (lf 195719848542244)) (lf 3391845)) (node (node (lf 10805813401) (lf 1008906378532257846) (lf 10805813401) (lf 10805813401)) (node (lf 55531042021443) (lf 1103496267847827476) (lf 55531042021443) (lf 55531042021443)) (node (lf 141303419363505) (lf 108864402407486) (lf 141303419363505) (lf 141303419363505)) (lf 8486204919017992585240))) (node (node (node (lf 11074084997) (lf 810733700471226396) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498147) (lf 12885524544) (lf 129204227498147) (lf 129204227498147)) (node (lf 62127843434569) (lf 1130514568553513002) (lf 62127843434569) (lf 62127843434569)) (lf 3260675)) (node (node (lf 12013723795) (lf 136349911810076) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 1117019159478976588) (lf 12282388643) (lf 12282388643)) (node (lf 745501) (lf 882806691161735176) (lf 745501) (lf 745501)) (lf 3260721)) (node (node (lf 50031738724379) (lf 8412616116499787612212) (lf 50031738724379) (lf 50031738724379)) (node (lf 864795044384964764) (lf 128658296356966) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 135805726941383) (lf 882806692772347936) (lf 135805726941383) (lf 135805726941383)) (lf 3359091)) (node (node (lf 11476983971) (lf 8855464076158700388406) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 1103496267982045206) (lf 47834058006599) (lf 47834058006599)) (lf 2056437) (lf 8486313005409049673752))) (node (node (node (lf 9739988966106397196292) (lf 100066027552796) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119232770189) (lf 123158187999296) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 134703329247300) (lf 14698602707) (lf 14698602707)) (lf 3178765)) (node (node (lf 86321931657349) (lf 8043645201829859950636) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 1117012562409111636) (lf 1499191) (lf 1499191)) (node (lf 15101321431) (lf 93467883945996) (lf 15101321431) (lf 15101321431)) (lf 3277119)) (node (node (lf 88521223397525) (lf 12080283700) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926222913568) (lf 1130507969201946632) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407411765419) (lf 108862657576996) (lf 131407411765419) (lf 131407411765419)) (lf 83567984181259)) (node (node (lf 125905692565667) (lf 12885426234) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200129735) (lf 1130517866014703642) (lf 126458200129735) (lf 126458200129735)) (lf 2007269) (lf 8043645190834743672856))) (node (node (node (lf 95118293049477) (lf 7896107269240841109532) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 126457259802696) (lf 3154468903) (lf 3154468903)) (node (lf 14430134423) (lf 1130525565414785092) (lf 14430134423) (lf 14430134423)) (lf 3227927)) (node (node (lf 10256777044238889312262) (lf 117659287601196) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076653869361651826838) (lf 1117021358502264916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6778806339) (lf 87970862596116) (lf 6778806339) (lf 6778806339)) (lf 3244363)) (node (node (lf 1564827) (lf 7896071254737473241142) (lf 1564827) (lf 1564827)) (node (lf 4765294659) (lf 1130500272888872972) (lf 4765294659) (lf 4765294659)) (node (lf 62129856897103) (lf 891817192172601406) (lf 62129856897103) (lf 62129856897103)) (lf 12885426187)) (node (node (lf 10847144912192639614982) (lf 688186) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027399305) (lf 16845635616) (lf 14027399305) (lf 14027399305)) (lf 2039929) (lf 1080947480969445400))))))
set_option maxRecDepth 524288 in
private def p25104 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c41244e77836e07f2739c60f0c1a1062721c6150c22174c2e382fd06f60d52714c38508ea0f3a048c60f0c1a10d421c8c511bda313a045c8371ce6022c0bc8c6b050601c47218e27041e0bbc10b835506ae061c0c180911cee38a45bb8b7316f22e9c5a44e7797da301c5ad8ba7176538a6038824f01320022048c60f0c1a024421a843b087238a473acded190d39ce0458e431ce3389c6234e6f8cfe03e2736c43b02f6310a735c05f000603e214dc29b012539a603c82971bc319843ab86ba8117022c107808b1c1620dc30a8611030e060c0bf817906f60d5416f8211176a37846254e679cc6024a6f0ce5f1bc139963a2867e9cc719fc72dc7450cd937865ae805304fa027c5f78bd51cb6044c058866f1bc203e214dc6710536398632286c0800f001c1e4400984fa183c30682971c2e1ae4004805300ae18d45d88bbb0d5e37b411d85531779397e037807117a1397602280849caf395c6044e5982d2383a72bc24d186d38ce3aa867a811718543098e0b04da20dc0c3818302fe05e462380710506022c6038bad179a2f9c60a80a30876395c71981131812085c5aa4e57829e054404080431729022e41b8e0b188e0a0c03881790306061c0458bed1766315421d8ba71cae2d6a719c0531c65395e10b8c4a974f014c015809d0226240602f8093174e194a045c8371c16395c62381b5050601c40bc817f0306061c30a861304da183c30685cf0b8e09340458e5905de0d541058357052e151435c8ded0c6a1abc11d8553177a014c714408b8c1e183404580a3120210645fa4e5b976a319c029843b01253966307860d176a014c480841918c5240614180710c1e183421a8553120208ec35886390cd6024c0518bcb095e2fea72bc0190c2a184c7058e5184da0212607cc0f16aa0f9c6084e29850601c46288c1317ea324412680a30876385a705c60d1ca520de30a86130c1a20dc7058e291ca239561368e53837e0922728ce291c9a31b2727c531079d39361b18e4585de0d52714cc331c9a316c72788371c8a096c624827f00e201540c38ca31c1a024c336863d0d4e386416f8e289c9f393462d8179180202745b781831c9e38a671483549c9f174c2e3821f05f939367058c1b186606cc41b824b02fe2f940378e4d1c96028c0bc8c009c9b38340c38ca29c9709e402a80931c2e19b41ab863d06aa1a9c16f81fa9c17391441b824b04be098c6248c5b00e209dc0c3818302f2328c5e48c011c1a014c05180930cda18f43538e0b1866385c70c835705be0d52705ce45106e097c624807104c6316c13b8187194638340c18bc900a605e460080a3012619a431a86b904960a5c1ab8e0b06a9386e70b8e0d1c3539263aa86a29c8b2e3441b8e4302f2300404b806d0c2a184c7228c4904e6061c0c1817f19462f245f281531c96044c7244e4b80a63834320809304fe08346194e4984362dba723c7570d1939165c688371c8605e4600809700da092c307860d04b2092460d8021006205fc5f2815300f2197c31a868b030e060c20e8ca31792325c05884af0285390e30a86130c1a09c4720c2751c7f06f41244e3d8eaa1bc271dc68d1c731d5c3354837906e31b271bc6930331190605880530c8120de7138c4902f2300441b8c5b06c60d5416f82f105de2f246198053036e09fc10c821f03f6306c5b786a3005602740898e358c6a194c02f48379c4e312441b824d1836093c5c68045180208745b78e35029e020271ac051014609dc0388187030605fc6518bc917ca38340898e338162024c320c6690cd619b431a86390c7a1a4c346867f0332050c26880fa887f028c02a81970d261a5c34c86350c7a190433486a30cae1afc04981fd00ca017c14e8531078210fc0168c8d193a0fb46414e3183f638be3408e2d8e6e1aa2704c0f900be19ec3aa865291f71d5c33b48379c12183c30685d10b8e061c0c1817f02f2328c5e48837192e37b4646848908ea23ea715c75b0e7d38a61b18c6c9c4f18341224e2580760212711c6450d5538860d684f68e631d643984e1f8d56387604986450ce1386e0bd8ca29c3306dc0fd4e17852e38560498e138d722e9e3aa8668906f2f946008ba70c2a183c25788371c2305bc0b6804301092e9e0a7815102a62e9c5c68e0f80860202706c60f0c1a10dc219873b991a37b464b464b8c961cea705c2ef18d938260c3817f1946129c5f24e078c1a164a369c5930b51193e32786d29bef37dc36a4e05820e0bf2701c5e50c0137ce6f986d49c030ab46ffc605059237f63a48dfb8eb21b12324c74b0c921b9c1ad4df98bba189430546518ca21b8a366c75b0d9937de3ad86c29beb0aac164490781ea0ba23a1c9070986239a344c7430b75193632686889be71d6c3a3470f8eb61c3a363c74d0d8d37c614a819306bd37be00b801f076509760de825d048137b61c7841c9bd71784188833305a937a614c8de78d461d5435c4de5866a188a6f1c12b00d5378639b86809bbf04dc2504ddd826a376e1ff806a9bb304d46ebc3fd00d537560bd8dce9ba702dc0744dd18c1a289a380c7550e01373e5b284af16d137361c4841487db0fb46e5c38707b537261fa83da9b8f0fec0354dc587ea0f626e1c3370c4537060df82409b7f180c28f8dbd8e921c7e3ac871e9b7717a43024db9852216726dbc2b106860caa6dac1bf0415) (q (ReplayFast.packedGroup 6 0xade06a82b702fe2f8a15bcbe31ba2174c2e3860d02fa0adc109830118f60c9433ac60d1d4e0d0c535465186b6194436a42b782fa183415b8325853e245a15bc60d14d6174c2e382fb1ba2183462e83431395035606a8dd0845f05d41bb41619bfa0b1a06ac0d502fe2f5406a824b1c4e183431e8179030605fc5e58ba917a219d45a78113105d035606a8325056e1b543ad86e302c23134117821918160d6c490422f864a31720b0c0d5064a2f5c0be8bb70496389c61c822f056e1b543ad86c3049a093c5c28ecf173a02ac0b0832f855a0b1a06ac325056e1b543ad86c304960ac4197817f1c4e30e411780d5184626f662e820f0426302c1268c4c81ab05fc1258e27187201c40be8bb718ba03541268c4d043e2d7c0c0817518ee2fc45d3896988661f067398c7281ab3174125860d18160b1c10e821916be313406a8b85049e30e40de824681ab027c768817d176e3b3c5ce80ab022239c476480d4865f0ac416f8325056e1b543ad86c3049618345eb8e2706aa2f440c1817917522f2c5ea863d06220d8c33a8bd3169e093408982c70f810c96125860d064a0cbc158834314d624dc30683410496174c7668deb12d209142df85cf0c26183460c8c04865f0c941a0832e856f0adc1a0832506620ac4197c9bd02fa0cba4dec24b0c1a24de1228bd0864b0c9476a8ed2924316fc2e786130c1a14a449b8981137a0734490493786120c1449b81cd14c13b4e2df85cf0c2618344e58ed7179a3b641828ed29db318542df85d30b9e184c30682d51da53b5e5ea824b1dad3b56192824b0c1a0d0c5358ed517aa3b5e10c8bd3049e39745ba4ed58b7e174c2e786130c1a2f346f58ed392d230660e6852916710c9619283410b7e174c2e786130c1a3b4c1a18a6b1d9a37ac4b485291672073460c4ecd8c2a184476681c70c1a0c7c1888b4512d20b1c36586eb0ea636ea769c17d06820cba766c17506e90cbe2df85d30b9e171c309860d13960bec180830f060a083c1038b4512d214a459f85e51672073427d8dbe856f0cb419782b705620ab411781608cef05f417d41618cee05840bf8b4f17aa19d610f821d17a609345e6416184962f5c5af817d176e3b345c28e871d9e05845ce8bf1021e05f45db8ecf173a014c07c867b0d021d5439b86750d52035470c8035184608446054ecd84a2093c605821b189919de7668bd70cee05d45f8467782fa2edc04e81131da20144125805f0ca619543aa87570d4619dc70c8c2301aa2e14128824f1816083462640d58c1e3b3c5ce80d5029e053400b80809d9f183c7674ed18c1e009c0148b85173a3b3e05c816502993b36028807102fe060c0c3817917522f845e5809d022603e434087370cde024c765c4331ce62f72490c30906222482764c6770eae1952763cbd10aa62f726e7cdcf169d3aee2d8858e9c87390c14586150c223b1c75d83549d8f390c74885d30b8e0bf60c182fc9d8b173c2e3860d1d87152c2c94ec184ee09e460e4e9185160a3c30a86111d223aee0bc837a9d230d541038e069c87389c145860d1d220a3c0bc818302fe061c2c9858f1cbe165472182170a860a4c7608bb1169a2f0c13b80511d763852760c2931d7f014c62382771c2a3af66508ebb886e10cc75cce731909390e30785cf0b8e18345d78c1d17d230b42a5805304ee028c6f68e150866309a5b8c4370866390a0abc1571d722dc40a88b749d7305640a98b9082af2e4c5e5815716ed3a4631e8e909d6f028c5bb4e919d723abc0bc81f51c4e173c2e3860d1d6e026405380a30b262ddc5fc8e910a952e565ca810f17593ae675781791c4e0a4c75bc27903ea01542e785c70c1a061c2c9858f0b2a05fc2a58e5f077a3adc70a8eb30866310a75bc27900aa18342c9858f0a6216546f48e769d5f0a2c14746af8eaa1aba754ceaf1d522df275ac11300bd3ace307860d187e37b461e4eb18e8a1a9a757c253049e3012755c6971d4b1d1432b4ea38c1e18345b28ded16c539c602a8ea49cc7183c30684350872390e6138ded184918e602980931cc60402147c28f0a6b39cc64a43659c4e30fa149c0a3013e2d42147cc591c8614d4051828f06ca2ffa147c5351d4639c40db88370aa601540398c5904fa184c308860d06aa0b7c70c86a50c721ac411d828f052616a45344535906e39c42a98eab1c863a8c21a80730a6a3162725c60d14d518f618e830d06a914d60db805504fa18347258093049a19b431e86a71cee386429a82df05c20d5418f831112d22d141638ead9bfa180a738ce71188e092c7518837086a01cc62c860d049205e40d88e4b01462ffa755c183178d390e045818302f2390a754c24d16f1378e01e8de29d4f18344e54ea58052017a751c08b18613a86613853719093a7e3ab86609c2b385414c4e9d8a6e322a74dc60f0c1a2f3c5ee85371bda2f6a74cc0a302f62fa274bc669012538ae2dd8e2b0e393a5602280809d2701c402a81b71cee08ec35287570d613a4601d83f500d5396e72d86a69d1f06b41bd4e8d80aa39da745c153012601ec744c6690eaa197a743c03b0101048e30a864500d6048c08e816c8c8b185401d803d02e118d621a84391909001e35186ab0c6a191432986f9000d3a163368092800f001c0314e8381260f243368e818e8a1bd273fc6ab0e2e1be273ec05500ae309273dc1fd1cf3) (ReplayFast.packedGroup 6 0x3ad275fcc0f0dea1d14336817500a2016403882811de6024c04e82931cf3084c5f646f78aa630646004231981e1bd43a2866d02ea05fc0288231041e30146058be700e20a0473c4231981e1bd43a2866d1c1605d40bf8c37046201c47798c0a846305fc32c8e0b186e303c37b87370d021bd43a2866d05be04f406a8175030218340dd820b041a39cc63180730aa631b42c785430b2a3bcc5f88eef189a02741188ebe9de701441408bef1cf302740494c1186b20a72607c6591cf23bcc607820f18d5303e02880590c1e18346098ded083a30441be838908ea303c1e34c059c1630dc1078c049de71964028817f05be39e47278e0b1de6311a727c60f0c1a31cc6f6841d18e200841be84751c9e082a779c0710cb205d41408ba717fd39e67058659027a03540ba817f00e639e42a98c3917d60a2461b820f174e301273cc2df0cb2014473c8ef30a6238a463685431822083c6304c6d9836083c6364ef38c1a082c2c981bb183539e60398e0b0cb205d40bf860d1de6164c0398e0b00a214c4714854318e22fcc73c8c3c9de731f46008c491cf30a045d34bb980a2183c3068ded083a2eec010837d0712082c5dc85310ed70f9c1e4465982fa2f1a047c175030205fc0be8051011e19645d58bb7178602741428ef30ed63bd4049866d0e8a1a9c3068e1903f639e45d8476b82fa05fc32c8bb7050a05d45d5809d011e174c2e381f5060204f406a80510c2a18441bb8bb306b21dac77b465982ea016477f86591d9302741498bec8cb3023c0ba818102fa014432c82851c1239c40898b9317f63b3c5bb806d1e0e1aac38b8ec89e0f183470c81fb1e0739e45f54e0980a239ac38b86ab03f6003c0028e089dff023c0ba818100a2183432c82851e063bfc5fd81131cd61c5c3558e1903f63c1673c8c429cd7014432d86831cd53c0e32c8285011e05d4028809d012a2ddc7678ee517262fac08880ab1c3238bc07c4eff8cb20a1404780510c1a3bfc39b866f0d5207ec100800b0a62024c2c98f018876383277fc08f1dfe03fc7804e5b9cb60802780c17517fd3bfe047817d02fe174c2e381f506023bf232cc08f02fa05fc2e985c703ea0c040ba818100a2183c7688bf118ee0274089805f0cb21cdc07f89b69dfb183c4db4efb97ea37b45f940ff8d321a04028860f022603e407f80a909a205340a781989df3024c1a7866f0e6e1b7a778cbeb1dba2f9a5c7c0510c1e044c07c819701523bc2047c08f027a03540ba817f02fa014430a861117562edc04e8285171e0ddc77683590efe3bde0be8175175605fc5db835903022f0c7798e170496389c5d8823313bd2e3e0be818117863bcc0bf8bb7050a05d45d5809d027a0354028860f0c1a3bd404986690eaa197c77b8b73004e3be47388b8f017205340a7807b00f2092c20c8e27177a2ec42108553178230645e44ef982fa3bdc5b9802703022f0c779817f176e0a140ba8bab013a014477a89009c6b38d43344ef782fa06045e18ef302fe2edc1428175175602740288ef5012619a43aa86531d9e2e3c014811500bd3bd6038806d17623b945b94ef38c1e18342198437177a37b45dd408f82ea05fc028860f0c1a0b8c7688bf1013a044c02f86530caa1d543ab86690cf61984777808f04f209fc6268c391c4e3b94124824b170a007403c8ef1829e0532777c17f02ea2fc4089809d030231dc028860f0c1a3bbc5ce80ab01f611d46388ded18e601cc21980929ddf05fc0ba8bf1013a060463b80511d9e2e14036896901253bb662682e317653bae0588071064e0b8c0a08ed51cca1a3a71cc015012638e431b4ee98ce208e435ac7170d6938fe3068c071c7e30d2178c2f112413b9e7738be49dbb06f476e4ee7864e3122377c7450ddd1bee37086fa9dcb183412d82449d133a240494ee38cd6024a71dc327012638ec0a047018126111c38086689dc302740ba8be8815b02b40558bcf02fa2eba76fcc35064e31325c1c14f02a6390c5c14edd8c1a3b6e12c82469ce304447384ed99d56065a76bc09d012a2fb45f38e4316ed3b5605880f89da701c411c4ecd82ea05ca764c671012610cc7398bf48daf1d6436b4e9180a202740cb80f91cca1a5a738c1151755390e1318e94913b1d2c37347a18f42032c068889c8f43202c06987a09c0f0f9c5ec4dfd8d6a005438b86429bd31cdc3374c198b42163a530c3d5091124861b183548e971d343a5470b8ce2024a371cbd702fa2eda36ac7590e150ade08782c8845f0ab416440d581aa0adc36a86e3045e31ea192c249187108be0be86150c220c94530822f1241298630a85d30b8e184c18082fb1c16083c1368a60864b18542e985c70c26298433a830105f6382c192467586ae19d46e849218c1a3062371c6d517ae0adc06a86150c2237a45e786e306e60ddc18489209bd3382c30a861314c209b41078bd4983319d44ee4a618c1a245a490c60d02ee2ea417189ca8dc71b5449086e302ee2f2a490cbcf17ae174c2e3860d17520c04171867512e91b8e15b8bd30daa2f5c306835914d51b5615b80d50c1a0a3c0bf8bd30daa2f3c02a82790dc60d5470382df02f214c42c78bcb040216540518de88dc70adc06a817f17a61b541478357179e09e402a860f0c1a05e40c38bcb1d8a2f840518ded17ba01cc2198e168dab390c30a86131c163a44192c20f04d9))) (q (ReplayFast.packedGroup 6 0x1440ff8bcf184630843328b7b0692053c0a88b971c1e1a5460e83271616196409887ca9617023c5e78c23183a0c9c30a861106ee277a34ac24b00a23b9412f8c1f180609ec015829700be0efe75286bc869319945bd808f179e02b4089809d00a218340cb83bf0d320d241938737183a1afc1228ee504960a5c60f4665811e2f3c03780ad02260274028860d02a6065c1df8699064e1cdc60e8665048a092c01380788cb301bc3068ee51c8630746018281064e06d41df8151172e383c12582a30472163c3588c330eae398c77143bf816201bc32c814083ff062c0478113013a014430a861105c62f5c62e832500de02c40ff814f02de1a540cb83770d2e1a6477287450e6e30e431d86570cfe19bc13f80fb012611cc5858061002a0f8c1df837d07b231c2585c02b0432302a0ffc2e3161502b61ab80ad05be0d540ff82e30d2a2c2a1f7c3ef07b12c2e37b808f17ae02c40c580f10312044c04e80510c1e2e3c03086530eaa19ec07d847309c613945854b8f804a009c0418b849617023c5eb809d00a2018432b87450d2e2e3c0cc43258c1a06c40db83248def062c078808f03120f8c58586f718e92c2e1f48b0b090231c237bc08f17ae02c40c580f10312044c04e80510dee03ec33d87550d262e3c0cc84e508992e3e0a88153173a03fc5c246f78c1e11cc27584e28d2b023c16f835505c62f5c058818b01e20624089809d00a2183c0a786f703321a5c3a286570cfe1a5407d847309c62c2c2758c7496170f8c1f483eb18e231bc1c383d88def062c04782df06aa0b8c5eb80b101e2062408980510c1e1394271847301f619ec3aa86530d2a0f8c2408c7107d2113463a469582261a3e04e805100c91966307868f0d1a1d143ab867f0d2a03ec0cc847309ca138a0ffc357015a0b7c1aa81130316023c30a8c23068630843eb81ff026205b20ffc08f179e21c40a88153172e2dec07fc043010502b6089809d01e2023c02880ad01ee2f3c0378ed50cf61a043aa87370ca619bc07f809303fe300c11ac02b00bd07fe04e805100be00940138b7b1c86020460f825f1d810536013823481ff183c2e985cf0b8e18347318b71186630b42c981870602308c77e86750812309c6f6854a81ef044c04e808f046203dc5e9814d179a3b7407f8bd0829b044c04e808f00a218340d98e091cd60a1c38b8be50d5607fa07bc23101ee044c04e80511daa19ec3aa8653029a2dfc013805e8463044c04e82791c11053602881131daa1a0439b86a90cf61d54329809d0c1a0534704805f050e0014015823103ff07fc1a2c5310b2508d60a980788463312476e8c1a829b044c04e80ff84fe3822056c0ad0c2a062c047816f01ef014408980f71daa19ec3aa86530d021cdc3548113013a01443068e0900be09e413f8287000a00ac71f81ff1dca14c42c98c4881ef044c04e808f1c1209e413f8bd31dca2f42056c08f029e044c04e80f100a2183c3068bcf00de02c476a86810cfe1cdc3a2866f0d1e05040a180ad0832309a056c06f0ba6171c2578c2d030e0c046118675068a1024049408f8c1e174c2e3860d02fa05fc0c08175011e196407b823106023b846118c2d17d23ad475f8c1d1c4e0924125801d0042053420e814f184e01cc05683591dfa307c07f8ee50e6e2dec3328078815b044c75a8ee1032e3a4434c80ad0e6e2e5c3328ecf00f22dea118c60f0c1a382c11886f7181e08d237bc07100e60f2e7398c3e846b08c470580f70cb205d40c0817f02fa014411a8c3917d6027408986f7012619b41e58745000639ba37bce0b17d6171c308860d0ba20a2413d8c49186a164c2c785a10a8613dc6208489187a13a423a8b0a879719640ba8e0b17d6044c04e86f6846b19640ba817f02fa014430783cb046a39c40898bef17e21bc45c98281004e02e4049814d0cd2053c3aa865f00f2093c73c4235879603dc32c817f00a208d40018ed101f20a0473343cb82ea016404e829307962fb211ac17500b208d4764817f046a280c480c0511201280e1408277189908d61188659027a03540ba818102fe05f402885c70c2218342e883cb0dee024c1408283046a2fc463e85930b1e16842a184f718ea122463884e908ea280a37bc0511c691bc65bb8ecf17250f2e09e80d502ea183404e80a117f239cc37b8bf48463382c07b865902ea06040bf805118ee2fec621809d00e20a0411880930cd219b43aa87450d2619fc5c7835918ce084c62a423183023bbc7398c9081ef19640478175030205fc028860f0c1a0b7c1188c2d18ee2fec705809d0226310c63380710502083c60a802b036a2e9c02f86530eaa1bc43198eef192237b420e8c8700420df41c4820b002a31fc29880f707ce0f2a777c60d086210d46438ca30cc3150c2c942318cb2023c0ba817f00a2183c30682311dc2308c5f4811316e23ad475f8c1d1c4e0924125801d0042053420e814f184e01cc77787570cc201e45bd8ee5183e0d6413d8e169ddf19ac34a8093068e065a75fc08f1d6a2dc432c817517d2044c0bf8c231dc20144038828112013ad6013802916f63b3c5cb4b718c1e18345b842318c1e18341188c0f886610ec21b8e0d0b26150c20c8c84846319640ba817f00a2303c37887550ca608c40158ebf1d6a2fc275fc2310056303c37887550ca6382c32c817500a23afc5f58eb5813a) (q (ReplayFast.packedGroup 6 0x129c33787370e2a173c2e383bd0a9e199461384af09ce1352332c43b00a201bc049866d0e8a1a9c30685371cf619663078c3f095e2c62253c0510c1e1834201841d00420df41c48249187630742538eb2802310ec208805100de024c33587570dfa1a3407881770306183c30684190021129e29b876a802301bc21d81ff094e31cc25785530021129e3078327094e283a0ffc60f0c1a07fc5f846578aa6282a208c0f102ee060c02d808f0c1e183404e809f012a2f2c5f88bfb18022fb45bb8ee51ce62fac0ffcbf5064e154c2578a0a81e300045e340659c3e07f202ec09f01422ecc2d08bc08023104400881550285016e0008185178d00062e985c701e20004032805d03fe0d04180805b05c61964142834101e2023c02886650312195c0d981fb069f1a9c3a286dd069d19960bd8bfe82a3183c306843508723bea02dc00100ca01740ff82e301e2174c2e383410602196414280510516027c14d805b02a21994651415185c619641a086150c2218340bd837701ce05444c0466580de0a143328c430cf70c9c4bb46658c1e183412482450042092c20e8e17086a324202dc051050a0b8c04f829b0cb201bc047805b12ee199421d8ef88ccb183470d8ee70496091214dc60d0b26163c29885950536080232cc08f17c5195e4bb83271c7e195c1b689828caf30dc76e8c0883ff07fc63d4641850e014404f80930cd219b43aa87450d721a9c14e81fd0af2392a21fc2790c1a164c2c785310b2a07f414dcde7053907fe00084d303fe0174032808f0c1a05e45e5829b087e09e413f828717da2fac6008e270546163a21fc0510c1a2fbc1b18bed013e10fc60085930b1e14c42ca829d0d7a1d1435381fd1cee3c0a2bfc24917d510fe2bb828e80bb0004047805d09a610fc5eb81791795134e0bd818717e110fe000805d03fe0d5c14d8c7a86970f6c1f1806286931d643a085ba85370194000860d02f20d5416f805b04f209fc1438bed17d6300471382a10b1d016e02880b105362fd4257843300de016478386ab0e2e19c432186830d22024c76a810102860a4c050805b08e611d40a78bf917e63b5c1f981b307b20df400a429b8c1e18346f6841d17e6008423a824902022fac340827f1c5a38620ffcc7702f22fea02ec065000203c404785d30b8e0d0417183011dfa19d402e80f719420546171828502f602c403780510c1e07fc5f9815117f213ac271847302021a0439b86a91e0d05460bd8051014210ac0a841ff82f601bc028860f0c1a37b42408bf509c610242758bf901420546049866d0e8a1a9c78340f797c205ec5e5405d85c60a140478be3068203c404784cf03123bf430785c70c1a174403780b1095e25dc09f885f033e068c3e489bb09a2134c4d886390912028402e8ded130e0fcc6474065800203c4047860f0ba6171c30685d1179e2fa40bc817b0602308c6168065010212bc6138ded083a3094244802108ea092460e8327140d02063078efd0686283a032c00117d205ec6168b7102f2308c0478bcf00de0144307860d00ca30cc2c785950102307412482450042092c20e8c27095e039c1518c1f013e09ec14d40e78c1e296a040c00117d205e4611808f179e0c9c4ef800117d205e461182810c1a0194619858f0b2a05ec6168b710342020460f80ad86da3082040c08f179e01bc028809f0536092c127824d16f63a54601406580022fa40bd8c2d01e205e461185d30b8e0c040478bcf0c1e18342e88065183a0c9c4bb89df141e069425787d7184e03d46f68489140d01960008be902f630b40bc8c2305122dc40478bcf00de0144307860d04920914010824b083a309c2578a5b18420db460f809f1c2d00060ff80ad000230c2001c387076500060c38113013a01441a4815101ce1a5c34c87450e6e195c33f86a70cde1afc02f811300a2000c07d847302260274028806507c6000471f8c5504fe39dc23a853107be313a000c027000a0004012809d00a2183413c8081053a024c0fe814f0b2a15fc2c7843e81cf0d24089809d00a2065c0a780e70cf61a043aa87370ca61ae433786a900be00940008005004e03dc040c60d04f20a5c14e809303fa092c2ca857f0102163c5c640f781062dfa073c09d0226065c0a7819d02a2184407b82df06aa18540c5834906f6061c047805101ce02c40a980fb06962e2460a80450105039e5e68be1069603ec05480ab17220124169813101cd054630880f705be0d5430a818b06920dec089809d011e014430682350ca6195c3aa87450cf61a5c35e819d032e05445e98279052e092c126893682a3053c0c380b102a2054c07d834b18aa2e245d08279052e092c707434b8c1e134431e881e869303dc16f818702260274047805112422f54633806f01620d24604802b036608d432986570eaa1d14319867b0d2e005407d819d06fa11cc23a84e918c231941f983d88693023c5ea806f022602740288edd170630dc320827f012610cc7398c62846b014411a41ff815a044c04e808f00a207fc1a4823106962f5c62680b11daa3a4433d814f02a61d5437b8b850ca60184721802b18150d2e0ff8349022602741428e08869307fc0c580f1011e06240568113013a01445e78c2301623b543328e910cfe2dec0a781510e8a2e5c36e8e0f0d2a30741408327069507fe0c580f1011e06240568113013a) (ReplayFast.packedGroup 6 0xd3433487550d72194c0bb8011020218543098009186e3014107802b04da0a5c02f8ea9022239645cc4009811e00047058e5f064e035411980088203023c0008e0b1cbe01446008c4902f6328c70680930cd21d5435c8c6d049a0a5a07bc0011c16022c14e8011011e397c028860f0c1a134c07b8be518023b9c0bb817b1792328c0588e0d012619ac33687570e8a1a3437a8145095e325c6f6841d191a0df41c48475078e0f9c64140f780a2023c00080110116382c14e84d31cbe183c30685350202154c0a880930cda1d1437a8351179603dc5ee81771bda10745d48bdb06fa0e2423a8e07078d0546307860d02a210ec2534351864e183c5078011011e00047058e5f00a2024c335866d0cde1d5c3a287370d1a1bd436f835105be18e40bb8635016212fc0a046399c1618543098bef041e2f9c136824d11b118d60008bb91779040672f860f0b8e18342e88beb17a239b40bb817b01262ec4621866b0cda19bc05887570e8a1cdc346867f0e2a18d461f8eb31bda11d424481010686281a31ac0b1095e050c26284d48a6b397c307860d01aa19d416f853517d639b40bb817b1762310c058863908ea2c742578eb28a6b0c9c6e844a7887205ec25344d39c16397c207c4d317e22f5c63e8c3918ee05dc4b48bb7012602c433587570d1a1bf429a8553095e050c265840e8a6b25a4049866d0e8a1bd4307860d18e6393c6f682df18e211d431c401180021834008858f011614d41ac8c7a8a6b0044000860d0b1e022c308861503160ddc29a86351c160a740478e5f00a2183c34a86911dce27644ee8e17081239cc64b4691811e00047058e5f00a21a4234ac08f0002382c72f805118fa1a4670b860d0af629aa31ac2911c960a444ef80011c1608cc62345358c2218540c580010c1a00442c7808b06ee14d45368e0b06b226f461c45358002382c30680110b1e022c14e86110c2a062c1bb8a6d06b231f429a84350f8114d604780011c16397c0288e148023184430980110b51136631a8c8d0862325a008c0010c1a164c2a18595011e382c72f805119160044218853488230d6419388d0853b280c13d8c3881e3000402dce0b188d00467058c4704ee024c33487550d72304414e8c7b06ae391463540019862104430680110b2614c4078817700b6023c028800109b22f845fd806f013a1a5434c8c5506b210fc0d881b70d211a66306858f0b26183c2e785c70b42152c64c8ded0852324234ac0930cda1d14353860d00ca39dc78246918492310a26cc4110c1a00442c9853101e205dc04780510c1e13645e5809d1d961904124802103621074032807317b9190672f8bd1036e019226cc4110c1a00442c985310b1e03c40bb80510c1e01bc26c84e70afe019421984371df515fe04f80a117da16845fc44e78c1a06c40db857e89b301bc00084110c1a00442c985310b1e014430785cf0b8e02742a583bd1bda13640d8800f000a06dc1248eb3086612bc04986690cd619bc3aa87570e6e194c346871500be050c0c784d489b3165403281fd085a10cc3518c8f0eaa168435c8c1118a10c9604983591c260a72000c4110c1a00442c9853101e205dc0c1805b000201443718bf1064a31dc037809d12d20192208c60d0022163c078818308220a1413c827f18720d2c62644118c1a00442c780f10306308c140827b183a307c1a5c2a1048900460788183002205360a682870512308a0a6cc33050a31f2008cca7082203c40c1805b011e183c3068011185a31dc5f0814d18860c9c1a584350872129e73a8c908697053462181b7011e2f8403780510c1e1834049866b0cda1d5c3a286b10dea08f42a98c911bda1074643837d071214dc3b58c7e829b023c5f0806f00a2183c3068249004206c40de841d182a3244015843500ca024c29885370cd2321c3aa834a8023104407881770306014430a860f0c2210ec0a683770022139c03780930cda1d1437a84a709b22fa46118c270c82307a26cc4d90c2218540c1817706ee183c30681b103660c941248e3f17d630fc320c359095e296a26cc43b00a201bc049866f0e6e1c5433687450d4e184430a818302ee0ddc03281fb0a6e0b7c26c86910c822fd4257808089b314c421d860d18e631c461c84af049200841f0847309b11a4632083590cca0202320c06f0876183c52d86410ccb12bc62844e78c221854078818302ee0ddc21d808f0c1a2f3c5eb8bcb17a62f441ac82490efe06c432040118c221854078818302ee05341bb843b011e01c40088bcf17ae2f2c5e981b706b219020a6c43b0822023c028860f0c1a053406a8bcf09ce397c5e88ec70126154c6f6841d0cda3a6c5ed837d07121d145ec86f50ed5139e04780510c1a0924772802103622dd403680270126019433485310a6e1d545ed834b8ca60d2a0a6c43b082203c40bb80510c1a01bc04986690cda19bc3aa87450e6e194c37a86a70e2a0044253814d17d22fd45f58ef1095e092411a84d9003a3c1c086847305be042a0a6c43b0822014403780930cda1d1437a8011094e19bc39b87150cd21d54329865f0c1a139c33284af187e0914772824b029a2e1a332c41101e205dc2e785c709b2135423984e90cca30f462083f30d03151c1ef4665811e18543078ee51dba05bc455818f02a608d45bc44e788761044028806f012619b43a286f50022)))) (q (q (ReplayFast.packedGroup 6 0x234464c46738c2213dc3078c4117d614d4621865989d22c5231cc153084221822a7c61109ee00043078dcf16d22d9c5a884e914111366307860d12ea28044b844d3830a174c2e382f9043e00046e786bd16b107fe0ff837d8002280a0ffc5c71d8a173c2a785d306fa309c64b8ea10e823b1464b8ea10b8e173c2a786150c1e05dc0ff8b19064e04fc61f88b71dca05ba1becec5029a171c2e7854f09b239f403786150ba6183436f830109a605ec653837d045a3b747728245049205bc12581b10cb219cc6128baf17d21a4460183850162054c0188097002a18e403c467385c62eec5d58b730a6e025c032465998623a743078973136604fc42c437d8b8e173c2a7867306fa30c2269c5d30b8e1b7c1808ec50c1a26f432c84d304891b7e2e38ec50c2a174c3088177030a1b7c10f82f906ea0514073474186022ef417189c686fb0b8c1be8327176119ce3068741064e19ca056c0ad01cd196632c8c428ccb184430985a70cc219944d482e3186126a64d48ea70af22732332cc3305c6183c64e86650c6a10844c649c580022dbc21a8b5700aa2dc24d4c60f0c1a26cc4e284071325134e2698b0716f1134e2e385cf0a9e30c42e885c70912183c25689b313523a742698c8c8dbf171c2e7854f0002183c5ab8b6f16c6373c36f4b79853e039a31cc6390cc51986307866117822dcc2108aa696e300045ab8b6716aa2d2414280310842026c58fce8900f92c2e10f8bb496131af4583c4af0cc20b8c6164a0394062d7a1bec60d05c62eec5e4876b06f9283e3078535136d1d0630785cf0b8e30f42a78741095a26ca501c21f18b92806203896e8dc7174c2e383010002183c5ab8b4d16be373c37149bd864e18344de8553144d26f66518981895e1af24b4c5531ba1195e2568656926f087c17c48d1814a01923e5c00116a202945b346598b9e171c61e854f0e82196239dc73b050209fc611473b8e7630e23e0c2df0002039c6e7821f18c605162578c66801f08e400781b7028a309c2578c2c8cf31cdc33c476b8ed62f223bfc4490b610a76501829d18691dae2a98bb08e83312429b8c1c8e770a1460e47019c7a194a37ec35913b11bde12788d481cf020407346f586b2039a048c09118b51b8e19382e312e11b7e29b8b188dbb1844309860d1d751afe3078b1e8d7b183c1938a0e8caf183c3068c871886328c6f683270cae3242354ce5b01251a563068c1882a3054c0a84691983a3b945bd46758c1e183420e46738aa625d2332cc491dca2e32202c3eb08890f3e1a086150c221834627817b17e60ddc1ac89dc80130f3c0048c3c879f0ef42188009187d0f2e13d8285183d0df629b8a2083ff325c2e785c70a9e3a8451140f19d4a1aca047c42900a20e141f483c8811b2e1c138805d849e1042004c5cf0b8e18347058ec2800318340478009013e02840008bd317be39cc60c837c800302343078a0f03fe05e400480a1000203c41938c7500ba31c2046c00103fe00240508e73011a323c02e8c84811b00040ff817b095e321c00480a102f6326402ec3f309e61132000c1ff02f605e40bb80011c16183c2e3860d0ba20ef4244805d011a0f3c20283271416280426985531ce60f2a269cca308ea2f22202c5d10b8e0ef4244860f0c1a31dc5db8c7d08ea39cc2698b06879f17442e383bd0912183c5d88c4308ea2c22046c1ff02f605dc0bc8009013e00047058101080a0c9c73983cb095e023462a43cb879e3242046c0011c1600240ff817b020205e4202832702ee0f2c058805d011a023c72f8385095e328c2a98673041a3052202cc77095e1f021e5ce730cc1040662184af079501762e881ff02f6171c0bb83bd091205e400480a1013e0004705860f0c1a163c02e8405020219d42d08edf0cca315233ac60f18ea3264193866588ea2802080c009013e18342c781ff02f604042bfc5a118aa39cc332410183fe0024306817b0142183c64c84af0201101661a85a1188107fe004809f013a00045f681ff1c9a2fba0ffc009013a39cc5fa80011c162fac2bf8c010aa6183c3068bf103fe0c9c505840513d507fe004809d1ce62fd40008e0b17d615fc6008553013e2fb4046808f1cbe2fc40ff832717f606145d580b10ce608345f3467380a200ac0da8dfd047915fe004809d0c1a15fc2c7466f8ce6024a330cbc3095e2ef231acca3095e18d231cc7450c7518d6307860d0e7514d675984af1885134e2a98c72894f024c33487550ca6018a004c0010012103e1098c6a879f174426785c7077a12243078a0f140e12bc23a8bbc86fb0004705808f06a303547638be4869b02140b741518c1e12bc45541018832323a07bc4e90e01022e752870280231834330400998b2023c0008e0b1cbe0144307860d0012164c2988543011609ec008817702f63af4049866d0e8a1bd407b8ca1178e38a423a8c95079e0df420e40f7811e00047058e5f04f60144049866b0eae1a345ed8c87187a2eec19380b1028a12bc75c401180222ffa045c01117fe05e463d40098022023c0008e0b1cbe0144045829d081e03dc0008e0b01160a74008808f0c2a1844080815100122f2c5f58377064e277a0a8c43502a1002604780011c16397c045829d00a2024c33787370dbe05dc07b834d00122ec41938ba88013023c0008e0b1cbe022c14e8051012619bc39b86df01ee) (q (ReplayFast.packedGroup 6 0x184c043860d001e092402e81b100320f2c2e985c70c2205dc2c9858f060214c40a8817b02ee00045ab8dcf169a015404081fd05c60d3a02ec00f0c1a09240d8808701fa017461340fd8c22021c309860d001e091412481b10042092c2e785c70b26163c0a0818501fa08042d8854b07ea371426f844c840300045ab8b51052601541ac843e81fb14c40d8802100320f2c00085cf0b8e18443098b5b183e2ecc77680550162080c2d8854b0d560fd46e2871700d611cc341810d01f90506308861506ee008400c83cb00de173c2e38613031208040a085b10a960fd46e2810500d505060008b6908660502100c0210002173c2e386110c262d6c62a84af0b62152c07381091b8905060008b5716a20a4c02a83591c2d003e04385d30b8e003c6138c3f028205dc18084d31779050661f81b700bb01546288bf506b2028c21f400f8c1a163c2c980870ba6171c3088613001e05dc0bd830100ba0504371803b02a337742d8414182f605dc29883cb183a310c5d88055095e0b8c040834f04010176043805d02820d4202ec6150c2609c42e985c7060200043078b59186a30746218bb1095e0b8c09188cb043a3aa2007c60d0b1e16542c98531010e0f2c03786150ba6173c2e386110c260ddc00781850602039c02e8151064e0a6c01d85b10a960fd4035810d06fa08e45f48e99175e0d64608805313ba1b042048e1c84730c9c0378055036e39dc35586a70e2e1d1433886b3047a08e4204824b01263a1c051814f1dd62eaa1bec3cb183e2ecc77680551cee38bc76a429b80022d5c5ad8b51169a0d64171896c82a306140a8405d8c22185404383770ba6171c3068593001e061418080e70a620f2c037861304e205bc0a8832705360df45f4805d16f50df602a8e77036e015435586a70e2e1d1433886b3047a08e4204824f1d6e024a14dc5d30b8e0c0460f8bed1dda13645bf4151879630d460e8beb176201541ac80a305c60a6a007c08706fa0c9c0078c59185a12bc0a8437d801e3072046cc3f18a21854309808c82830c9c04383cb00de185430786130c1a09c41be8141049e026446a876311ae12bc2048c2d012606dc774437d8002183c6e786f716910d46193860f02f6000430a861316b631542578123043a09b460388d504a238945bf414d864e0d644ee814d13b107fe1ac89dd029b101c4e9400f80aa184430a808706ee0f2c037860d029a311c1938c5902a212bc5fd83590146277420480930cd61d5c34686b1001e093460a821d18cd0546308861506ee183c4ec835917fd0536000860f16b22d6c5a88dcf064e1bf20a0c6150c2609c43078b7f171212bc46a8ea9043a048e30a85d30b8e184417c837301cd02b6247848b00d5021e000860d015a2f5c5ee8b4f179e01cc02a8285010e0d445f28edd1dca09141248435179a2dd412580190062048c58f809b012e2f7c6ee8bca824700045a7842308422f645ef83fb0542113a043cbcf050a01545ee80730c1a1a542c98bdf0a6210a40438ee504922dd40d88122810f2f7434a8bdf085218342c985311d8a2f3c0008b4f0ba6173c2e8814d013602945ba8bcb0076021c0bb8140829b0a1402a8640815b02b41be4141833e05a4035821b01860f4c0e28022810f1834043858e8247026c03240ad815a00045b2821f18c502b6056814d03fe18542e985cf0b8e18340918301028205ec0a88edd1dca09240b780210a6a153c03780010c1e18345ab8b4d16de2d445aa8b4900aa0b8c21a803102a6025c42d8e8b080e214a29ac60d02a20924010824504963b9476e85c7015a07fc03785cf138a151c1fb83da82a3174c2e38123060202b40a844d982a621220a8cc47064e25a46198bc905c613620a0c5d30b8e048c18080ad03fe0ef42e7860d028208b477282490042054429a854f8a8e372229ac0010c1e2d5c5a68dcf05c626da0a8c3bd0b9e171c2a38664828305041938b090a9d050660e8bb105c6283a091c0ad03fe0ef43068177030a050429a83f5024618d400c803b0492054231ac5cf0b8e01ac082868082a3054419386bd0c1a12bc31a8bfb1712154c0a9886c8a9f183c306897512e2154c31a415196fa2fac0a88c428a6b000430a8dcf16d22d4435e8b591dca05bc0a88b48828306140bb80ad03fe0ef430a86110a6a153c31c8ee502de087c1ba87c1028118e633989810cad153e2e985c7126d14d630884f70002183c6e78b6916ce19645a840ad815a3252269c2e30cf50d2e24383d8815b18342c7834b0159050607384d9027e217a056c5d30b8e134c180860d0b2614c42c7869500de1cec056817b0a6a153c1938639175e30ac5f48053016210a405280930cd61d5c3468141029e021e15080868c73000426c82e316162d322a7c17b00de31045f58c1d176210a4052805505c61aa229ac61502de14d419384d90a9e0b8c6158be90c722dea2a7cbab178218e45b9453598822fac60e8b7d176210840a982e3109902b62e985c709a60c0434a81ff077a0624056854f01ce14d4583832709b1153e306858f03420a8c04340ad8cc2153c19384d9160e0b8c056454f8c1e310460e8b7d0a6a1084171898c89a718342c7834b030a1a540bb81ff077a01bc39d84d30ce60c9c2a78699185a06dc348469982ee185430884af01ce087c1ba469180aa06140bb860d0b2614c434a869917f6) (ReplayFast.packedGroup 6 0x1c2422e43258e0e117200ac64700290bc6321801485bb18fc00a42db8c76005216cc63700290b5e319801481cf027402880e685ab011c04142b78bbe14a214ec5e105b10a6e2f082da852718342b142718c1e12d211ec60d0ac908e630784b68407183c25942018bbe149a0ffc5df0a5d07f62ef852a836f177c29641b18c1a159a0cdc60d0ac1055e2f082d682a3178416e414d8bc20b520a2c5dd0c15003e201800e800300047514141871e0f6209fc0411bb104960008b64824700045b140ff80022d6a07cc00116bd039e76c805e81ab1454011409384f6028c1ac8296812305a407f408186f2186c1b840119ac60b8c692400f801205fc307860d00222c7400880d50012003c04040118012003c4908bd50012003c1aa860f0b9e171c3068091054a163c0084091801202060c389210289003e00485d30b8e003c17e40118a8e20dc09186be801f00240bc8073030e0044040821f05be003c06a801100120d8c0c3817905160d04000860f0c1a2d446e78b5914ae282c194835b0dca1d64362863d060a207415b8962801f0044004818702f201cc00780819dba3b94713824b043e00045a78b511b9e2d545a480b10062054c04b80790286197c02dc7550d15003e0048179043e00045ab8b5904fe154c0078b6e802300241788001043e2d32004c08118c600440ba80088023020462e800900b602040808073027a174c2e3817d05f60354308861506e6039c20480911c16084414e8011053a312c5f7805301460d6472b8e16802301cc0be8bab176605041ac80108123002409e85d30b8e05f404082fb01aa184402d861506e60242040c00902ea0202046c06d0132094c01880788103002402d808100022d9410b8c27043a304c0d98c73079605f45de805305c607ec35187550d72174c2e3830118a204f406a86150c220ddc5fa80a306b225b414b823304960d92040c0f9042e08740ba8c7b0c2218541bb817d011a174c2e3830101f201cc09e80d50796039c204840b080e05040408bed17d22f9c17184e71e0e1aac38b86710c86024c04c86f101560492040c3cb02fa02340408ecf027e028c1ac80931c2e19a412587551c4e3a1c349814f029902060fe808102a20d647548e1682a32dfc6038c3504a200c458f414d832e043c5ca824d173104fe0468c1f1736301c77681b31c6204fa0a0c17d17562ecc5d680a306b2385c125824d1c4e2ec207cc073027a03540be80010c2a18445af8b5b169a05d413d805306ee0a4c5a880f906b2389c1258e1708121bd2008ce0b0c1a015c3bd8bbb00221daa07cc07302fa00045ad8293169a2d44029835902822d2c055810f03022da421980930cd219b43aa87450d2619fc0ce80f901f60b7c26880e6828300045ac8b5b0c2a183c3098ecf169209c412788df030212945b4413f8156043c07c405b8002016c109821516b9049601a801480b700240ba805a820300045ae405b8002016c50140918122039a02dc00902fa174c2e3830100b6087c30a861106ea00240be85d30b8e0c0463180e702fa04f406a8091880e2ed44cd82e3184102360298055175d016e09e80d502fa00043078b5716ca2d445a68055050a01cc171800f16de10d42a98b591c4e3b74772824b16aa2d2404b8031163e101c4db400f80e60154000860d0d2a2d9c3e58429012619b43a286a7001e080c0d881b704922d62007c60d06890026000800f00122d3c10b8bd48013003c000808d0012003c70586150c26049402d8091042e08441368c6302f60c9c3078c4b18ce12bc46a824d1811024602d8327024a00240078e0b00020404048820f16b902460008b5b0c2a183c3098b5504da0242080c0011ba9016e02d800e801300240078001011b2d7c10b8c5c8013184430a812506ee003c705800100122d945fa808d0076382c30a86130281002600781250c2218541bb813f0012016c193814d1c16184c080814184223942080c3271c1608444b486150c2609c462d8c011d521042004c00f024a184430a8377027e382c14e8e5f0c26183400881410b1e164c2ca810100120c9c0a68207042e0844073826d02ae066c042815103fa2fb404c8b7683fb028c04b8b7e833710c420483ce82af015c6304151812619a43aa865f02a22fb46038b7f02a600c4128807882a33aa470a414d8c1e183401e803b0c8a055c433886d080e2182004cc3517d6002461e80a300ae0c92080c60d0b1e164c308861506ee382c10380e7095e04042bf8bfb064e07fa0a0c1250db904fe70580010c1e18345ac8b5b029a2d42092c40f001d021e0008b6c801f003c5f1405d8082371a007cc7b00ba05ec64a8087001e329c2e785c70c22184c2d485471942183c30684af0d7e2c74091c5791631024612688d480bb003c04383cb0c2a174c2e3861106ee01746138c5117ea01541ac80a3027e32440c28301177a0b8c4c1405d810e01740c285d30b8e0c04308861506ee049202ec6110c2a021c1bb800f0002048c5ad8c1f17da024462a805500b904fe0008b6517ea01bc3078f010126296c4ef8669027e1d5443d86930c8a066c0cb84e9021a376c6474125895a039a091c08717fe184430a83770c1e0d642568a5a81fb01540fe40818c2a184c3068e41048901761e5806f0c1e174c2e384af0246039c52d8301024a207c0ca819309aa024c6f48714801f))) (q (q (ReplayFast.packedGroup 6 0x10f441b43cd88720f323bfc62b0efd1a5619d86948ce30c44338430781c20c1a003c537000d25ce03780710c750fbe24083ee92e31d9c263876892db18dc30249698bae152a4b1c5090ad60ada49bc24d012524862af858c800f001400345539b26366c2a98d72920f114c23d48df8bd6179c5a1483787d220da46aca7f0af22a02468c5070a89232e57c83a7157d22762ed838d0a27144c011431b8c4a0c6c0a247bd867a18ac3de486d8376082a433c06f016238e239cc5e509f61ce4301474d8a6e1d3242dc5c30b7a122220ec2710839214e24484988dc73b4c35a86e2833302740148198909311d407d484385220d7a41bcda907d636ba34bc09d0331134e269869689e313c4311481f85c608c20ccc1130332017a40ec56f0e451f2e3a7860683f706cc0fd4685846636da26bc68506f2135a3e0c27f1d191aee1a786ba8f7b15c431141258bd23ab46fa400f801e049211ac19904691e7630083450e8d153628382b68a9315342e485488f1734840898d3e8f030f9c6c846f589f61472308c6f50c0d001600980050c211dee2b782008ed718cc03d430b8bea0c2c38243bf8ae6188a14cc3bf05311d8e0878cb28eb71d6c089811519f11d6e67e81111a311d666fd82c88eaf141c2a54007800e03f23aac1b30e9b0a1c07e44e9888a13a4381474b807601aa377c429083e10341d586ef0dfd1d161cb85da8b5f012c1dc45ab8b5618642d74741832a1cfe32086068abb157439ec397082d1cee39d873d0f3a034444c473d8196034c403473b8f7a210c06689568e731d2438f851c8e6f13f42808ab28e6b17ec2ed472f8c5e3792396c3a50e5313f428e4307860e1a8a393c3a30a39162e306858b106d14b63108e1084bb097429647238a0e0802340c2b704020134340468989fa1a242aa47218af214042aa471b875a0ebc0114089808e022238cc28b0b351c5e2f88704881713f428f840b0e4d1c560f0826a8e2707840a8470d9ae633ac1278d788e170ccc0a6470984a6336a220c4410b311c1e2f881448e0b18a40a246fd835e0dea37bc56f0c451bd63a48dfb045d1bce0688dfe8b0b0aac06582c886cb16141b2870a8de313f428f46eb8bde241a374c4fd0466101c2ac46e584660cc42ab869987f61b6a327c5e905d2181432787528cd3178433441c3866a1a620e0c1c10386176a371c07104ee1c2a370c085067a020a1e6c53707991b7e12c81bd048100be675802f1a0900fe01f806a8dbb13f46df46d18a461b2e6de86028d8f131c56446c5897a2a32360c4c715491afe2cd864b0e9d1af63208dba882b10540d846b9809203b235bc54304151ac616c86548d5704d403546a984ee06d4126823a8d4f378414c46a385720cec0ab46a189de09c2134c26902d20a6a34ec31b02ad1a6e27d851e8d330a7c1bd469581c2055a349c1e102991a462fa8df881df117c13840eb81de005c075468d8ad2188a345c38f07b51a2628e843f887e1cca341c6250c450eee2b785b087630ec400d83ba8d030e241d9440b88160b1a12bc06d00e2095a0f6c1ed053519fe18981508cf7041c2fd84888ce718b415285a88ce30ccc0f481508cdb18ac311466b8baa0adc100804d07160eca334c3330c45199615c829c8cc30ccc0ab465f8db21b1c1174659835a0dd232bc6210c36169a323c62d054a0dea322c50d0a16008a321c1a309ed190644e835c84af0a4412b463f8f02131c3c5463d8a120ada31dc2ad066118e603980710c6918de3a587328c6b13f42ac400b80aa1be47408e231d0a002c07e43ef870e0fba319ce9f0de518461e4870100c5182e287819a812f025c65c809519a9025e04e8097195101f622f84db040500ce04d8033084e01f2296c56b0a5914fe02380848a2f00ac03140d58a2e035229ec53d0a7e176a17ac48707e6042c1ec82ed05ea0e461c983910bb50a0603882811c75174619d814c8b8f0d441784011802236022ddc04706df0e341d9436b86de0dac31145a587fe1142132c2650109168e2e481448aff0ae40a64411885a10422b3ce331c6d159628482008ac7168422745618b4a168c311454f808a098e1318084896f06d411d84b703a914d607480ef01760532297c37f078d054e013815301cd14b6284823c83333aac0cc426784d2099c311452b882238da294c01d03e5149e06b867905b913a6752806289cf17842ee832284df15b4136426b84de188413544d9803a02fc0ab81f289a73a9402f44cd870e0eda078c0f100c50e361c6838b0bb512de21186b285ff012417f44b3813200c412984b285ff0b4c07642f785ee173417f44b59cfe0f22259c06d1cd1019602a8064800f015c003440581421012257c27f1d25018e028806280bf014402f406180a201820fdc05503f501f6036807c847701c411d414380de050a1e4c057079101e60368078878f015c1e343cd80ae0f3207dc05301f51036039840c80f701b403d44a58e9a1a2222ec74d0da110fe3a6872088671d6435b42db8e8a0b6a211c7450d3910463aa8e9685af1d5416b440f8dd61ba2205c6eb0d95102638d870c87f71cf439a43f58e7a1cb21e7c73d0e450d163ad834487971d6c397437d8eb61ca2193c6e1064d0de6370871886e31b8438243658e2e1ce21a8c7170d410c9639b832485b31d5c16c434f8eae1a6a1a2c73f0b750ca638984cc864f) (ReplayFast.packedGroup 6 0x77416185db0bfa12e42418c0e982b177c2b7854d056e173c2eb85c90a1a0dbc020820b04492fe63168bf8826f15bc33581370a4a1a0425c859f8406060411c4137980e14fc152856f0bbe153415b85cf0bae1724286836f041601040258227026e167c60a41378646308430d8136984311342d34c1f8bf2152a0efc50d03be0ada60ec17302de02e435c4be7889a2f9a60dc04b01d930665ff8022982b1134601c5930b4d2f4e6018a6e970b06ac336816f0c1a183c0bf8c12928b17ec5c248df91be2f4a3b1c04b02ce0ecc1c5823884ab08cc12a40ef89b603ba3adc75b196e1d8c65541478c0a1d244a28dfb028d304e20c8008982309341ad4c018b0e0a4a231c5f708c52f5e6e08bd68c7b300431e4bb18ade0ada384cd6d0e12353a576cbb115d9303e2b7866b162a080a492c34312492f5e2a48bcf0281052e0a58bd68e6b117c39a4c07980e18f2605cd7719ca094c6ab4c09809a0802603c56f0a121a046004c0582fe0dd22acc2330ab12f661c480228837106c2858389036d18f62b7863c81f702ac07d46758cea00220a3c32f17b1030e0a3816d02ee030a5f8cbf11235300e5158343139d3006284856f047a06f45f64bff88ce052c20b823897f705241384bf9889a16c2008c9cf168a2b2459084070021289e1a18a2697eb0e1c1604bf393be08cc5354bf1968a08cc5154bef8bf6118a5f6c24104792fae15b85d70a16143414d8be981ba008a160c2bb057a008a15fc2bf0582008a5f3c5930b55138e65a847519950bf6271814904710be617e82f897cb00245f1c17902fe05b25f0c9ff065e257a083c10705ed2f7e07081508cf7128433d849897bb0d0c3eb4bdb830a0bda05dc0bb017a176a09bc13702e52f663a289768ddf14242b686ee97af119c1384bd589be04242444bd38bca2c3a5e8c56d0c1a1cba5e7c5f70a8d2f3627e8726979717a44e64bc982fa05b25e3c4bd129d2f0e2ba8a0297830e1c1ee4bbd89fa15525ddc229007e088a551c3110c8d19a631785750cd127160e6895b938a16dc3e549538bf2151a4a5c94b098e256a4a2c94512a51cce2bc87328d8b2a8c25d86c495472a8c2638adc95b32d4456c4b5596a22b82360c6c109762d52360c6c115bd263e4cf84c7131d2ee62fb85db0a271444289489d8bee22723e5c7cb0a3d2ede229843486e718b41b94bb583b6079c0114bb38bf2081c28883d30a952ec626084c315252ebe18e864696f317ec5bc47cb879e1f2a371c2770dc51e76053859704fa385221ac5e90f39103621a840c94eb0e9c1d28a7495d72bac5954bad855603441644bab89822c025d4c13d02d914a6024852897430c7c38b4b9d89fa155a205c2ab039a102a5cdc2a704492e6600c801d01d92e5e2d8821b08012e561c883e0972715d43114b9182da2e3e0b7804301d92e36060810a97130c5c34a4b8783d207f25c2c4610bb507c607281f105352e0e0a285f309352dfe1fe822696fb0a442cd4b4f875e07f2576cb4f15d92c962638aac95d715e459249558982130c4a0494792aa131c4a34aaf955e13042618a90955f2bac2638aae96f7130c5464b718bee2dc25bcc30d1c092dde28381fc96eb15bc2a64b738ade07fa5b8c3d50a952dbe042817096db006401083b296d301041124b6783d607fa5b2c2910c912d8e15585e905cd2d7e2f485e5138d2d7628681dd036d2d6e28085790aad2d662c7854492ff17a42f3897e902f205c20387f696470a441ad4b15912e105a553c3d90a9528d61c4841a897328d425c84c3154d2aa6261899a946b2ac425e8b14876b012c1da48b18a1a077415b48ad8bca2b02447c5f70bb5222e445888f098622c2445c4cb098a2aba43bc8ad09861314445487390e628d4265887690e7130c2628872915b2aa426588ac95af2c8c420c4c3157120f641e89470996210241ec4c3098a20f244bc56f13a5225644a84b9097e225a44acad7098a2252324c6490c052b6e56d84bd15152b6657084bd15252a2656c84bd15112d5e365872896ab12f45484ae59516130c572495392a612f44a048a78992229a54fc4bb098e2a7a453c4bb0982229a4a2c4bb12890ede02683b696a312ec2638aa68f3b0aac3ce4945898e25125a7c4c715612d3606687c4969716f42e08544907f2504265883e9693131c4734b1f898e132441e491d898e24724a4c4c712912c2e263894e90ab130442a4b0989f617946df4b07855617b41a24373854a0dca0b0c1611b752be63128abf8bea0c3c0a24ab389962a22552c4c711152a1e152877e950307343a2c2ab058d0e561ca874494ff11242d348899112296c44284c3112d296e26284cb150d222626384c10992222252bc28b04d9283e103854a8a330a845074397872e1462507c1e504d90586155816093030cd44c04a0b86861af2504c01f003603b2501c5dd0c4e188a500c46100452776145835e93b314042f2879c887b10f427b472588121c924e9c397071208024b6c5e512da1c824e2c1610c0d26f63a486069367034c06887a288c7118c2ed443f89fa10fc39646838bba1a0a4d4c62b09ed18ee1d28d9c8ab318ec6fb832e887f10fc2ac498d8af22bea399c3c30a71129625287330ab1260614f827492eb07940ff46ef83ca0ada274c0a109d10bd609482f489b302dc26c438187021bba134c33d04d1241e2f38906906f)) (q (ReplayFast.packedGroup 6 0x288c1a189c698b3270c5328343143d1216242847d0bb52f7647088cf068623625a6c7c917ba1f9a436c86d045526ce4d9881096631e2c65f469f91962cc233cc6790d3d226e6528c890a6e30ba422c0470bbe31623cfc79f1136034442249b393662d344234c75934e27fc1a18a4c98e7281c4d8834314a929c653c84c714e129de53e84c714ed31c61f483e519911a0634083b08ca30a443284c6f9b7637cc6db4c6d83d22dd2635c5cd0bae1512633cd3d0226347a4fac1111a01265610b854a92d317344b448698b9217344ca486383c220ba341c5710d050b2616488690982218a164c4c5099227d2157c33903c209b2064c2af01920b22632c3a70e5116de5b585b719351bb61f483eb0dd9314e24f8a0f835e12621eac5c10b7a0f545074c4f8c2e18742d846ed989e32222dbc3e919110eae050809f18a50b1e2db82c685af0e0c16b80150dda0c9c25e83aa98c70c9c00a4c619c56147262ec3b11901316e26587f498b30e241dc4c4f990201346274c559d3e01ea33dc0a10cf531462ef83b0899b01042664c4f8bbe1332626c5f90601274e2b6850f0525105e4e9841694af0d0c6db835b045a295a625c4810281312605d8022988f1d3c3014c438bfe1282620c573056d041e0838022987f15bc2d34c3d84460894034832289670d6413d84b2987718840b74c398c1e188a61bc6cb0e5922562878894986b0c142bf460b8b0e182a619c07100de34d2618c55f0485001e21c8006985b025403146519b6e0d0c3284c2b9ad636b429b8db2896b10e425a4c2785860eca333c3510ccd3096723814289a7009c2694c23866e05ba610c0270d2d22ce68b84751a1d07060e08240870b0e1421883c8865b0ac419642c38042007c161838c904301c413b824d1c2d0e3e0208dd6832b0cf42b68a02832305dc0b64065807a03b2009c10b002e01aa006c38f07c1002e00583c9001a004c032418f8322297c3f3818f10f506460c888b3031a20820c8c19503221e8a60fc05300aa0baa110c74b0441306673282db08b203ea08fc11f182b02dc085475981a21d6214cc09f0532018a5d7c1a9066e2eba607c04d03e5301e06888e298030c640f48c01029a188430d85a3056d30062e685d7028a186415b4bf986661f14188817906e52fbe1828be785720be62fc820705f12f960f48507132b053431082b68e7b14441eb854a8473175439e823886070ccc18148fb8826080a181c3030afd0f3e27e83cf07f6265428f467d8a6e3642253c051094d036633e88fb01b12f7e2188385078d2e162af858e96bb027c03141f983f214ea58ac439036612d2156c5ff0939065e156832c80c302740cb8eab00c12a8e1f38daa94b704440878cba93470ab41a2411b8142029408d46b18d62018a173c2b106860b9a4cacb9d038e08b413648a78ae218b415185a8913b07041244897821e03ea44ac569180120be19d8bde8f8b0ccc55141f1867607c23b1c62f1c411d362648a5a8da7229c44a46938ae625d20efc57303bd08d604e8234896b14dc25a874c8cf70fac01680608caf012c6f780e88c7b00f403545bb86721a4a2acc20111621c6a241c9a3098e2652226c3390c450bf602583b2857f19043014167849209ca0b1c047009605aa008c56f00220cec0f482b70bae07c45f54107857e2fba008c56f0bbe004419e81e5054207fc15b82750b9e175c2e485ba82070cdc0d68646802315bc008881d020e301c5ae8b670402142c081862b0da5041e2b780110402173c2ef866b180e2d745b3881d03fe071c28581030cda041c0428219043617240b180ed016e127c0b385930cad059e1ed84eb0911058e0b38163093e03bc56c416782d605f424141078ade00445b3808503fe086410d82010a16173c6038b5d0cd6177c081866d020e059c58a81bb84722b62083c1ab02d605f409d4103983212e2008cc070ade041c31580110b52040c17e85928207041c315856f002216c429f85a9180e2c546f7866b0bbe040c60d805d028e0d541918009045208ac0dd85250586164c2a085da828f0cdc0d681728207177c2b781070c56004429f8b850c2a16a46f7866b0206012c1d980210a160b0c2ed8147091e17f20a3c541026f04c409782288207041c29f8136802300446f781031836041c29f82fd0ade19ac0d1816b093e06042fd8bd507da26a2081c1070a7e051c008856f061a11341d9850b112e0adc10d81030ec62b62081c1ab020511360d580410096040e081813a828f18ac6f7856f0bbe188c5c285cf18361a045f24011854a041c6f78c070ade19ac2ef844d038e07ac29281dd0436083410c83b30d020b0c00783870bb6178c1aa85590bee152424f85a1035626a40c284dd028e00422acc5fd00fa2b62241c16b0eb604f43eb882f0f6615643e2444d8a7e0a94083856f0bbe153415b85cf0bae1724286836f041601040258227064604de0d5816b02922b62083c137020e301c17e8be6820f04dc17e8c070a7e041a17ec56f0a9a141c1038c1f03d6000a083c56f0cd60bf40f5820d04320ecc1c384a1093219ec0c3810685fb15bc2ef82b70b9e175c2e4836f0096164c226865702e33b340b841379bde15bc33585df026e2fe41aa8c1503d614940ee8681058618f40048483113a0bf460784b8890715bc09b8c150a4a1a0431e866b0bbe2fe41aa80091bde) (ReplayFast.packedGroup 6 0x7ac0ee802285ef0bdc0be81770a59376e0c384f69bb318ac6014dd7867619b2559c2ed06dd2a9653f86a287770a941dd4899954a2acc44c4a39898e1fea392ca47098e28e2290c4c113ed138639285208087068419b814900860214611445f88be13825c7ca0901d62ffc0a48b8e8a27011c0b942098a2608240114b69809a2da258fc5ff093d20fe58f883e96172c2c4af4c5b911e2bd24a2c2a112891e6e62d879a9bab2b542638a9c95d32ba42618a8e92bb2574263894c954b132455247f9898e1fe255cc4c7146d223e2638ab88d331a644474dd188c22ee26e7c31d0df932466fa894a8ce7161c339432d8dae05541964a73880601f2517c1ab02e61ef472e49e1898e1fa24c3c62f035a32424bcc3110c651bf631786fc9097132442548819102261c4bc49d180561a5a4c3c881145e2742440c9e10686261a252c233094921f643e84cb098a29ca43ec881098621f2030c113005a01826e4c1830911371e020806a832305f40c8413f827e1d2c0b9493f927e0a6a6d7c1c70d351cae398872a9aa30e9c3f44be988be3362459c5e106761a3243fc1c70de11e5e264887e8c9f13243cb432b89fa08cc1954329916633ea0a1c44f0c85016e1588db30686193c1ae80b102aa050c02d832891f70c44199829f03c218cc1158de306f5145623288fb0045119e0ed8bb50a2a119a019c475006529fe0728be892a718ac53f42098412254a399c5010e652c561bf8b1499c70c4c199862f035e0dd226dc4db15b10eee31683ba99af18bc19b8e8e99a703447004ccf88a629d2666c13d1b65332e2bc8b7c851b0a3435f4c7183d2258a631c4ab18c530461a18c111b6d1afe2f285790d7d280e19e8573140531263158b5b8ae21132551c22d18f920de41b8ccd154636ba56fcb431b4d20de41b8c71199529ee0be8a7a8aab15e42aa8598955b33ac0ac8d428027049c0094073849a335a036c06d00e6334a4fac3591af126ce2f38ce2928b15c43bf45db86fe176a083c945020d176e02b84391d05119e30785db08cb119c2324975835632a2232c465004522be2658a8e888f10bc2cb84468aaf180c3a487310d7e09342ab44e389c6333a389c9f5197918ce19c87128a5f22bc44684c5155900ce29786330065155620f85548c6f380c31b8b5a915700f4624467d9b3619f46b2405f8052027408a805e80e301c413b8e8483c715cc0f181df0e351a8e18286a2915308fc0e242d5854207944b1833d0c4207944ba81df05aa354243dca7d0992220a423c847115612ec45141e383c608020f7c4bb1151078e32281ef03fd07660ec81e30045211e26484bf15c1190625f8ade831b063432040cd90f6132452640cb908e26cc06680cb12bd211e3d1884701a2228a6e2c33d112336fc45184c7112136fe26484cb15252496492892a9b7b22fc2648b04915f130c26588ae9b670d0c1964cff99fe296c68d48bb917613245804301842e0c02087cd011a7a043c68f44b784ee12da6d5c0ef09b605d427b489d8b9a171444e4da98b9a22762e985d91139338e2f489b099471704671452f885614ba616c5f71945218e18b8862832b18340ca4027804e30b239ec5f70e79237e2ff88de8ad70ffc66a45658ad61592305c5690c152fae19d8bea97db0cd40b34bd58ad22fb23cec42f0f39219e029886689b3005c26c47358c1e1cd22fdc5fb17a914662b9851890db21b41144369867a09021b0c36106d2188a353c0990d4e01e2671c5c90bae173c6714d93868635ba653c0f5194d1bde2ef86f69b0317c42a6820f0ead1a0e19e86829aef141c5ac4d6f85621baa35fc6bf0c052ea60628ba89ac70f946b140f381e638e21dfc5df077d35b609e80ee9ad70b9c2578db69ac713ec29c4b4396862d1c2bc8b4498cf319c65e4d559a8a34a40898cc489c313845fd4d51849209aa6a7c49d0892127a69ac1e516ea258c2c94d2586e605e43234d198b22066a68bc0f505d5343e0258def01d929ee712813a94eb0ac41a442c7839a1c7c6fd82c70a3d256653a8a7b07462a3a43ac0cb01a221d23b5c33b1405093e04d80270ed6023a03ac075049e1c221c8c39107b124fe00c801d01d124ee49f893b074e24f23cfc0e501ba144a069c79f12b2033406987be92b32024065895899f30c4c3854a2f868628ba021c16f008605b2500c23316b51a6605e8a008657155c34c832a99c70e441ee4cdf8c561a3233ac5e1058219d42ed4cdb8ad215b41534cd989ba2fea66ac12f0c79332618b882e997f19140fe4cbb86862d9e0c686bc8d1b183434645598ab222c4322871b16cd32e619c82c1053532de0fe81ff0bae188414d4cb3874e147233fc3330cfd2d3e2838b4e9957063439f4ca9867a05b2653c607022e19343a84ca38a220f5c2a24ca18672078461a4c9d846635ca550c4c71541323e6478ce319b2093466f46598c5e0cdc32c41ed86720af406e81ec889b17842264c998af216624e9c573036d1c662b689d304da15dc38c4bc9979204ea64bc4fd086932562b981e50a9912ce0ac84b299230cdc1bb4c8f991e35bc1288d54991f094c1278d50991b16841534c8b84963702643c56d04e930c600d806a837b06f476d452f87ca14ba2afc55f049106fe0df8c30990b121c24f4c838142129a07bc42d01ed31fe050806298fb15c415082ae98f702140b54c7794ce))))) (q (q (q (ReplayFast.packedGroup 6 0xb3470382c100fe013c10f8714838b15c41508a9f0e9609d20d7c5d70b9a151c2a2821317ea01fc38a415582aa141c0f48b870a9a18840d7831710d205440e282fd070e23445ba858e838b0c5c38d8be4835f05540f485ff0a0e2e1c0d78891093e15343108b750bee07141c38d76838b0bf41d9804702e106be0aa88910a0e2e1c1d681e90a9a188438d81c5053505565f781af039205540cfc317066638141b94155839206bc0aa8a2f112105560e485310bfe09540aa84991992079c070833b062e01a45b7817d033e04ea12ac1c9092229dc1d88255131d07260d78bf9039210f4256c9b30fce180221ec48b14ee0ec45f982558bd218043a486d704a90cc61d283a313c509561aa8a9d166a18ec3c941c98a6217fc0aa8aef093906be0e48255060e06bc44641c984aa06bc0e483310666338c58184c9117a03845f14331835e2ba20e4c255035e07243e083310c021d2438f86d7121e073c26488390676038466481ab038e05b4378813d139228946d98a6884ab2fbc0d78255087a2c0c26084c916562d3c45e443d9796273430087470d9a10f2230c4fd16ae10fe2348344887b20c45368b111b2628a212ac1af0bfe17dc0e4831104aa2c0c26488bd0cb22bdc1eb846109be372212ac3110a5e2bdc12a84a0839306bc5e586030e921b5c58184c9097620e422f81c88663242426081cf949626944578afc83932c6c52c89b5141a382448141af97de072453b81cf087e26cc25683330c021d243a7871f0c960cc43178dcf035e338c145859d030e10f2198cad711120cc42edc87f199112b64d98a9d0da6269c61b89ca887f073c2ed433197562ca20e7c1cf039229dc19889a71396270c4bb88cf097608cc4db8a73087d0cc62f486010e921c7c36b87310ee20cc458088bb0976117c58e43318e5a27fc47c82b1046618d41988403095a01f4570477195ea244c50f8b39097608cc1588b171ada0cc2369c5e90c021d243a986d3081e215448b46d38dae1c7c3968792839f072453b85e10da6222419d8b8901c233242e982bd176a0f5c0e781a902e6112c1d88e25106d073e2ff81ce8da7072462145db963e07265f7889103920c445a78af704aa0ab4034842f81c20b6212ac3d30a2217dc5ac41c991220cec2f085ff039201a40438495039f18c45c941c987c614c436985db119e272c4d38983136618043a9840f0ea219343a7864b0e9210cc14882571b722df4217857d0f9225dc3b889c3136209545ab8df1039e0724237839f190603cc08c45db9366176c30087470d9a238446c87b31b2623fa2edc9b30bb618043a9840f10ab29ac1488a2706b5176e4d986010e921b5c3c985db14ca295427e8ccf13bd176e3008753081e1d1c387874f0c961d242198e0905220d7c12b8db916fa281c3eb8e0b014a15f407a8b570bb6241a369c891091617fc31884b9067617843078b9285932654200415590aa1b4c43982c90bd2128c1a182b10c061af43a487470dae1b346db8db302aa0b9a07ec0c701f90b6619b831d03522f2207ec6cd01ea1bac17581b3050a03f435282d90a0611641a2424596f62b9a0e2ca7f040a09140e24793960227fc526868511f1156626386f30ff50a760f4871b062e0a740a680db0ab11e463c986390f212d3e19d8311035a335c32c8af7053e006c0428a8582fe05ba38dc5d705760af438d8b86808b011413149af88e2131c2298a9a91730fe43b1487986220ccc2f081e1053e16ec6d4826c9073217445c883910f21a1443740e383ce038c33f41eb83d62d3a44fc4bf15092236446889e866b0cd414f8dce8f83179c2f489ae82ab1f041748155016230943524c3d987a36d41364a9f9caa0892372c5010dc92a2654f8a8893cf27dc26389e695df117c25c49a193ee23ce4d08aef11e61a1452249ad8bca26b26ecc4491bb1383e1ff85aa9c1b069c3e24c3b8d0a285254ece0b13852556152886c928f25544a347e78e921d1c36b86cd17e62cd43f38a9d098e23e4580868513fd2a764018a9d1b2627c25f9c99b098e269a3f3c98314aa277c6b787e6966b31d4263899b164f28fc1a189f092fb25f4263897a95532fcc470498f9552263a57bca7b03ce076c4cf4abd808612e253dc33b0ba2054407282c0933f0cec53f82c102ad26261e98a7e90ab21544cf436588760d9249fc2bb127d213e53d89890996213a53dc4c9098e2132531cabd098e2bda252c2b1094929760f48beb1762175c0f84a1b867215c463e81e1054236d413a822504460c5c3a549ad8bce17a44d649bf8dae103c608490f966a26fc4878a1b1c12298a508c1e9199123d60b98a7b02d914862908a10915f23d470489fa913f22bc44f4a139c1227b24dcc26502fe30ea484cb2714ba26e44848e091425223626484c71119267e4cf84c5109d21562648854992f114c64b4a2f8bc22e2419d80e11992174c5174e0b94ca2ce44898a1f1c1308cc6374e078b1e30b2379c5e90de52ad61d08ab495732ae45224e0586aa06943e248578992215a379c2ab0de537f604281729bef0cf41df45199c4a05ca16ac2d50a3102ee05d80e8808b011402481728eaf141c3ab8387154d0bbe11582ef04492da61538b689be7131c54b4ded898e2b1a2acc6210ab137a62638abc9b8718bc6e14de783d230d26f2c29f19ad2c962b9872e95d32ba42608b249bc3) (q (ReplayFast.packedGroup 6 0x16e422c87cf068636cc5058c6f046e0d6c17480a310cd002e02b8155017e36ec3a386cd1b260724264800b10d6002c0f580bf039213246dd87470d9a364c08f886e801707ac05f8dbb0e8e1c3c07a81c9120e114c02b815507c60cec0c9863f03da07a46f4800b05520ad4159829b018a07da0f6c0bf02aa18fc0f68dbb0e8e1b34110419383d607242298057017e0f8c08f89d903260aa415a82b303d20a6c06281f7098e1e0a0fbc45301ea36ec3a8864d0e921b542f48471023200b4330400b8bd203d46dd87470e1e11e421b86cd0e9e192c3a486eb06920bac1a385030a0a12d400582950b3507b62298dbb0e9217a427e8b5707520d2423782b5056619820c9c5e9017e36ec3a783f50e921cc40fc811f0f222cec2f480f51b761d1c387845308f2241c21b87510c9a2d5c1d4846f032507ae2f480f5017e36ec3a3870f0392114c23c84cf03d613246dd87470d9a364c263886083d717fc24e8d4f0c56190a0e4c0bf1b761d1c36680f79b2627fa02bc0f700ae131c401411b90561f0c15589d880af015c2ff8323017e03d444881d31a4d015e07b85ff064602fc6dd87490dae12746a789451b2a015c08d84fd0a0207ac3fc8b75038e05840e441eb8ab21efa08dc453086a02a626387b880af36ec3a8864d0e8e1c3c26480f5120e349c08d80570856042c0be81830bd602a469c8d85050235ca07bc5ff064602fc44880f703a6349c07a881083a705f40c18c1502ee36146a18ca9054e27d207bc5ff064603da08fcdbb0e8e1b346c9874f0c960fd42f48501078a332c31b85790d7e14ec14a805503ee1b8a07bcdbb0ea219343a386cd07c6165424e8d4f128a36544088d9301ea349c08d817d030606142f58177186636146cc8d43068e1dd407b40bf8bfe127c05f897c81fb07c45f540bf817e05540f680bf112217fc0aa832301fa07ac64a811f1a4e03d4119411f82fa30540bb8c7a81fb03f43ed87b7192e1f8a07ec5ff064603d4693810b02fa305400e8177049232a4060caa91ae502fe1f1897f0c021d3c32583f50e921cc405f82ad09ca03045208a5114a614042bc87210d7e326429c842917be029c7408703098e1112060c0c1017e25fc14b8725046614040f4851b058a25fc300874f0c960fd407a80fd0af21afc0e9853b0516356468e81f5023e08941fe8cb6852f1c9430087490a0203f414b8a4508a629d44ed42978c021d3c1fa85010af214ec02a864b19321afc0538637078a208436e40fd9496131c51e40c1817e17fc19180c11a4e03f40f6ca410fba1bcc49740fd81ea03f2060c10b02fa061400e801f0182092420e858d0aa5074e28081f90c6e15e435f8c99036a155c05382970d76074a07ec7db0f6e114c15589d90fc902fe1568945089203f405f81e90ade2ec42e780cd819a030e2f08dd6817f0ab44a2844907c6160407e872503da08cc07a897f0c021d3c1fa83c5157203344bf8b570dba00e430087510c9a0cec2c1810b023e02fc06080c28b0713946988425146213a4237811883db07b4693823301ea160652084c7146508ce3ed84c70fb107b60c28177135103f6315897f0c021d1c2ff832301fa1404119856f116216040f687db176e1eda119c5ff064608cc0f688dd149e271449742338f6e1f8c4e287a883db03d46938185182a341432188750465078e0f681e28b0323744eb8247193908ce4a587b71182249c07a82331a4e17ac6b943ad875a24320c9c0f5194e04640c984a6878b14042c083c50a7107e6280858303f1198630087510c9a1d1c38780f5194e11ec08c819306fe108231dc8fd0d0a281207ec63f126a1f9407e8a508443208c5868d93142d049613682751b6a088207ec16101fa04922f5c10b003a090a2a3c85d10a213fc42c45458a0218dc2bc86bf045a14ec145826b03ea0882297c5791ac63262223c0a7088d14761f186ec80df007c5ff406d80de01b201dc615007600f40b840f380a603ca059c0b31831108602886b080eb0a2c03a424f8842093a003c287000d13fe2f5873289232f3461b8940875b304450c41c98f4a1a143da413f89ca071c2a68621027e07244ee822a81fb00d436682ab183e03f21cec39d09fe14720e4c14f031605cc0b6874b02fa330c4e88d26835f305408582bd0cc105560aa81af10c622420e2cd9f198e0f9c6ce41af82aa078419c85e1035e21e418889791bd60a7c30c8da90e2a02441bd41af82aa06bc0e285bb05760eb444881c915ed06be0d781c504d3122c13443ad849231f2134caef112106be0aa8ca1035e07140f083390bfe12744a28891075a0a6c60a815519420d544a28891075a09a40f0833905361e7c2c78547087b172c66c8ad884d3078419c829b040a394c109821714fe0abc38a83d304d2059420084eb03110eb60f085e105760af46d482cd075a25a41e983f7004601fc02743ad859a0784109871500fe32e40e4c3d30b1e31aa0d7c155038a17fc0d781bb928a12720d7c155038a32540f08339035e0a6c02583b907120f4c1c581bb0b1e15220ddc1e106720a6c4488e5304261c540b281ba835f22442f08da90b1e06ba0e2c155067207840e281c90c662c7c2dd82bb1c0e2244072899e86e70e941d187f48393055464a833903c207141d885ff1122127c0e4829b01ca03743cf8e0700460956102858f179d07260f085e11b52) (ReplayFast.packedGroup 6 0x4fc5148e09123104fe0f4833b0bd218043a9840f0e9e192c3a486d70ae6078c52b8a290146033e26389f081472bec53e857908822a4a02bc0c70bd203043008753081e1d2436b8dfb002a002c2ff832300ae028c576848b019e231c342892a819f1d146fa81c7018a04fc5bb40a38bd218043a7864b0e9237ec067811b0146259c66588c6823723e46658afa819f25ac6fa8b03175a11ac08d40578bfe0c8c2f480c10c021d3c1fa87491bf600540f28c9500ae064c05185e9019e25aa0c9c5e915f6151458140cf8a8a259a063c0c1002a031c0aa80cf14da299c5548636824b236c5258a4714022752067c1e9017d031e00585e90c021d246fd8a4d018e2fa425d8931175a1f7a063c4c1024a24ca060c0150ade297400a85ff00160c8c06080cf098200441aa848b1b0a0d0c50a40c1802a15bc52e85ff002a031c19180c0824b2eb43f040c18ade22c412380c0819f36ec3a486d70bfe00543c980c783ca325405f8dc5018d005600a888f001600542f486010e921c7c3968a770916131c2608ab0816b36ec3a385e90169031e19182a10ae230f406340b58556118200ac0151b761d2436b89a10016293405a8dbf114502d62f486dd16ae00e46dd87490e6218e427e871f08e6033c53e839d016a0cc2067c48b15dd0056448801502aa002c0c980cf14fa049440381b915c62fa454441259b761d4c207874f0c960fd43a486d70e3e078419c85e916ae2f34545852f151e15c452b8330819f00540aa81930016033c403812503731d041a189f6819f0f8c6dd874f0c9605542f4800b0dba2d5c01c80cf091612e45728ae9094625b41c08c98819f033c3a741938bd2291452384fd0c021d243a7871f0e62192c3948a31179a28b406785551495033e0f08339054231f42b883cf1b6a15dc7078224816b36ec3a386cd0e921b5c2f482b11b6631bc11b8a75183e02d463140158bd2002c30087491bf61b5c00a80cf134217a430087470d9a1d2439886d71bf61c7c23987290de203cc4628685125103ce54080ae819f291446d8a81125900562f486010e9237ec00580cf01e600544ab8df50e76117c544401588e617a430087490e3e1bc4394824b0e8e1b3439886d71bf60054057c0390c7213f42f482ab1bea072c21a8c1f070602bc17882dd0d6a0c9425484ab177a18d46d982831da503ce0798841024b122c57140f387c617a430087470d9a1d243988dfb0e3e11cc27e86390e521bc4079848b128d03ce01c85e9055637d40e58435183e02bc16b40cf8bd218043a4871f148a28c45e68a2d0916130c52140c7854215c4092400b818e002c24140c78016031c0dc8ad0818f002c0678155135a18043a386cd01e606ec06389ad032618020ddc4c7147503ce40580f3149106e62638a9883271d1c3668d93023f131c4f540f39b2627e2067c00b0906002c30387491bf6252c2ff83231bea1e840678a8d10162b4425e80f515ba349c037810a819f37ec5d680c7898e1ff205fc573056e175c07e40a3855637d42ac846b13b1002e2ff800b093d0056248893c80170054005884e802b031c05180bf002a055400580cf135a18043a7864b098e265c4648ccb1325033e00a80c7014602fc0aa800b07c6078c4d686010e9e192c1fa8749058a033c22984c1098e1db44cb87371322264c146863719320d245ab839f07520f140dc84e908de1f1c3a9840f0ea219346f880f30231033e4d686010e9e192c1fa8749023e26aa063c4ad0bfe06ea00ac00b002a2674263898a802b028c00580150146002c48e85e7098e334c4b740a38016269a02bcc9503ca1a4c0ef820b16fd005626387c68017002c00a8805098e1fda00ac00b017e36ec3a7864b0e921cc438f801502aa015c05180cf017e36ec3a4871f0e621d3c325800b002a055402b80a30dae0f8c06381e30c76131c54b8ccb11c9031e1628dbb0e9e192c1fa87490bd2031c08fc7310dba13f45ab84c707522a6c54b8ccb0c6e15e439081b50a722f7c0e883510df1028e5698acf0a02332c31b86bf11e208b414582af150615cc2aa87291599015e00a80bf0016015c05180cf8992131c44340a3823e002c05180c7898e2a52051c5e91b76131c3a389e50562118202bc9f31c1231bc55188f0802b002c6dd87491bf6028c02b85ff0646002c05f8dbb0e9237ec4a887451bea161406781c7018e224c00a8acd03a62a0c69384bd02222b2c661806f07fa019c65f40158f121e1c2f484fd16ae072c21a8383002a2a0c25e832680af17fc00580bf1b761d2436b8dfb093a251402b80a3975a131c4a1405791e21a144f9400b817e36ec3a7864b0e921cc438f805702aa002c05181930392114c6dd87490daa07ac0f4871b0676114c14d81f1018a0374238839b197d07ae51c82c51b761d242f4850113b229d415a82b30fa236ec3a7864b0e921cc42f486dd16ae18e4263839f075207ac3ea8ccb0f4d07ae12581d10eba171a0c9c809101a140466586370d7e1eac116828b055e1fd42b985550e52201a051c0a30326072626384c90f31064e6dd87490bd2064c0e4811f1045072622984fd14ea1f4a0c9c4530bd236ec3a4850114ea131c3e640a390121e6c051811f8ade07a438d80fc814717a46dd874f07ea0f140fc85010e92201c0518a750f9d028e2f48b570dba00e46dd8753081e1d1c36687490dae))) (q (q (ReplayFast.packedGroup 6 0x2bc199821b06221bf406b8498818f27843f540af815e0c4411581db015e032418880e3093d02be18880c9066602bc181893f033a2e8424f40af8192127c18880c90c522e0c0d380c906220ccc38285cd02ae079c07480b91742007c1ee81e90762390c057835710f6031c66187810f15031e6618153018d03260648303033e032433f81b5025a12643178ce3089e376a064c03506661784064862d0d1903260ed83110666032437e849901c70c2c5d080f2819307a4064820d01c600d42f0849918a618bc08d83b101b60b3c53b811f089e0f7c41b415387ce352469d815319e5047e06a860d023e172c2278837028214f436f81b08193125c43e849708960c445d080c9178202d20d2c591052504ae41b8a76806b0ccc01a812b034a1f141888de302a106d618a87050b9a1c2a095c12b007e06960958035093e0c5438b830b12a904ae01a8333062606d409583130c5a0ccc10d81a506f506d601a81b5025a1f120dac3130c5a0ccc0ab85cd0636283c08dc3130666046c1ba412b82a204ac32341af86220ccc0c9c7050b9a00fc0a640d786260ccc382812f0b9a1a7201ac8bb006a17fc06b849e827f007c00d80e881af00d409f83130666035c18985ff0666086c0c9413f862600d4199813f0e1615fc15d8155033b082c11341938dfa126209fc1e903c204fc01a41618aea13c209fc5ff0932021c334403586ae00d2057c333035e0ae4057411f8722152a08dc183027503ce105822881af04bc0a840c99b2a330c1f58d8c818f339c3c58d3f02a634da060c419073102d66618d9507d23642058c5d7073100d6058849b093e2e8401a888d062a0c2c0d7858911aa34a405a864f109603d43cb40b58fd6261407a8a78806b22343178315061606bc5d08c010b1223ec06080351a4e02d46cd80c70af22c3205ac0f5016903062c4898d1b3502d605a8856806b20642298035016a17bc06040c78e5a1c741e584c9114a20d45008864816b1cb438e84c906fa151a01ac0350f5e208c05a87d0818313f41d28c6109920ac43ca40b58e562802058c0b1092e36f2059c0b3099207ba059c641114102c644583130e2e1624058858901660c4c45e8451016a365c2218882816b15e445b40b39742162426280b195d618a4189810d06661c142e68cf902ae04b4097837b1a8a3314721809d19da134c0ce40af829a055c0248dd2814b012c1da801f01d1028e2f883190289016e30783be80af227c4424035904a13fc411400b97e600d4052805b0bd2002c02b86030e921b5c45d81ab01c20cec0608ccd02d900d602d894b006a146c02b80c10bd2180c3a48dfb0e8a1d4c20786d7182202c201ac05b1176029401a85e90146180c3a486d700b6002c0d580e1067605b409e8db31432028c2f486030e921b5c01a800b01c202940d5833b02da04f46d9871f00b605546648daf144100d6005810d00b602bc051894b02c217a43018753081e1d2436b83ad0bd2180c3a486d70e8e1b341558dff02c200d460f89c503961d9446b83431b6e0b9c32482e904ee08ec25786b309f602cc4d140b18bd2180c3a9840f0e921b5c0b082ab1bfe00d41a18db7096e0d6a057c0af00b622ea057c05b0162002c05280a30bd2180c3a48dfb015e25d436b813d1b6627aa058c0a30bd2180c3a4800b014a016c6fd80af12ea17a430187490dae04f46d9805b098e27e2057c0c501c23242052c0a500b6031c26380a580b60912051c05700b7224402d833b014a002c0d580e102da05f40b980a31c4a0c5c09d40a59112029408f805a814b016c0c9800b014a222408d81b8814b2224051c00b10c6016e4488b0b15da002c0a784e500b6146c0c9810d092a04fc05180b1014a02bc26388ee814b17a430187470d9a0aac60f8753081e1d3c32587490866095c4218b7d1b7202942be857b0a5502be0a780ae8163073c2638a1311d5028e2f486030e9237ec6fa849502c2071c1558753081e1d3c32586d70ae60cf452b8c950162028c23584c713b227a2058cded160502be46981610bd2180c3a48dfb1bea00d415587470d9a1b5c70483431b6631bc17480b1036a075433c80d680b7064c00581bb03a620fc08684e5113217a430187491bf637d40b080350e8e1b341558c1f0ea6103c39886d709fa2d5c31c80f30816072c05a84350996032425f815b015e116402d873f05b60d1c35986ff1da62e74206863483a7074c0f5894912ad07ae0e981bb001612542f486030e921c7c5ab84911275074e00581bb0bd2064c30187491bf637d4062810d029e03cc00585e90326180c3a486d703a625d466689e683a717a40c986030e921b5c4f38e09169223ca0ddc1bb107a06ec0c9800b021a21dc3a680f283772b5c0a78193001604344a380f38bd21b745ab80390c061d24398863909fa1d1c36686d71bf60aac6fa81cb086a02d460f80f308b2116c29341b98a4238243a14193949a131c51f413f8bfe004208fca110015046e2f486010e921c7c2ed40ef8c1e3122005c00b17e5005606886108017002c00a88ba818f1304555400b802a002c22f86c48183047c4fc40579476131c5244015912200542f4800b018218043a4874f0dae1cc432580c700ae055409f81930236130425d81b9037601f40778403027a1c846d98a22837724146658b18837330ec4854193802a0304063805702aa) (ReplayFast.packedGroup 6 0x3a408d85e10c4e30e46008021023e038411e81e10ae9046e0748aed092e2bb40748c01023e046c31981570ba62f0a08dcaed01d21234600811f006a0d540198891018a046c09585bb0ba2071c0f880f9178504ae57680e90bae17642468c01023e00cc048c3b1012103a6019811f0b1200d4005835501d1047e01a8891023e2bb40958493006616ec34a811b02a107c663a8c5911020e94119412b9122047c0ab8033025603742fe85d1006a079c2f08467048104ae576848b1122047c2e8803503d2071c1aa803314ee07c46c2411f95da224457b801b023e218c07081ab1bf9047e4488af70036047c095424f8c4e05120fbcd751ab60944677412b912200cc57b82bb047a06740958413071e0fdc0fb412b806a090208fc2cf03c202140b8403391222bdc4488033023e1a5457680a30256144444880330ba200d4576824f0422152c2e58cd9048308ec120424f91222bb40d18aed023e2244019869517ca16ec2e881cb006a0d54272814f01022d3472e8cbd1a7a347c6108ce480672bb4448803310c603840d588f48067224457b80330c662bb4448801b0493068c6fe4033823e2bb4051803302570f4c24f403398d6163c5768c6b12d200d408f85d305760af416780a3093e04ac10a810b0bc20ff41ff80b10abe156c31182af09da3894019412b859e08ac01a811f0ba60af44488aed0146068c24f810b06aa14c40a785e1054e15b422684f109da10040c4838902ca02045a68cc71b42367c6d1824f19e1028e31380a2823f22442f0811f0ba2076c0f3812b15ed047e4488af715da30b42c78c710036122c1eb8c2d0ba617841d880b10ab613c4056811e835f25640d742459a1632b41f58d0681631764058424186aa361211ec11b033906ee6cf81bb1b4508ee5a88c74846f2bfc4fe832b11ed08ce62c8c7518ee31cc22984fb09c211c2111ca1514be0d0c4dd42218442152c68c85888443370411e858e83f3389409a817283ef175c2ec839915ed07c662c8bd318ea0e945af86d083df05940c4403386aa323c5ee8d2b1b46367c6ce8da5006633c20ebcb03131a2c020e9c1d303ae2bca0f6c631089901a62b480690b0e254a0f5c8ad119617b44cc41d787420e9455b41d387460e9454841cf89ea11320e5c4d9021503062c480c083770f946ce4151854e21b2074cbd301832d0c6c340bd801636f2048c3df018101a644a850f0c16161c5eb4035806a01a424a800e80d300d40078069085e222201ac311066634941998311006a178404886710c66055c2e980bd0c5e2e4a05ec31101220ccc01a815103ce17840ab85d303760b042ec88470826167a048c1cf03c20c4401a85e1017a335c10d8101012102f60e781e7006a03a405e80b906660c440e5862f09de061c1ba41cf839e05fc0c383110bc200d46f585d3037617640e541cf86220ccc01a85e11bd617642e981bb0c5e0dd40ba84ef039709c442341bb99ae0a7c048c659035a02446e141b992221b9450e41a19686162a01ac03503c22af444441538af22cca095c0231c0d04163638b0481c72d0434d8b3a812305fc29640819986350c0898d26806b2fe407183110666054438585cd0606003c382810504460684048898104da05a46da80810306061c01a40918c320242082c3110e161734382849d001e0c4438585cd0342178419981510ba6175c15d812b1156019c1e885cd0bb20412071c3110e161734382849d01c6003c0d083110e1604ac2f0833302a2174c2e685d7057622ac2ec83d107fa0e6422f841881c7003c0d083110e1604ac2f0833302a2174c2e685d7057622ac071829f00ce0aec12085d70666054a0d0c31106660544095800f00ce14d2071c3d301c504ae188812b045504ee40084c7101d04ae18883030666003c0a8870b111229ec072813b0255054e0d28619010a06846028c2282770a7c2e687050bb20f4c24e8105834204142448181069904160be834c806b12742e685d914c1003e082800f006a0ccc188848f023700fc035803d02a104161888889001e0ccc08281a901c2218c28c410595ee006c035800f82a60c44199810519ae046c2e9814d041a39cc007411b82a600d408283110cb2335c31783330bc2046c064410582a60c4401a81b903520384082813a83730c4401a84a10be61c120dac7131a3d06be55a8af0833f0e8c1d288e282a7222470688890c5e0c441998153034e0dea048c56d0121054e4448153006a0d9c3178193889e137c27b415386220ccc444862f034e0dd2096c657106d04ae38582270576082a08fc3b1025503fe306898701fe163c757411b8ac2137c3b140f399fe036608a811319f502be0578cb480471834287802281af18342fb850f090a152a011c4631ba2008a022c0ab01b203ea01ac333008a0c4401a80d7032500d61888045006a126466b821b105e127a064c1870285011601a80f3062a032408d8cd7035a0ccc0a88045028d046e01a80e501e6032418a865919ae06b4199811b04c62a1208dc3150cb2335c0d685d10ba626e43b540c9806a03cc31480c9093503ce01a84990c5e032424f408d8062094c046866703ad03260d480e1023502ee52d8cb4815f34c41f58d2c81230dec048889d04d500d619985e1006a183418880af01921c2c0a885cd0bae00f409780ba81c708544b440c9815e03240d7849e8193)) (q (ReplayFast.packedGroup 6 0x2042011c03500660c64011800b020900de2328cd8804b002c48d8a2b168e29bc4e78bf10ca1008e0198891006e0cec01181e1053617642b68319062e1834012849d089a13b45fd8ad8804b00cc0128023006a15b418c860d091607b2011c5e1008a076c01982cb006e224419d81e700460c6418b824909390116448833b006e0a6c0128033008a085c1fb8968808b00dc448833b05360af40a7803500660c6418b808d0216127427281a3008a02ec5a6404586aa0112046c269004901e62cf884680af056434b40378c1a00cc18b8319006a178416982cd1122039401b856d014a008c1aa8c15093a073c22684ed00ae084c0f780a280af22440198319062e178416680e505a600dc052856d0046127406e860d089a13b428a81cf05a213c40128a7f07a6305401a8355018a143c2a4854b0aee178c0c48165014609cc145821f045a10041cd86c10c0a1d243a786d50c96166c4d78a4b134a31bc4fd403780660c6444882cd0a1e009418b85e1006e085c1fe83ff07ee035c164843d093900de44880dd01ca00cc16682d30c1a009418b8319006a178402b8205131200dc06e80e5029e100403c8c15093a139427584f30a2a0d5411d804480f31784011405780660b4c01a8b9a808b331c6a38d5d13a234aa01bc3b9029a0e32012c033063200d40128091006e053c0198319004a0c5c01a82c5008a1d2c10f821d042e028c53b835500d601040748d5d1b3a35ec6b48cf104a606cc0cf808c808b0ec401a80330632009453b835501d2113c057403780660c5c01a82c5008a015c3a5821f043a085c1d88355166a35746868cf11af635a46ce803704a602640d981d10846198c0ae807880af0ec453b8025023e00d41aa8057166a071202bc3550d160f7c03e8b3500ae3672057ccc71b3a0fac6d1404580660c5c31e8033004a0c5c53b8045089e04b2022c13f07b5009608f8033062e00943a58045067618f40d18172808b00cc012821d006a0c6418b821f042e02f43a5804501470ce464340458c1a178409585d90b9a25a40e084cd0e9614c453b83550aa22cd405180b11acd00961d88025023e00cc18b8319006a01140f080af06aa29dc06c800b17a6074c6ce40d98ada113c19d829b0ba620dc24f81cf07ae05cc03f8cb8815f0114012811f00660c5c18c80350bc20b3407280af00160d545e980f90f3e127c12a8698815f0b3419d831706321784306850f0ada29dc278813c814b143c10288a8808b009419d811f00660c6401a85e1015e002c06c80f3006a02bc0058033062e0c641aa8a7717a606ec022849f048a121c05240f3804a00d4057800b00660c5c18c85e1059a039406e835514ee2f4c07c81c5093e11f45dc40d986aa2f4c07c8160815f00940198a77089e143c3068317063200d42f0813d106e0aec165849f17360f5c2878dc10d6e117c20a402580660c640128dbc814b02bc0888cc6808b03cc6ce40258762029401a8033063229dc08f83170bc22cd424f81510bb20aec165844f006a0d540198317166a071424383d708e6002c30682c501b20a9c66d81cf1972009402240d9838a121c1eb85f708e600d4005850f0c1a0c5c16282250d6e19d4012804f02ae370413081cf008b091405780d9039201120abc293082a18646d5415186aa0714005850f0c1a12120a6c50f040a37042a08bd9036102962f0803306320c5c01a8a770016143c16680a50c1a113c09ec837090a127a095c5e101ae127a079c827074a203a05dc0f3017632c206cccc701b2351a08fc03306320c5c250400d972e00341f0802107262f54601411b8fd635443f740e998ea31641d28c7717a6316437a8b5f0d9500ce019833b11210306005891b00162d145158a6f0d0a273a048c58900160d5404840a3814631641d28c74816307dc2578d7480af22641d183a500ad028e0e9889906e60e8c19883a5014628c465d8884814721344cc87c7195625ea048cbd315bd00ce06081e903c22bb44488033145e03a40e585e119be079c01a835500160244249844917a6046c051815716de2bdc09e813b036a086c2d5857706aa2f4c0da82a907fa0fdc05884031a1a35f434f811f03722cda08fcbd3046e11b41d384fb158627bc476899903d6129208dc03511222bb42f0803319be002c048849317a603040f481e1145e03a40e583550146055c57b83d312d208440da8832814700cc5768091112203040f381db0146031c0af84ef01c3119413840c7889213744d440a3912217845768033006a0d5406081e1012211240d18cdf01c2304c336409195da224401980c103d2078451780e90396079c0e3803506aa028c24f8df9010a172c2e685c90762055c06281f101220f7c57b839902360ec40b784b1135215ac63381c5018d024657688910bc200cc66f80c103d228bc07480a3093e37e42e485cb01222bda051caed112200cc51780e90146127a074caed091600d4576848d018207a453b85e10066337c0058bd306aa0ec40e98d7c8183224457685e1006628bc0a685d30b9a19b46fc80c101d2127a08dc15f0d4103a622485e10ba61ef40d180e19352060429640c191222bb4019814d0b9a37e401a85e119be002c22f86c08067224457b8035023e002c57680e109262f4c1aa80330181038608f8aed0bc203a46008627023630e407086330ae90386448803315da) (ReplayFast.packedGroup 6 0x2ff46408b6b00c22f12046c07d066a023444885ff0166136c24f40bd8302050a059c62f028502360598891066e01f42b882a3114e15dc5f985e9011a0f3c623408d811a2b12059c89100fa17fc57680b3175e18341518337017a261c3de85c30b7a060c5f1818714120f6c244849e80fb01f458540bd8ad22a1a059c5690ce502c61b9811a815f0a241b240a58c320322046c4c7160101f64e2805b91de131c47c4035874e0e8c53e4025806a32540124037867a016a012c025006a17e45ba8507011a00dc5bb82070a960fc45cd4037804a00d42fc8b75011a081c5bb87570e7a2da41d9403595da00d43498891006a01f44b183af188219140378ad8806b02344b180a5006a131c303874f0c9600da03ec8910bfe258c03e80b315b201bc05780b1093d02be19e8573015d02c60d5833d00b601bc5b680b117b21194276820281670234052807d11be180c3a7864b12c600d42638037806e2b1a058c0df0a2501f601280a512c62244046800d00fa15cc0ff833d1bde123c60d817100fe0ecc1c583870bf502be4e9850d0c8a01fc0b3407d806a131c45686070e9e192c247803713da01f44a640a592c622442ff856f1bb20042048c1a906f50236012835311220094184865915d901f62638cd30ffd01e6152802280ef106c0044043825e07e2012c0250972010c448896300de002c03c8c40804b01dc2ef80430ae6009403e800b08361cbc004858f053e0a3a03ec6ef008500960218891067a15cc2ef80250dde002a021cad912c62244021800a80ef224403b8337015d01e62b9850d0c8a01fc5f640778ade177c33685cf176101a66398881078631da025c12910a500de4778a3f1582332c56240358c0e1d3c32587490e6201dc0348b02806718ac61c40258c5e30e2011c56f0efd0036012800d17ce008a006c02500660ae4025833b0d4603940068ca10bea021401a82fb02fa05dc0b7403582fe05e40b7400d806e0094019804b067630d40ed8de7060e0ae401a85e100fa00342458aae801b00d4557804b0bc200d401b80250066328415c833b1bce0c1c3518c3503b601f407280790122003430986c1014a0844232808d05ed02960528b950b963362048c5af0716336436040798096009401986a3006a0cec61a80371bce178465081db01ca1b042ba8c3909da01e203ec49f0d8201f4557403780960cec01285e10c1a00dc01982b90d4630d407280dd03b6024201bc04b004a00d42f080370066328415c86a301ca037406a8af701622be455740b18c1a2abc2fa8abf072a2e5430c8221033500de025833b004a00d401986a3186a03940ed8089006e1b02044c5f5049d012e0588025009600cc444849709260222058c04b091a2222044c5f5028a189c24d407982920382025cdbd006b00d46508022806b022401a8c7102a900d604481e901620c140598de70c4200d40db85c90baa0ae42e888470472023433b4035811207a405883050cca379c30a82b90ba2178401a80db053a012c1b78b6d0b962f6403c4035811207a405883050cca0ae42e880b31bce186c31080350cae02f41fc8c02817b0a9c1fe822a816731c404440b1811207a401a80af92c6002a03ec735072e01f2052cd4f0801003624e8d4f0c560032048c0d5020d02360bf818704e1022601182b9004a0be401182b9004a22442e881c70112008c44882b9004a174462d81c70122023430086dd0e921c7c34d8b3e8123076c0e386a301ca037415c85e10122178c23340918d46039406e82b90bc218043a487470e3e1c3c28f85230d3613e42da839b0e6a2a9428a84650826133c1cc83bd08ee2c3a046c5b30f9502260448b091511022656d84bb154101de0928a4880d3075c5be88f8804b0c14011c07700d207a4011896318da009450d4077806a00cc18c802300d207a44b1800b17a62ec42eb856f11622dcc1aa8247011a022448d88bf17e22b2403b8cdc811b07a407e4069806a2cd4576803506aa008c019831900d202442b880ef011a02ca048c06900462bb4315803500660c5c18c8a2b10662cf44e7891b012222cc5f880c1168a2b2436c86db08ba0fec6b786350dd22c4c201807d1641028e26388f6811b178419d8cdf0c56030c61c8c1280d3008c576862b006a002c3068b5b00462bb401a800b0ad21834061808d00660c5c03480a30f92271c42f818d1c05028e05280a3015e2d9c41d88b71c062c243a489bf0ea502be5b388b481471e8c051882c814b1f5c5b388708147380c3a4832d0d79023601a8033063229bc5768023006a002c30685690199020e0a58514804b07a419c857303c61a4c0ef83af0106059a011c03500660c64046802303d2028c05f8024814702340198319006a02f2048c033063236f2046cc710047008c01a808d001600cc18c8b4306aa2f4c2c48da6811b00cc18c8105011a15b419c81e1004600d45af86030e921d1c3a9871f0dae103c04880a30132295c5f940a394ca293405184fb087e1bd204cc0cf13fd02465338a2314ae271a046c03306320414011803516be180c3a487470ea61c7c36b840f011a026459a80908133038c48c8a2914da30444e640918dae024458484fb0e720264234834501460d6c14888cf14ea2362051c9df0562260a04cc9ff11f2269c6088a4c812329945918912811b299c48a8b4118ee2c8a022c803098e)))) (q (q (ReplayFast.packedGroup 6 0x4be59c8579167502b60978b2c80ab00f42c48ca503ae015405684c7157502b62ef80ad025f054c59740ad83ae181c3a4871f18ca2b0202ac5df00aa15e459d86070e921c7c6328ac680ab131c562403d80aa02b401e812f112102b657684df10b602b41fb801b07b504fe576848b14ed015602a80df982e08646344055854a04dc09685dd038e089c2738c2f00aa2dac16f8473027e1684652828703f61ab475886fb0286128427584f3193e2ff421d809d01bd050e1f183f3079a322209fc269027b326c5b58a770b6e372c1f58c80826f123c576412f8c3e0642096c21318d104ae3a5863d02e5021e31780371bee261c2a7807680eb021c63440738e1201d40398ce0824b018454441239be62b3a090cc110e89003e0078410823f003c480411d801e108208dc00f094d03e6007879c81df003c33740df801e3a1206ac00f174d01de2b9860d00ed034e2758aec809f01fc02740cd892e2bb2063c47f171901d6384807504a2354a05ec6170c3e0ddc27340b5972203aa057c12907e6121c057801f05ea177424f40b385fe0b4c29440af87e60d2a04bcc3107b5022e0d6862f017a308a007c00f137a003436b808b0eee25cc3b4408b8dae131c3b389730ee5003e04b8aed001e003424684970c4e25c404587790ec21e243bb89730db211746c98abf0edd003e57680970f1e124c0078971092e022e04584c70ebd022e068808b098e1dca04bc78d098e1e12045c65f12e5021e006832280f3179c61b404b80961282036c0b315d9017606b832e80af34d4453404789e61142020c30d18d100be5b5802399120f9c6404011819a2332001caed023e000c06380030ade19ac06a84dd0405000e02b83bd0ade011c020811b01be28d4008848d00ba00bc03c8023023e177c27280870006025c03680b50176022c07780af01a636c2077c3c3103612f43fd40d388ea34ba045c08b14e102d66f7848d021602242fa8ab2811702ec07c88151b6234bc1e0808a80db37bc0438a351a263414304836f016a02ec03640b585da042a036c32901f1000e2b7862b0005015e2b7801100f218ac0018011016615bc02380410bbe01e4008802f091a0f7c091809700da037c6f780570c1200346134057805e048c2b780470082046c06f8a350022123402e8079023e177c27286911b1e3504660810b022a00a469180af016a13c4370805719d1025e06f805d00f20034687406d805e0044246856f00f20f7c09180470082037c2ef8d030766003405986090585011e06f8011091a017403c8def008e02cc085404780da037c00885df0b9e175c03c85c906de011c28582fd0a0e1234651852500ba00bc011811f0236139404b40af8fda1fc420387e8812f02ec07c84e30652025c6a68cf71a6602bc6b04097812e11d46798d491abe02be0ac89d0812f334468d8d1d02b208d2036c011091a01e431585c9028a003406f85df0b9e175c1b780471bde142c17e85071946046c51a805d005e008c08f859509ca025c0368d131b62352c6d68cf5017603bc697406d808e025c246817d0306042c0b1806d05e6164c61580d31a2232bc6848d1500a202ba077c47501dd037e2b7862b002207fc40e82010b92051410c811d0b5102fe0ff82010a16378202ec497002301e400888468083302415b402f80f215bc2ef802f056e2dcc2e785d70b9201041b7402f80ba086c108821d03ca389409b811f0ade22c408d82430b2a35940178aad1a0900be6b98d7919d61c34017827f0d4d017603c8023023e18ac01f8b7300ba13da03cc0230c56047c22484f68047047c08d856f01be254c01180790b262dd4249820d043608640c38185017e002c5e98c67092a20ca06fc0df0c5615bc275811b0006300a06fc62b09d615bc2d882a1077600342ef8011030e0cfc06f411f834618ac2b784f30b62047c10c821b02021bdc08d81bd05aa0a94006833e823f13cc3158c3f16ea04762c9811b8c56258c2ef868d01aa0972079c12101e5033606689c0822311d43d641078e9602e2082c5df164903f62498aec815302a43dd40f18042006c0f9404d813e1aa401580f0800717c4391854d028a3604026800281db120424c40ab8c4a1c1a045c0ab08ea135c42440098cf6022c004403d816e00f408e80ec81f3205c40940f3816e306a076c00d01d901c6028842d00e23a9434740ef82b2159c44b40e9974a2e8c31140e5861231a2071c22f018a05240b6404f80ce013a041c56d067a09d4137807f010503862f885f7093d037e3468c130c45037618481c281b713ec4a78cb312bd03660f2802481af071c01240d581aa15bc31585a70aba1dec15b8dcd009a035c25881751351035e26e827103ba119206ac0d50ade105c1fc856481ab15bc20b85650a121a0205cc17302de02e403240cf80c2002a066c1cd001a248a004c429083e1012000c3550012100c07c8069000103263f9882d07862062061c01d002e07ca060c1d904d502fe0c38bda8167189c55f4049809207ca041c23f010502461d283a3146101f66fd86d700f901860068060811b0a7c19b831d012101f61178ba9032d0186576807d11220a7c4c3818700fa0cd404683e311220cdc0d6829f130e060c1a0862f06ae053c3b188b907fe122c043860713661d1c3668061016608940fa8be3018a2c2c7008b6312ed02ce1338c1c80c3) (q (ReplayFast.packedGroup 6 0x16f4025803116d6017c3298e3301f62f12008c007000a003e2248aec800f00140048c4e800b008c53b803d00122dac002800f000e08942ef85dd0bc2071c5fe8115027602a44ad8828800f003c0178009000e2dac1d58023002200142ee85e10042009c6148bf7173e1ae405b8bbf04620b841728113027637fc05440278bbe187c30b861d0bc22ff40748c2f01d61ae40598c1d016e097c5e28c45103e044c0388c79030e327a007c00719360044004800716d60eac01180050c3e185c30e85e1185e003c329802700c62e2c014802b01d1003e13c805102f6003c64f402f80120014114402396d6001c0118c9a805705a407540238a3a008602a8005800e326c0218005049637040048c57182e09346224005808600245b58005004236d41778009000e0eac0288c57182e31e4015827b01f23294490813d19260f8c214811a8043001c002802107c604f2010c009000a010c5b58c17000e0eac28b86530d5e002462b8c17188a1aa401785510b1a3292002cb6b0012001c00280110a62187c30e8c9b007232942a18c890b6e008c634820f00410016008800716d600142a18c9b194a00e601c8c170087083c63440398bbe00bc1f183eb18b900be01585e10b2e257413e85df05322d740e6865d15e20dc42608446800b00240038b6b0756081400885310bbe178464d8c89169616dc011842b0aee0e6c6078005182e00ac5ae86530caa38f41a78385192621140df8c45191e013434481d4804716dc2008a76804309d460b884500562d746498701011d00460048c56800f00841f18b6b000e0fe4017800918ae2d743298e3d0022061c1f98c8907f232041bf83e3193e10dc1e3847503062f12010cb6b14ee0044003800900720bbc112820b00422db41ed80228073010c01c8b6b008e001c0048c57182e2ff41158b4b194a00c413e843b01aa2f12021c01116d6001c00482ef14ee00242ef82250086150c35b802107b500e60698c9e80232dac0088531001217042de807500f60f8c1f983f90a9632246408c5706fe027c28b86530cb638f473083c9086e327c0bd803917f902462ee809080f701d40088007001217741158225040e01ec048c4f31bbd01ee0048c5718f200ac30f86170c3a2ff405e8359021a04c405080e680f31774250849f09d6216a03ac007182d00c62ee812919090046003861715da2dac60b802b18f2002462b861f09e60ddc5fe835900ea3224008803080eb29342ef83ed07e6320453b83a1012228da02ac009044900e60048c5718f224dc0498c8b188900c60048c5704f6027c644802300c6046c32d8439086239846528c93126e2484622402f81362d8401c8b5280232dac015800918ae09ec2ef861f0c2e18745fe80110862324c4228389171616bc25980e880232dac0048c57013e01ec08f4007889e0fcc22783e318d22dac107800918ae027c64485c10b7a152c617800701c9002603a8b6b0bbe01541d88011012a05042ee8031021a1264272802f089e0022017c0550062004404a8141005e177415082a507be182c03c8041014500266498c9b0012320203cc02f00aa29dc00885df0bba238c47688e711d201e4472409580aa021653b85df00870ec4011402f80aa29dc00885df0b8216f42f0824b008603c410d83b7041a2a9c1ee802e8087092c0218055002202541ec801b010a2e2a04dc02d0056303204ac09500aa29dc5c5853f005d025610f8e251701010e04a824b0136010c644805500220f640a083df0042113c30582428087015453b80110bbe187c2ee8c9b076232041f58b6b0086224204dc05514ee03cc1f3809b190103ce03a8b6a81bf29dc2ef8c9b016b0f9462e409b80aa314204acc1704a23112021c043093d015601e8031813631a410f80950c3e185c30e85e117fa2dac0188054812b087c2f080110c3e185c30e80df17fa2dac04a814f01d602860ad80e8812b02542728234813722440d18aec812b177424e407b8c3e185c30e85e116d62ff408a811301d203cc5e240418082002a01ec49515d900c6089821f16d50046096803100220c746344011802217042ee8b7109420044018803d0b822dc430b81a7032501d610f8c68807b0a94018c03118d204dc2734031821200442e085c50c2e177410383d516f231340bc8187179e12842b184f6802300f401885df0c3e185c2ee861d0bc231a41b1836d18f22ff414f830901be084c10f831d002230bc5b5813b05c6015608a8bc501d202dc0be80b4807b2bb4247848b0bba01d4018803d0b8218742e185fb0b221a2c6528d19168500c601e807b14c600f402a807b0c0e1d3c32585c10c3a06940508095171604b4617828b0b36167457d809b01be00c43aa84c90d4a131c62a40a180f6177c599407b80f6170401e80550c3a069409f8b85194a04b4617853719121a2c1f98c9b07c62e1465282870bbe179463486030e8e050c4e180df0a6606cc2ef85e112ca2bd410f8b0716d6115422b80a1005604720a1cc9b07c60b7c63480df043e07ec5b58e490056194c63f413f807a170430e8d1900a901ee01e807b01cb1644652409584b6039203dc4fb007a015403d8e030e921c7c5498727027d01ee2638c690c3a17042bb819b034a039412d82591716305c018821f04262dac61780950a6e322434583e300c6195474f8dbf00f5039615380e500c1) (ReplayFast.packedGroup 6 0xd403480071b110046031804300d6006c0188061006e0f7401d801919aa086c10a804d0e96003427980b900220da4037867d00ee355c672810f1ae209443d84005809a018c021874b00b200c4006800509d613cc2b580b900d600fc19e801900360f64045808300e201cc1238565000e018c0218d211b1611d4044408b8062018c68f8c0b021e360c0888d7e800b018c021863d000900d66be80351afd00160318043011600fc002408b809a018c03a8d84800b018c021874b01161aac00b801b000a03040338e53177500166ca804d00c6010c3a5800d000a35f46728d011816109c60388c2800b01b426380048117018427b818102d500be01880630086018401b802e811336246e38cc080f300c45764055924a0152002c0051335001e036800700f100160028b2680d30014034402581560092000c0050001021e0448024810b00141114083800a31ca03fcdf9004901f6341802480f7280c0124079800a316203bc00518ed01d60028b4c80e300145ee406f800a3232036c00518e9019e0ca802480cb00140c74063892e0092030c6270049017e2f9802480bb17c4012405b800a160202bc00514990156002893880a705140124051800a1df2008c33d02e6004403f8264809f03f40124021804a0c3c190817d030a0082026c00506a9012e06680248017002c00381d6808f009405f81fd0c32168a021c49300490106036802480631234012400595da009424b8004805f2f04015402d803a030c0ce402b9b2200c46614021818e0082012c02d098e0092002c02f09260c7c0068005035a0cdc0838cd70cb20404052802a800b0c7c0068005001100be18f800d000a040c004c0eb1a09001600680050012125c0654009805e001606281ad066e05b40bf80c50012051c71282d9035a0cdc0b6817d0cb20c7c05d8004806300c46ca4039893e189c01bc49f01c2051201ac3e514ed00ce1f38a7680630fa453b4005800a04ea017c0051b7900b60028ac8804b0014582402184e22d5200ac14b16a9002e09780ac800b002c26389f1000a181c3a48dfb00ba0092005c005001a181c3a48dfb01ae2f82002cc5b001600140308a3f00160014448802f019e15b419e85510496266c2f486030e921d1c3a9871f0dae1b3420789f11ad636bc52b400b898e00140308a4d112200bc0678aed0c1a00b44d3800b1605001600284c713e2001430387491bf600bc4488b51098e2bb40188803002a0082018c33d060e06ac071894e804300344a74005952627fc30387491bf61d4c2078005112200bc576803712b62c0c0e3833d097a2d5430780330e9e192c11780c5006a15b438c80310042096c0b940358c0e1d3c32587490e3e00bc0378b010e520e6c2128035009e16645d98577041100de006895e80672bec448802f0c0e1d240028aed097a2d543a7864b0e3e1ce434d8425038e2c0c64c859d16020a2c018c4dd0105001656c802f11220cf42b8800515d900860c5828b00420d7c526402f80b626f41638025801a2c2a005c2df001615442f48099068600940068b650c060afc02d87490e8e062c19e871f0dae1b3403e80db1ad5009662d8099068617a406c8b6500b500260188105001200bc02b808b0e96021c080836301fd00263178031006e041402b85730012124c019854d004a068403b403383ca00c631781ad005e003406e829f0012379419b8987063e2f8c5c781250d8100be317808c800b0014019402d800a1ef2015c00506c10086002836a80230014311400f8bde345a004c00517a1001e1d28a76800b003c00486170c3a16a4003800518d2087400283f707fa0f8c0078ca5000a32246408c17042e2c546174007800e001430f86170bba18742f081270e96127c2438c8901be15ac02380e902e6032a003c007001e001400486170c3a00442d4802100560f8c57684e5001e00246528bc518ae326c644805304fa111c053842b06e203ba015c5df14ee326c05a8c88804313ac2d24011800e00142ee83f700420fbc6258481093e04e453b861f00121bf430e800f0b82066c2ef85dd0082074c62f4007801e00142e085dd000e31a400883ff00f2127c10b8bcf012d00460088c68800f00b4017802b10b6001c53b800f0012185c30e85ad0bbe329462b8c9b1902165c0d7402f800a0fdc644402d98d20ef40078b4b10b6001410b889b02462f1423a8c9e8057001430b85dd093e126409a84f6802304e4002400f98d20014004861f0c2e18742f0800f026608740158de30e9609d45c58c57182e03a4129801080570014634800f00ce085c00485c10b7a185c30e802b0b620fdc2a585908057377400240118f6623e406888c6801f187c2f0800f0056031401680cb02da05f4008402d807a00ac63480050272001430f85e1020e032a015c00f18d200142f081390056019405b80108057185c30e861f01d100466348005001216f42e28187060202f2007caed18d2001430f861709ee0ffc09c812b1121001e00285df099900160028011001e001a008cb6b010a00442ee8007090213ac24c40218bba03b2008c0110bbe0ec40038c69002202445b58c8100422ff453b84e507ce00b42df8c89015e2f146df8696804f02c44144023813a047a010c011000e31a40488bfd18d200442ee84a10262187c30b861d01d200442ee84a1021a12642398c690b86))) (q (q (ReplayFast.packedGroup 4 0x37d4364840915da00c4002847108a63752002caed1bea11a4021800515da00c46ea40058d921934361870f01ea17bc23d80330231000e367845d1bf61b5c373812080030084000808715d90006001803d000209a40858005030606140218d851b32001c00a84d10109001e0018043000200f41348177182a0034065806519f9001600182690002060c0418d848007012c002802500060004006807f00be004c085802d054221b2002c00704d200c42258001000e121c13480050055001e025800700c22bb2003c0010216007c00e817703063054002805300ba082c2c883e11aca19f403b8d87197a34046bf8d3d08720a1c01481150045001603c8001009e004a000caed00c6003400080cb001a018c0048001809a00040318005000e002c682802f09e6053c2728075197a347c0cc8d3c8017018c00680431a1d001e0028001005e13cc0404001800e00c402180050002018c030800d0346014c2e4800b002e00443ad8b990092067200bc1fd040239743108c1c8023010c03180271b19002e0218031002e018c03e807b00ce00440058026802f010c1ef400b808616240058d54802300c40318043166203246c440058086018c6e38004800f00c40318043007100160318043006201840268005043601ac01b801700360f7402380111b2a) (ReplayFast.packedGroup 2 0x60048007178e000407a82df009a34aa004caed00622582003c0070082247a003c041123900160068b0b000a01045f940058556001402b805100f2016c07a85ef08a61d6434386cf0e22045c08c86eb001e11e423d809d050a10dc07783790976130426a4005800a37d436186cd15da00c407b8ad4800b)) (q (ReplayFast.packedGroup 1 0x269c56a80f5018a117437389a700ae01b402689ff06ba34ac001818b02fa32a447c4007800a000406889a700f22b5407b80568003001c00082df00a9) (ReplayFast.packedGroup 0 0x12c022800d00820004002810d019601e4003800501a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25104 : (runProg 6 (evenMask 217) (s25104,get4 s25104 0) p25104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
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
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h79 h84 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s25104 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4857 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z942 u20 20),(R Z5551 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1867 u116 116),Z6348,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4995,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u7 Z1143 7),(R (R Z5704 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2220 108),(R (R Z6622 u52 52) u116 116),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3427⟩,⟨⟨(R Z519 u15 15),Z5288,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1393,(R (R (R Z5785 u63 63) u106 106) u127 127),Z1393,Z1393⟩,⟨(R u57 Z2518 57),(R Z7128 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5439,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u1 Z1666 1),(R Z6062 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2837,(R Z7735 u28 28),Z2837,Z2837⟩,(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4888 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1017 84),(R Z5577 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1928,(R Z6412 u28 28),Z1928,Z1928⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z341 7),(R Z5019 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1221 84),(R Z5727 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R Z2294 u106 106) 108),(R (R Z6704 u52 52) u116 116),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,Z3495⟩,⟨⟨(R u108 Z576 108),Z5323,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1440 84),(R (R Z5837 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7249 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R u79 Z787 79),(R Z5467 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1723,Z6160,Z1723,Z1723⟩,⟨Z2914,(R (R Z7785 u52 52) u116 116),Z2914,Z2914⟩,Z4747⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4945,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5608 u106 106),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2042,Z6476,Z2042,Z2042⟩,Z3324⟩,⟨⟨(R u65 Z428 65),Z5195,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5746 u63 63) u102 102) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6841 u28 28),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3550⟩,⟨⟨(R Z620 u15 15),(R (R Z5363 u102 102) u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1553,(R (R Z5867 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2657,(R Z7446 u28 28),Z2657,Z2657⟩,Z3835⟩,⟨⟨(R u65 Z854 65),Z5497,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,Z6216,Z1771,Z1771⟩,(R u121 Z2951 121),Z4795⟩⟩,⟨⟨⟨Z163,(R (R Z4968 u93 93) u102 102),Z163,Z163⟩,⟨Z1112,Z5639,Z1112,Z1112⟩,⟨(R u121 Z2123 121),(R Z6544 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3373⟩,⟨⟨Z478,(R (R Z5246 u63 63) u127 127),Z478,Z478⟩,⟨Z1355,(R (R (R Z5767 u63 63) u106 106) u127 127),Z1355,Z1355⟩,⟨(R u79 Z2440 79),(R Z6982 u28 28),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3613⟩,⟨⟨Z680,(R (R Z5389 u63 63) u127 127),Z680,Z680⟩,⟨Z1634,Z5998,Z1634,Z1634⟩,⟨Z2766,(R (R Z7564 u52 52) u116 116),Z2766,Z2766⟩,(R Z4011 u106 106)⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6284,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u126 (R u121 Z2998 121) 126),Z4831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4863 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z958,(R Z5559 u93 93),Z958,Z958⟩,⟨Z1885,(R Z6364 u28 28),Z1885,Z1885⟩,(R u108 Z3107 108)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z5005 u102 102),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u7 Z1149 7),(R (R Z5711 u102 102) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2241,(R (R Z6646 u52 52) u116 116),Z2241,Z2241⟩,Z3437⟩,⟨⟨(R u79 Z538 79),Z5295,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u84 Z1425 84),(R (R Z5795 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2538 121),Z7139,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3706⟩,⟨⟨(R u79 Z754 79),(R (R Z5454 u102 102) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1692 65),Z6092,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7741 u28 28),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R Z4555 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4893 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5585 u63 63) u93 93) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6430,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3303 126)⟩,⟨⟨Z387,Z5034,Z387,Z387⟩,⟨Z1235,(R Z5732 u102 102),Z1235,Z1235⟩,⟨(R u46 Z2300 46),Z6725,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3503⟩,⟨⟨(R u108 Z582 108),(R (R Z5330 u93 93) u106 106),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1464,(R (R Z5849 u63 63) u127 127),Z1464,Z1464⟩,⟨(R Z2608 u116 116),(R Z7256 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3784⟩,⟨⟨Z796,Z5473,Z796,Z796⟩,⟨Z1732,Z6172,Z1732,Z1732⟩,⟨(R Z2926 u116 116),(R (R Z7801 u52 52) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4771⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4952 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R Z5613 u106 106),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨Z2073,Z6492,Z2073,Z2073⟩,Z3333⟩,⟨⟨Z446,(R Z5211 u102 102),Z446,Z446⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5752 u63 63) u102 102) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z6861 u52 52) u116 116),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3569⟩,⟨⟨(R u79 Z629 79),(R Z5367 u102 102),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1564,Z5956,Z1564,Z1564⟩,⟨(R Z2662 u116 116),(R (R Z7472 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3859⟩,⟨⟨Z871,Z5503,Z871,Z871⟩,⟨Z1788,Z6232,Z1788,Z1788⟩,(R u121 Z2955 121),(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4972 u93 93),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1121,Z5647,Z1121,Z1121⟩,⟨(R u46 Z2141 46),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3382⟩,⟨⟨(R Z488 u106 106),(R Z5264 u102 102),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R Z1364 u28 28),(R Z5771 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2463,(R Z6994 u28 28),Z2463,Z2463⟩,Z3619⟩,⟨⟨Z689,(R (R Z5414 u63 63) u127 127),Z689,Z689⟩,⟨Z1641,Z6020,Z1641,Z1641⟩,⟨(R u126 Z2800 126),(R (R Z7603 u52 52) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4275 u106 106)⟩,⟨⟨(R u84 Z905 84),(R (R Z5537 u93 93) u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1825,Z6300,Z1825,Z1825⟩,(R u57 Z3022 57),(R Z4838 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4867 u63 63) u106 106) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z999 84),(R Z5566 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1897,Z6376,Z1897,Z1897⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z313 7),(R (R (R Z5011 u63 63) u102 102) u127 127),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1197,(R (R Z5715 u102 102) u106 106),Z1197,Z1197⟩,⟨(R u108 Z2277 108),Z6664,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3447⟩,⟨⟨Z548,Z5301,Z548,Z548⟩,⟨(R u84 Z1431 84),(R (R Z5815 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2547 121),Z7160,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3718⟩,⟨⟨Z774,(R Z5458 u102 102),Z774,Z774⟩,⟨(R u65 Z1700 65),Z6108,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z7752 u28 28) u52 52) u116 116),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4683⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4902 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1027,(R (R Z5598 u102 102) u106 106),Z1027,Z1027⟩,⟨(R u7 Z1990 7),(R (R Z6444 u52 52) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u1 Z398 1),Z5040,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5737 u63 63) u102 102) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,(R (R Z6746 u52 52) u116 116),Z2336,Z2336⟩,Z3519⟩,⟨⟨(R u108 Z588 108),Z5344,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5855,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2613,(R (R Z7285 u52 52) u116 116),Z2613,Z2613⟩,Z3803⟩,⟨⟨Z811,(R (R Z5480 u63 63) u127 127),Z811,Z811⟩,⟨(R (R Z1759 u102 102) u106 106),Z6188,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2930 u116 116),(R (R Z7840 u52 52) u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩,Z4779⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4957,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z5620,Z1082,Z1082⟩,⟨(R (R Z2081 u72 72) u103 103),Z6512,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3341⟩,⟨⟨Z456,(R Z5222 u93 93),Z456,Z456⟩,⟨Z1326,(R Z5757 u106 106),Z1326,Z1326⟩,⟨Z2402,(R (R Z6915 u52 52) u116 116),Z2402,Z2402⟩,Z3575⟩,⟨⟨Z653,(R Z5373 u106 106),Z653,Z653⟩,⟨(R (R Z1579 u15 15) u63 63),Z5972,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨Z2719,(R (R Z7510 u52 52) u116 116),Z2719,Z2719⟩,Z3863⟩,⟨⟨(R Z885 u20 20),(R Z5509 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1793,Z6248,Z1793,Z1793⟩,(R u121 Z2959 121),(R Z4820 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R Z5654 u102 102),Z1126,Z1126⟩,⟨(R (R Z2160 u44 44) u58 58),Z6576,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3388⟩,⟨⟨Z493,(R Z5268 u106 106),Z493,Z493⟩,⟨Z1373,(R Z5776 u106 106),Z1373,Z1373⟩,⟨(R u108 Z2497 108),(R (R Z7007 u52 52) u116 116),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3642⟩,⟨⟨(R Z703 u110 110),(R Z5423 u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1653,Z6032,Z1653,Z1653⟩,⟨(R u126 Z2813 126),(R Z7643 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4365 u63 63) u127 127)⟩,⟨⟨Z910,(R (R (R (R Z5541 u63 63) u93 93) u102 102) u127 127),Z910,Z910⟩,⟨Z1848,Z6316,Z1848,Z1848⟩,(R u121 Z3046 121),Z4845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4875 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),(R Z5573 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R Z6396 u52 52) u116 116),(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z337 7),(R Z5015 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),(R Z5721 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R Z2289 u106 106) 108),Z6680,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,Z3472⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5311 u63 63) u127 127),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1435 84),(R (R Z5831 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2556,(R Z7192 u28 28),Z2556,Z2556⟩,Z3757⟩,⟨⟨(R Z780 u15 15),(R Z5462 u102 102),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1706,Z6124,Z1706,Z1706⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z7766 u28 28) u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4740 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4934,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,(R Z5603 u102 102),Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z6460,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3320⟩,⟨⟨(R u65 Z418 65),Z5051,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R (R (R Z5742 u63 63) u102 102) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6787,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3545⟩,⟨⟨(R u108 Z592 108),(R (R Z5351 u63 63) u127 127),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u126 Z1544 126),(R (R Z5859 u63 63) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2634 u52 52),(R (R (R Z7360 u28 28) u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3824⟩,⟨⟨(R u1 Z828 1),Z5491,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6204,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u57 Z2947 57),(R Z4788 u102 102)⟩⟩,⟨⟨⟨Z141,Z4961,Z141,Z141⟩,⟨Z1103,Z5629,Z1103,Z1103⟩,⟨(R u57 Z2097 57),(R (R Z6528 u52 52) u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3355⟩,⟨⟨Z464,(R (R (R Z5234 u63 63) u93 93) u127 127),Z464,Z464⟩,⟨Z1338,(R Z5762 u106 106),Z1338,Z1338⟩,⟨(R (R Z2427 u15 15) u63 63),(R (R Z6957 u52 52) u116 116),(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,Z3593⟩,⟨⟨Z663,(R Z5377 u106 106),Z663,Z663⟩,⟨Z1614,Z5984,Z1614,Z1614⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z7529 u28 28) u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3875⟩,⟨⟨(R u84 Z891 84),(R Z5513 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6264,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u121 Z2963 121),(R Z4827 u102 102)⟩⟩,⟨⟨⟨Z268,Z4988,Z268,Z268⟩,⟨(R u7 Z1135 7),(R Z5663 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2212 u44 44),(R (R Z6594 u52 52) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3417⟩,⟨⟨(R Z514 u15 15),(R (R (R Z5276 u63 63) u106 106) u127 127),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1389,(R Z5781 u106 106),Z1389,Z1389⟩,⟨Z2507,(R Z7043 u28 28),Z2507,Z2507⟩,Z3649⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5431,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1657,Z6048,Z1657,Z1657⟩,⟨Z2826,(R (R (R Z7695 u28 28) u52 52) u116 116),Z2826,Z2826⟩,(R Z4431 u106 106)⟩,⟨⟨Z935,(R (R Z5547 u93 93) u106 106),Z935,Z935⟩,⟨(R u108 Z1855 108),Z6332,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z3059 121),(R Z4853 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4858 u63 63) u102 102) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,(R Z5552 u93 93),Z943,Z943⟩,⟨Z1871,Z6352,Z1871,Z1871⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z5001 u63 63) u127 127),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1145 7),(R (R Z5708 u102 102) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2221 108),Z6628,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3428⟩,⟨⟨(R u79 Z525 79),Z5289,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1421,(R (R (R Z5787 u63 63) u106 106) u127 127),Z1421,Z1421⟩,⟨(R u57 Z2524 57),(R Z7130 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3691⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5442 u63 63) u127 127),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u1 Z1668 1),(R Z6064 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2838,(R Z7738 u28 28),Z2838,Z2838⟩,(R Z4543 u102 102)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4889,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1931,Z6416,Z1931,Z1931⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,(R Z5728 u102 102),Z1223,Z1223⟩,⟨Z2295,Z6708,Z2295,Z2295⟩,Z3498⟩,⟨⟨Z577,Z5325,Z577,Z577⟩,⟨Z1443,(R (R Z5842 u63 63) u127 127),Z1443,Z1443⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7250 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R u79 Z788 79),(R Z5469 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1724,(R (R Z6162 u52 52) u116 116),Z1724,Z1724⟩,⟨Z2920,(R (R Z7789 u52 52) u116 116),Z2920,Z2920⟩,(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4946,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5610 u106 106),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2047,Z6484,Z2047,Z2047⟩,Z3325⟩,⟨⟨Z436,(R Z5197 u102 102),Z436,Z436⟩,⟨(R Z1282 u93 93),(R Z5748 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3563⟩,⟨⟨(R Z621 u15 15),(R Z5364 u102 102),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1554,(R (R Z5868 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2658,(R (R (R Z7451 u28 28) u52 52) u116 116),Z2658,Z2658⟩,Z3837⟩,⟨⟨(R u65 Z856 65),(R (R Z5498 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z6224,Z1773,Z1773⟩,(R u121 Z2952 121),Z4796⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4969 u93 93) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1114,Z5640,Z1114,Z1114⟩,⟨(R u121 Z2125 121),(R Z6548 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3375⟩,⟨⟨Z480,(R (R Z5258 u102 102) u106 106),Z480,Z480⟩,⟨Z1358,(R Z5768 u106 106),Z1358,Z1358⟩,⟨(R (R Z2448 u103 103) u127 127),(R (R Z6990 u52 52) u116 116),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3614⟩,⟨⟨Z681,Z5393,Z681,Z681⟩,⟨Z1637,Z6004,Z1637,Z1637⟩,⟨Z2767,(R Z7591 u28 28),Z2767,Z2767⟩,(R Z4197 u93 93)⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5532 u93 93) u102 102) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1818,(R (R Z6288 u52 52) u116 116),Z1818,Z1818⟩,Z3018,Z4832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4864 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5562 u93 93),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1888,Z6368,Z1888,Z1888⟩,(R Z3119 u116 116)⟩,⟨⟨(R u7 Z303 7),(R Z5006 u102 102),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1182,(R (R Z5712 u102 102) u106 106),Z1182,Z1182⟩,⟨(R u108 Z2273 108),(R (R Z6648 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3441⟩,⟨⟨(R Z543 u67 67),(R (R Z5297 u63 63) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1427,(R (R Z5801 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u121 Z2541 121),Z7140,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3708⟩,⟨⟨Z758,(R Z5455 u102 102),Z758,Z758⟩,⟨(R u65 Z1694 65),(R (R Z6094 u52 52) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z7745 u28 28),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,(R Z4571 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4895,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1984 7),Z6432,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z5035 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5734 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2302 46),(R Z6738 u28 28),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3505⟩,⟨⟨Z583,(R (R (R Z5339 u63 63) u93 93) u127 127),Z583,Z583⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5851 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2610 u116 116),(R (R Z7263 u52 52) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3786⟩,⟨⟨Z797,Z5475,Z797,Z797⟩,⟨Z1734,Z6176,Z1734,Z1734⟩,⟨(R Z2927 u116 116),(R (R Z7810 u52 52) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R Z4774 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4954,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z5614 u106 106),Z1076,Z1076⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z6496 u28 28),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,Z3335⟩,⟨⟨Z452,Z5214,Z452,Z452⟩,⟨Z1316,(R Z5753 u106 106),Z1316,Z1316⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z6867 u52 52) u116 116),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3570⟩,⟨⟨Z632,(R Z5369 u102 102),Z632,Z632⟩,⟨(R Z1574 u15 15),Z5960,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R Z2663 u116 116),(R (R Z7477 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3860⟩,⟨⟨Z873,(R (R Z5505 u63 63) u127 127),Z873,Z873⟩,⟨Z1789,Z6236,Z1789,Z1789⟩,(R u121 Z2956 121),(R Z4813 u93 93)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4974 u93 93),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1123,(R (R Z5649 u63 63) u127 127),Z1123,Z1123⟩,⟨(R u46 Z2143 46),(R (R (R Z6564 u28 28) u52 52) u116 116),(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3384⟩,⟨⟨(R Z489 u106 106),(R Z5265 u102 102),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R Z1365 u28 28),(R Z5772 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2485 108),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3620⟩,⟨⟨(R Z700 u110 110),(R (R Z5416 u63 63) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1646,(R (R Z6022 u52 52) u116 116),Z1646,Z1646⟩,⟨(R u126 Z2803 126),(R (R Z7621 u52 52) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4319⟩,⟨⟨(R u84 Z906 84),(R (R Z5538 u93 93) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1831,Z6304,Z1831,Z1831⟩,(R u57 Z3032 57),(R Z4839 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1001 84),(R Z5569 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1914,Z6380,Z1914,Z1914⟩,(R u126 Z3197 126)⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5012 u106 106),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1198,(R (R (R (R Z5716 u63 63) u102 102) u106 106) u127 127),Z1198,Z1198⟩,⟨(R u108 Z2285 108),(R (R Z6666 u52 52) u116 116),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3469⟩,⟨⟨Z551,(R (R Z5302 u63 63) u127 127),Z551,Z551⟩,⟨Z1432,(R (R Z5816 u63 63) u127 127),Z1432,Z1432⟩,⟨(R u121 Z2548 121),(R (R Z7161 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3742⟩,⟨⟨Z775,(R Z5459 u102 102),Z775,Z775⟩,⟨(R u65 Z1701 65),Z6112,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z7757 u28 28) u52 52) u116 116),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,Z4711⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4903 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,(R Z5599 u102 102),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6448,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3317⟩,⟨⟨(R u1 Z402 1),(R (R Z5041 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1250 57),(R Z5738 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2342 u110 110),(R Z6754 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3521⟩,⟨⟨Z589,Z5345,Z589,Z589⟩,⟨(R u126 Z1539 126),(R (R Z5856 u63 63) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2626,(R (R Z7290 u52 52) u116 116),Z2626,Z2626⟩,Z3805⟩,⟨⟨(R u1 Z814 1),Z5483,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6192,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u57 Z2939 57),(R (R Z7842 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,Z5622,Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z6514,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3351⟩,⟨⟨Z459,(R (R Z5225 u93 93) u106 106),Z459,Z459⟩,⟨Z1328,(R Z5758 u106 106),Z1328,Z1328⟩,⟨Z2403,Z6926,Z2403,Z2403⟩,Z3579⟩,⟨⟨Z654,(R Z5374 u106 106),Z654,Z654⟩,⟨(R u79 Z1585 79),Z5974,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2735,(R Z7512 u28 28),Z2735,Z2735⟩,Z3864⟩,⟨⟨(R Z886 u20 20),(R (R Z5510 u93 93) u102 102),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1794,Z6252,Z1794,Z1794⟩,(R u121 Z2960 121),(R Z4821 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4980 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R Z5656 u102 102),Z1127,Z1127⟩,⟨Z2189,Z6580,Z2189,Z2189⟩,Z3390⟩,⟨⟨Z497,(R Z5271 u106 106),Z497,Z497⟩,⟨Z1375,(R Z5777 u106 106),Z1375,Z1375⟩,⟨(R u108 Z2498 108),(R (R Z7020 u52 52) u116 116),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3644⟩,⟨⟨(R Z704 u110 110),(R Z5426 u93 93),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1654,Z6036,Z1654,Z1654⟩,⟨(R u126 Z2816 126),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4379 u93 93) u102 102)⟩,⟨⟨Z915,(R (R Z5542 u93 93) u106 106),Z915,Z915⟩,⟨(R u108 Z1849 108),Z6324,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u121 Z3047 121),(R (R Z4848 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1008 84),(R Z5574 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1922 u69 69) u102 102),Z6400,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z338 7),(R Z5016 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1206,(R Z5722 u102 102),Z1206,Z1206⟩,⟨(R u108 (R Z2290 u106 106) 108),(R (R Z6682 u52 52) u116 116),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,Z3489⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5312 u63 63) u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1436,Z5832,Z1436,Z1436⟩,⟨Z2560,(R (R Z7200 u52 52) u116 116),Z2560,Z2560⟩,Z3763⟩,⟨⟨(R Z782 u15 15),(R (R (R Z5463 u63 63) u102 102) u127 127),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1712,Z6128,Z1712,Z1712⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z7768 u28 28) u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4741 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4936 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R Z5604 u102 102),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z6464,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3321⟩,⟨⟨(R u65 Z421 65),(R (R Z5053 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R Z5743 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z6791 u52 52) u116 116),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3546⟩,⟨⟨Z593,(R Z5352 u102 102),Z593,Z593⟩,⟨(R u126 Z1545 126),(R (R Z5861 u63 63) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2635 u52 52),(R (R Z7381 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3829⟩,⟨⟨(R u65 Z840 65),(R (R Z5493 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u102 102) u106 106),Z6208,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4789 u106 106)⟩⟩,⟨⟨⟨Z152,Z4962,Z152,Z152⟩,⟨Z1105,(R (R Z5631 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u57 Z2099 57),Z6532,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3357⟩,⟨⟨Z469,(R Z5237 u106 106),Z469,Z469⟩,⟨Z1339,(R Z5763 u106 106),Z1339,Z1339⟩,⟨Z2428,(R Z6972 u28 28),Z2428,Z2428⟩,Z3594⟩,⟨⟨(R u46 Z665 46),(R Z5378 u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5988,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2748,Z7531,Z2748,Z2748⟩,Z3881⟩,⟨⟨(R u84 Z892 84),(R Z5515 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6268,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u121 Z2964 121),(R Z4828 u106 106)⟩⟩,⟨⟨⟨Z269,(R (R Z4990 u63 63) u127 127),Z269,Z269⟩,⟨(R u7 Z1137 7),(R Z5669 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2213 u44 44),(R (R Z6596 u52 52) u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3422⟩,⟨⟨(R Z515 u15 15),Z5277,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1390,(R (R (R Z5782 u63 63) u106 106) u127 127),Z1390,Z1390⟩,⟨(R u57 Z2509 57),(R (R Z7051 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3651⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5432 u102 102),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1658,Z6052,Z1658,Z1658⟩,⟨Z2828,(R (R Z7703 u52 52) u116 116),Z2828,Z2828⟩,Z4453⟩,⟨⟨(R Z938 u20 20),(R (R Z5548 u93 93) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1857,Z6340,Z1857,Z1857⟩,(R u121 Z3060 121),(R Z4854 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4859 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z947 84),(R Z5556 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1876,Z6356,Z1876,Z1876⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z5002 u102 102) u106 106),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1146 7),(R (R Z5709 u102 102) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2223 108),Z6632,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3430⟩,⟨⟨(R u79 Z526 79),(R (R Z5291 u63 63) u127 127),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u84 Z1422 84),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2525 57),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3696⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5444 u106 106),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u1 Z1672 1),Z6068,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2850 u63 63),(R (R (R Z7739 u28 28) u52 52) u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4547 u102 102)⟩⟩,⟨⟨⟨Z35,Z4891,Z35,Z35⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5581 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u46 Z1935 46),Z6424,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z343 7),Z5024,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1226 84),(R Z5730 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2297 46),(R (R Z6710 u52 52) u116 116),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3500⟩,⟨⟨Z580,(R (R Z5326 u63 63) u127 127),Z580,Z580⟩,⟨Z1458,(R (R Z5846 u63 63) u127 127),Z1458,Z1458⟩,⟨Z2596,(R Z7251 u28 28),Z2596,Z2596⟩,Z3782⟩,⟨⟨(R u79 Z790 79),(R Z5470 u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1726,(R (R Z6164 u52 52) u116 116),Z1726,Z1726⟩,⟨Z2924,(R (R Z7794 u52 52) u116 116),Z2924,Z2924⟩,Z4768⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4947,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R Z5611 u106 106),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨Z2052,(R (R Z6486 u52 52) u116 116),Z2052,Z2052⟩,Z3326⟩,⟨⟨Z440,(R Z5198 u106 106),Z440,Z440⟩,⟨Z1288,(R (R (R Z5749 u63 63) u102 102) u127 127),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6847 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3564⟩,⟨⟨(R Z625 u15 15),(R Z5365 u102 102),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1555,(R (R Z5871 u63 63) u127 127),Z1555,Z1555⟩,⟨(R Z2660 u116 116),(R Z7452 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3854⟩,⟨⟨Z859,Z5499,Z859,Z859⟩,⟨Z1782,(R (R Z6226 u52 52) u116 116),Z1782,Z1782⟩,(R u121 Z2953 121),(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4970 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1118,(R (R Z5642 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u121 Z2126 121),(R Z6552 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3376⟩,⟨⟨Z483,(R Z5259 u102 102),Z483,Z483⟩,⟨Z1361,(R Z5769 u106 106),Z1361,Z1361⟩,⟨Z2454,(R Z6992 u28 28),Z2454,Z2454⟩,Z3615⟩,⟨⟨Z683,(R (R Z5407 u63 63) u127 127),Z683,Z683⟩,⟨Z1638,Z6008,Z1638,Z1638⟩,⟨Z2770,(R (R (R Z7595 u28 28) u52 52) u116 116),Z2770,Z2770⟩,Z4239⟩,⟨⟨(R u84 Z903 84),(R (R Z5533 u93 93) u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1819,Z6292,Z1819,Z1819⟩,(R u57 Z3020 57),Z4833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4865 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z997 84),(R Z5563 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1893,Z6370,Z1893,Z1893⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u7 Z305 7),(R Z5009 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1191,(R (R Z5713 u102 102) u106 106),Z1191,Z1191⟩,⟨(R u108 Z2274 108),Z6652,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3443⟩,⟨⟨Z546,Z5299,Z546,Z546⟩,⟨(R u84 Z1428 84),Z5802,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2542 121),(R (R Z7143 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3713⟩,⟨⟨Z770,(R Z5456 u102 102),Z770,Z770⟩,⟨(R u65 Z1695 65),Z6100,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2874 u87 87) u103 103),(R (R (R Z7746 u28 28) u52 52) u116 116),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4897 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z5588 u106 106),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z6440,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u1 Z392 1),Z5036,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5735 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2304 46),Z6739,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3506⟩,⟨⟨(R u108 Z585 108),(R Z5342 u106 106),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5853,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2611,(R (R Z7270 u52 52) u116 116),Z2611,Z2611⟩,Z3789⟩,⟨⟨Z800,Z5476,Z800,Z800⟩,⟨Z1741,Z6180,Z1741,Z1741⟩,⟨Z2928,(R (R Z7821 u52 52) u116 116),Z2928,Z2928⟩,Z4775⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4955 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1077,Z1077⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z6500,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,Z3337⟩,⟨⟨Z453,Z5220,Z453,Z453⟩,⟨Z1317,(R Z5755 u106 106),Z1317,Z1317⟩,⟨(R u46 Z2370 46),(R (R Z6876 u52 52) u116 116),(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3572⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5370 u102 102),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R Z1577 u15 15) u63 63),Z5964,(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,⟨(R Z2664 u116 116),(R (R Z7486 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3861⟩,⟨⟨Z882,(R (R Z5507 u63 63) u127 127),Z882,Z882⟩,⟨Z1790,Z6240,Z1790,Z1790⟩,(R u121 Z2957 121),(R (R Z4815 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4975 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R (R Z5651 u63 63) u127 127),Z1124,Z1124⟩,⟨Z2145,(R Z6568 u28 28),Z2145,Z2145⟩,Z3385⟩,⟨⟨(R Z490 u106 106),(R Z5266 u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1370,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1370,Z1370⟩,⟨(R u108 Z2486 108),(R Z7000 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3632⟩,⟨⟨(R Z701 u110 110),(R Z5418 u93 93),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1649,(R (R Z6024 u52 52) u116 116),Z1649,Z1649⟩,⟨(R u126 Z2807 126),(R Z7633 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4327 u102 102)⟩,⟨⟨Z908,(R (R Z5539 u93 93) u102 102),Z908,Z908⟩,⟨Z1845,Z6308,Z1845,Z1845⟩,(R u57 Z3033 57),Z4841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4871,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z6392,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z335 7),(R Z5013 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1202,(R Z5719 u102 102),Z1202,Z1202⟩,⟨(R u108 Z2286 108),(R (R Z6668 u52 52) u116 116),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3470⟩,⟨⟨Z557,(R (R Z5306 u63 63) u127 127),Z557,Z557⟩,⟨Z1433,(R (R Z5822 u63 63) u127 127),Z1433,Z1433⟩,⟨(R u121 Z2550 121),Z7162,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3754⟩,⟨⟨Z777,(R Z5460 u102 102),Z777,Z777⟩,⟨(R u65 Z1703 65),Z6116,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2878,(R (R (R Z7761 u28 28) u52 52) u116 116),Z2878,Z2878⟩,(R Z4737 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4928,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1038,(R Z5601 u102 102),Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z6452,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3318⟩,⟨⟨(R u1 Z405 1),(R (R Z5046 u63 63) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1251 57),(R Z5740 u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2344 u110 110),(R (R Z6762 u52 52) u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3524⟩,⟨⟨(R u108 Z590 108),Z5347,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u126 Z1541 126),Z5857,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2631,(R (R Z7341 u52 52) u116 116),Z2631,Z2631⟩,Z3806⟩,⟨⟨(R u1 Z817 1),Z5485,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1761 u102 102),(R Z6196 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u57 Z2945 57),(R Z4785 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4959,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5624 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2091 57),Z6524,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3352⟩,⟨⟨Z461,(R Z5227 u93 93),Z461,Z461⟩,⟨Z1336,(R (R (R Z5760 u63 63) u106 106) u127 127),Z1336,Z1336⟩,⟨(R (R Z2425 u15 15) u63 63),Z6940,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,Z3589⟩,⟨⟨(R u46 Z656 46),(R Z5375 u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5976,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7520 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3866⟩,⟨⟨(R Z887 u20 20),(R (R Z5511 u93 93) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1799,(R Z6256 u28 28),Z1799,Z1799⟩,(R u121 Z2961 121),(R Z4823 u93 93)⟩⟩,⟨⟨⟨Z247,(R Z4981 u106 106),Z247,Z247⟩,⟨Z1128,(R Z5660 u102 102),Z1128,Z1128⟩,⟨Z2207,Z6584,Z2207,Z2207⟩,Z3412⟩,⟨⟨Z503,(R Z5274 u106 106),Z503,Z503⟩,⟨Z1377,(R (R (R Z5778 u63 63) u106 106) u127 127),Z1377,Z1377⟩,⟨(R u108 Z2499 108),(R (R Z7025 u52 52) u116 116),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3645⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5427 u93 93),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1655,Z6040,Z1655,Z1655⟩,⟨(R Z2821 u102 102),Z7652,(R Z2821 u102 102),(R Z2821 u102 102)⟩,(R (R Z4381 u93 93) u106 106)⟩,⟨⟨Z917,(R (R Z5544 u93 93) u106 106),Z917,Z917⟩,⟨Z1851,Z6328,Z1851,Z1851⟩,(R u121 Z3048 121),(R (R Z4849 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),(R Z5575 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6404,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z339 7),(R Z5017 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1207 u20 20),(R (R (R Z5724 u63 63) u102 102) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6688,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,Z3491⟩,⟨⟨Z574,(R Z5316 u102 102),Z574,Z574⟩,⟨(R u84 Z1437 84),(R (R Z5834 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7213 u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3775⟩,⟨⟨(R Z783 u15 15),(R Z5464 u106 106),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1715,Z6136,Z1715,Z1715⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7774 u52 52) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4745⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4941 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,(R Z5605 u102 102),Z1049,Z1049⟩,⟨Z2030,Z6468,Z2030,Z2030⟩,Z3322⟩,⟨⟨(R u65 Z422 65),(R (R Z5055 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z5744 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6839 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3547⟩,⟨⟨Z599,(R Z5353 u106 106),Z599,Z599⟩,⟨(R u126 Z1546 126),(R (R Z5862 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2651,(R Z7444 u28 28),Z2651,Z2651⟩,Z3830⟩,⟨⟨(R u65 Z843 65),Z5495,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6212,Z1765,Z1765⟩,(R u121 Z2949 121),Z4793⟩⟩,⟨⟨⟨Z159,Z4963,Z159,Z159⟩,⟨Z1107,Z5635,Z1107,Z1107⟩,⟨Z2105,(R Z6536 u28 28),Z2105,Z2105⟩,Z3359⟩,⟨⟨Z472,Z5238,Z472,Z472⟩,⟨Z1340,(R Z5764 u106 106),Z1340,Z1340⟩,⟨(R u79 Z2431 79),Z6973,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3609⟩,⟨⟨(R u46 Z670 46),(R Z5379 u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5992 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2757,(R (R Z7537 u52 52) u116 116),Z2757,Z2757⟩,(R Z4005 u102 102)⟩,⟨⟨(R u84 Z894 84),(R Z5517 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1815 u67 67),Z6272,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u126 (R u121 Z2992 121) 126),Z4829⟩⟩,⟨⟨⟨Z270,(R Z4991 u102 102),Z270,Z270⟩,⟨(R u7 Z1139 7),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2217 108),Z6600,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3424⟩,⟨⟨(R Z516 u15 15),Z5282,(R Z516 u15 15),(R Z516 u15 15)⟩,⟨Z1391,(R Z5783 u106 106),Z1391,Z1391⟩,⟨(R u57 Z2512 57),(R Z7072 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5433 u106 106),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1659,Z6056,Z1659,Z1659⟩,⟨Z2829,(R Z7733 u28 28),Z2829,Z2829⟩,(R (R Z4465 u63 63) u127 127)⟩,⟨⟨(R Z940 u20 20),(R (R Z5549 u93 93) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z1859 108),(R (R Z6342 u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z3069 u127 127),(R Z4855 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4862 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1879,Z6360,Z1879,Z1879⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5003 u102 102),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1148 7),(R (R Z5710 u102 102) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2224 108),Z6644,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3433⟩,⟨⟨Z529,Z5292,Z529,Z529⟩,⟨Z1423,Z5792,Z1423,Z1423⟩,⟨(R u121 Z2535 121),Z7137,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3703⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5453 u63 63) u127 127),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1689 65),Z6080,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2852,(R Z7740 u28 28),Z2852,Z2852⟩,(R Z4553 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4892,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5583 u63 63) u93 93) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1937,Z6428,Z1937,Z1937⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z344 7),Z5029,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R (R Z5731 u63 63) u102 102) u127 127),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u46 Z2299 46),(R (R Z6712 u52 52) u116 116),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3501⟩,⟨⟨(R u108 Z581 108),(R Z5327 u93 93),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1461,Z5847,Z1461,Z1461⟩,⟨(R Z2607 u116 116),(R (R (R Z7255 u28 28) u52 52) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3783⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5472 u63 63) u106 106) u127 127),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1729,Z6168,Z1729,Z1729⟩,⟨(R Z2925 u116 116),(R (R Z7796 u52 52) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4770 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4951 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1074 u69 69) u93 93),(R Z5612 u106 106),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z2055,(R (R Z6488 u52 52) u116 116),Z2055,Z2055⟩,Z3327⟩,⟨⟨Z443,(R (R Z5207 u63 63) u127 127),Z443,Z443⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5751 u63 63) u102 102) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z6854 u52 52) u116 116),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3566⟩,⟨⟨(R u79 Z626 79),(R Z5366 u102 102),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1558,(R (R Z5872 u63 63) u127 127),Z1558,Z1558⟩,⟨(R Z2661 u116 116),(R (R Z7459 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3858⟩,⟨⟨Z864,(R (R Z5502 u63 63) u127 127),Z864,Z864⟩,⟨Z1787,(R (R Z6228 u52 52) u116 116),Z1787,Z1787⟩,(R u121 Z2954 121),(R Z4802 u102 102)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4971 u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1119,(R (R Z5646 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u121 Z2128 121),(R Z6560 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3378⟩,⟨⟨Z487,(R Z5262 u102 102),Z487,Z487⟩,⟨(R Z1363 u28 28),(R Z5770 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2458 46),(R Z6993 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3616⟩,⟨⟨Z684,(R (R Z5411 u63 63) u127 127),Z684,Z684⟩,⟨Z1640,Z6012,Z1640,Z1640⟩,⟨Z2771,Z7597,Z2771,Z2771⟩,(R Z4271 u102 102)⟩,⟨⟨(R u84 Z904 84),(R (R Z5536 u93 93) u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1822,Z6296,Z1822,Z1822⟩,(R u57 Z3021 57),(R (R Z4837 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4866 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z998 84),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1895,Z6372,Z1895,Z1895⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z309 7),(R Z5010 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1196,(R (R Z5714 u102 102) u106 106),Z1196,Z1196⟩,⟨(R u108 Z2275 108),Z6656,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3445⟩,⟨⟨Z547,Z5300,Z547,Z547⟩,⟨(R u84 Z1429 84),(R (R Z5810 u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2544 121),(R (R Z7156 u52 52) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3716⟩,⟨⟨Z771,(R Z5457 u102 102),Z771,Z771⟩,⟨(R u65 Z1698 65),Z6104,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),(R Z7748 u28 28),(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,(R (R (R Z4587 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4900 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,(R (R Z5597 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u7 Z1987 7),(R (R Z6442 u52 52) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z396 1),Z5039,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1245 57),(R Z5736 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,Z6742,Z2310,Z2310⟩,Z3517⟩,⟨⟨(R u108 Z587 108),Z5343,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5854,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2612 u116 116),(R (R Z7281 u52 52) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3801⟩,⟨⟨Z803,Z5478,Z803,Z803⟩,⟨Z1754,Z6184,Z1754,Z1754⟩,⟨(R Z2929 u116 116),(R (R Z7825 u52 52) u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z4778⟩⟩,⟨⟨⟨Z87,(R Z4956 u106 106),Z87,Z87⟩,⟨Z1079,Z5619,Z1079,Z1079⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z6508,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,Z3339⟩,⟨⟨Z454,(R (R Z5221 u63 63) u127 127),Z454,Z454⟩,⟨Z1322,(R Z5756 u106 106),Z1322,Z1322⟩,⟨Z2401,(R (R Z6881 u52 52) u116 116),Z2401,Z2401⟩,Z3574⟩,⟨⟨Z652,(R (R (R Z5372 u63 63) u102 102) u127 127),Z652,Z652⟩,⟨(R (R Z1578 u15 15) u63 63),Z5968,(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨Z2665,(R Z7502 u28 28),Z2665,Z2665⟩,Z3862⟩,⟨⟨Z883,(R (R Z5508 u63 63) u127 127),Z883,Z883⟩,⟨Z1791,Z6244,Z1791,Z1791⟩,(R u121 Z2958 121),(R (R Z4816 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4976 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R (R Z5652 u63 63) u127 127),Z1125,Z1125⟩,⟨(R u46 Z2154 46),Z6572,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3386⟩,⟨⟨(R Z492 u106 106),(R (R (R Z5267 u63 63) u102 102) u127 127),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1372,(R Z5775 u106 106),Z1372,Z1372⟩,⟨(R u108 Z2487 108),Z7001,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3635⟩,⟨⟨(R Z702 u110 110),(R (R Z5420 u93 93) u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1652,Z6028,Z1652,Z1652⟩,⟨(R u126 Z2809 126),(R (R Z7641 u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4331 u106 106)⟩,⟨⟨Z909,(R (R Z5540 u93 93) u102 102),Z909,Z909⟩,⟨(R u108 Z1846 108),(R Z6312 u28 28),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z3034 57),Z4843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4872,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1004 84),(R Z5572 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R Z6394 u52 52) u116 116),(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z336 7),(R Z5014 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),(R Z5720 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2287 108),Z6672,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3471⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5309 u63 63) u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1434 84),(R (R Z5827 u63 63) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2551 121),(R (R Z7170 u52 52) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3756⟩,⟨⟨(R Z779 u15 15),(R Z5461 u102 102),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u65 Z1704 65),Z6120,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2888,(R Z7762 u28 28),Z2888,Z2888⟩,Z4739⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4929,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1041,(R Z5602 u102 102),Z1041,Z1041⟩,⟨(R u7 Z1995 7),(R Z6456 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3319⟩,⟨⟨(R u65 Z415 65),(R (R Z5050 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R Z5741 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2346 u110 110),(R Z6783 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3528⟩,⟨⟨(R u108 Z591 108),Z5348,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u126 Z1542 126),Z5858,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2632,(R Z7354 u28 28),Z2632,Z2632⟩,Z3823⟩,⟨⟨(R u1 Z823 1),(R (R Z5487 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u106 106),Z6200,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u57 Z2946 57),Z4786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4960,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5628,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2093 57),(R (R Z6526 u52 52) u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3353⟩,⟨⟨Z462,(R Z5231 u93 93),Z462,Z462⟩,⟨Z1337,(R Z5761 u106 106),Z1337,Z1337⟩,⟨(R (R Z2426 u15 15) u63 63),(R Z6949 u28 28),(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,Z3591⟩,⟨⟨Z657,(R Z5376 u106 106),Z657,Z657⟩,⟨Z1606,Z5980,Z1606,Z1606⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7522 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3868⟩,⟨⟨Z889,(R Z5512 u93 93),Z889,Z889⟩,⟨Z1805,Z6260,Z1805,Z1805⟩,(R u121 Z2962 121),(R (R (R Z4825 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨Z267,Z4984,Z267,Z267⟩,⟨(R u7 Z1132 7),(R (R (R Z5662 u63 63) u102 102) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2210 u44 44),Z6592,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3413⟩,⟨⟨Z509,(R Z5275 u106 106),Z509,Z509⟩,⟨Z1388,(R Z5780 u106 106),Z1388,Z1388⟩,⟨(R Z2504 u110 110),(R (R Z7034 u52 52) u116 116),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3647⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1656,Z6044,Z1656,Z1656⟩,⟨Z2825,(R Z7688 u28 28),Z2825,Z2825⟩,(R (R Z4383 u93 93) u106 106)⟩,⟨⟨Z932,(R (R Z5545 u93 93) u106 106),Z932,Z932⟩,⟨(R u108 Z1853 108),Z6330,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z3058 121),(R Z4850 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4882 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1013 84),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1925,Z6408,Z1925,Z1925⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z340 7),(R Z5018 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),(R Z5726 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R Z6702 u52 52) u116 116),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,Z3493⟩,⟨⟨Z575,(R Z5317 u106 106),Z575,Z575⟩,⟨(R u84 Z1438 84),(R (R Z5836 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7248 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R u79 Z785 79),(R Z5466 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1720,Z6150,Z1720,Z1720⟩,⟨Z2913,(R (R Z7780 u52 52) u116 116),Z2913,Z2913⟩,Z4746⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4942 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,(R (R (R Z5607 u63 63) u102 102) u127 127),Z1056,Z1056⟩,⟨Z2036,Z6472,Z2036,Z2036⟩,Z3323⟩,⟨⟨(R u65 Z427 65),(R (R Z5056 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R Z5745 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6840 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3548⟩,⟨⟨Z609,Z5357,Z609,Z609⟩,⟨(R Z1547 u93 93),(R (R Z5865 u63 63) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2656,(R Z7445 u28 28),Z2656,Z2656⟩,Z3833⟩,⟨⟨(R u65 Z849 65),Z5496,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,Z6214,Z1770,Z1770⟩,(R u121 Z2950 121),Z4794⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4965 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1108,(R (R Z5637 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u121 Z2121 121),(R Z6538 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3372⟩,⟨⟨Z477,Z5239,Z477,Z477⟩,⟨Z1341,(R Z5766 u106 106),Z1341,Z1341⟩,⟨(R u79 Z2434 79),(R (R Z6980 u52 52) u116 116),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3610⟩,⟨⟨Z679,(R (R (R Z5381 u63 63) u106 106) u127 127),Z679,Z679⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5996,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2761,(R (R Z7550 u52 52) u116 116),Z2761,Z2761⟩,(R Z4007 u102 102)⟩,⟨⟨Z897,(R (R (R Z5520 u63 63) u93 93) u127 127),Z897,Z897⟩,⟨(R (R Z1816 u67 67) u103 103),Z6276,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R u126 (R u121 Z2996 121) 126),Z4830⟩⟩,⟨⟨⟨Z290,Z4993,Z290,Z290⟩,⟨(R u7 Z1141 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2219 108),Z6620,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3425⟩,⟨⟨(R Z518 u15 15),(R (R Z5284 u63 63) u127 127),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1392,(R Z5784 u106 106),Z1392,Z1392⟩,⟨(R u57 Z2515 57),(R (R Z7080 u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3665⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5434,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u1 Z1663 1),Z6060,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2831,(R Z7734 u28 28),Z2831,Z2831⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R Z941 u20 20),(R (R (R (R Z5550 u63 63) u93 93) u106 106) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z1862 108),(R (R Z6344 u52 52) u116 116),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z3071,(R Z4856 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25104 ok25104)
