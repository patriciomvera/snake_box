import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s42605 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3326211) (lf 1062946279820492832) (lf 155655)) (node (lf 105014032031887) (lf 10469965852) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 129754385711116) (lf 4362592287) (lf 4362592287)) (node (lf 15101304993) (lf 8781370829800298774536) (lf 15101304993) (lf 15101304993))) (node (node (lf 1269899) (lf 3195179) (lf 130854501072956) (lf 1269899)) (node (lf 97318121824393) (lf 13422755912) (lf 97318121824393) (lf 97318121824393)) (node (lf 7822338331541218279556) (lf 1071955127537877012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846266603) (lf 7231844329804901122060) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822122132367603810436) (lf 3244381) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855301943827497320616) (lf 9371954881531346681884) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15906480325) (lf 129754184212528) (lf 15906480325) (lf 15906480325)) (node (lf 16174948529) (lf 8781370833098833657870) (lf 16174948529) (lf 16174948529))) (node (node (lf 8043618172539877081226) (lf 12482797626) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 806222407751811080) (lf 12416622745) (lf 12416622745)) (node (lf 9003002017000365523092) (lf 14764703795) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599019) (lf 107762072190996) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 108862389141536) (lf 7158066364012550996100)) (node (lf 53330676293657) (lf 11275272232) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325167) (lf 846775145766289422) (lf 17114325167) (lf 17114325167)) (node (lf 15772442787) (lf 107761266884616) (lf 15772442787) (lf 15772442787))) (node (node (lf 1216014783430770703) (lf 3522871) (lf 8117504250012521594950) (lf 1216014783430770703)) (node (lf 130304812884109) (lf 900814493675225112) (lf 130304812884109) (lf 130304812884109)) (node (lf 1646665) (lf 990876586591281178) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 8781496932788888633356) (lf 1957999) (lf 1957999))) (node (node (lf 14429708439) (lf 3211631) (lf 14429708439) (lf 14429708439)) (node (lf 4094074901) (lf 8855247895680004816936) (lf 4094074901) (lf 4094074901)) (node (lf 13893165199) (lf 135805525262396) (lf 13893165199) (lf 13893165199)) (node (lf 2007219) (lf 8117450176030667472910) (lf 2007219) (lf 2007219))) (node (node (lf 51129505521677) (lf 878297595049787416) (lf 51129505521677) (lf 51129505521677)) (node (lf 855787295844221082) (lf 882803942382665736) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123159665344712) (lf 5903588682303826657288) (lf 123159665344712) (lf 123159665344712)) (node (lf 1711436585662906428) (lf 130851816718356) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 4764917767) (lf 3293461) (lf 7305793455477668479024) (lf 4764917767)) (node (lf 1008911880453079196) (lf 105564793733166) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953575613) (lf 129751902511118) (lf 12953575613) (lf 12953575613)) (node (lf 61029808136231) (lf 130851011411976) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403094675) (lf 3260741) (lf 15839494236) (lf 10403094675)) (node (lf 4228243471) (lf 1026915283510263836) (lf 4228243471) (lf 4228243471)) (node (lf 1646789) (lf 936836691409895456) (lf 1646789) (lf 1646789)) (node (lf 140203773452495) (lf 120955675049996) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893333) (lf 3252619) (lf 10268893333) (lf 10268893333)) (node (lf 417815) (lf 1144030865128407124) (lf 417815) (lf 417815)) (node (lf 5839167571) (lf 135805525327940) (lf 5839167571) (lf 5839167571)) (node (lf 8389566565) (lf 130851414065166) (lf 8389566565) (lf 8389566565))) (node (node (lf 121508719730843) (lf 107214464286772) (lf 121508719730843) (lf 121508719730843)) (node (lf 11658630518499585720348) (lf 135805524836360) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 14698569883) (lf 7674485120582419595272) (lf 14698569883) (lf 14698569883)) (node (lf 139104127525053) (lf 7305757414586021543962) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1188972293469052934) (lf 3490079) (lf 8781641067768174051376) (lf 1188972293469052934)) (node (lf 11745435815) (lf 105565599039546) (lf 11745435815) (lf 11745435815)) (node (lf 581699) (lf 1112497969544347668) (lf 581699) (lf 581699)) (node (lf 16175112361) (lf 7305577262904345001996) (lf 16175112361) (lf 16175112361))) (node (node (lf 46732801187861) (lf 3211601) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715618958) (lf 7084387479601361141788) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925325) (lf 846775148047990832) (lf 1925325) (lf 1925325)) (node (lf 132507192107217) (lf 6936669404126758780942) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 17044376608787) (lf 3359103) (lf 17044376608787) (lf 17044376608787)) (node (lf 2023591) (lf 1135033558257041510) (lf 2023591) (lf 2023591)) (node (lf 51132995510293) (lf 1112519963132674118) (lf 51132995510293) (lf 51132995510293)) (node (lf 974935) (lf 1062937482922033172) (lf 974935) (lf 974935))) (node (node (lf 8117414157133615890572) (lf 123155503644696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139101174472885) (lf 846753703746043916) (lf 139101174472885) (lf 139101174472885)) (node (lf 12839492374438441811996) (lf 6936669400828223897608) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980517089) (lf 8117504225823265783834) (lf 16980517089) (lf 16980517089))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 8117414157129253093408) (lf 1106053)) (node (lf 855771900802187406) (lf 11544018974) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8523341883) (lf 1071933685114978316) (lf 8523341883) (lf 8523341883)) (node (lf 1843409) (lf 8117360100739585015816) (lf 1843409) (lf 1843409))) (node (node (lf 17985404941) (lf 3326251) (lf 1062958376864497732) (lf 17985404941)) (node (lf 12416589993) (lf 123159664394326) (lf 12416589993) (lf 12416589993)) (node (lf 1630279) (lf 806232304564568090) (lf 1630279) (lf 1630279)) (node (lf 139104127639781) (lf 87970325725196) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7822230220957885309060) (lf 3318163) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1080969475564863656) (lf 9371972895929856196636) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15906480269) (lf 891816085010481203) (lf 15906480269) (lf 15906480269)) (node (lf 974931) (lf 8117360104038119899150) (lf 974931) (lf 974931))) (node (node (lf 33537319477275) (lf 14228676692) (lf 33537319477275) (lf 33537319477275)) (node (lf 864792845361676440) (lf 666607519627640840) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14430134423) (lf 135805525524572) (lf 14430134423) (lf 14430134423)) (node (lf 17114816731) (lf 8117459186528457113620) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 10000375941) (lf 3244303) (lf 114359947362336) (lf 10000375941)) (node (lf 10625756967207516225564) (lf 12483657786) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738356260897) (lf 891811142040076302) (lf 35738356260897) (lf 35738356260897)) (node (lf 7852564549) (lf 8117459179931387346952) (lf 7852564549) (lf 7852564549))) (node (node (lf 927828394254614662) (lf 3195197) (lf 120959567364166) (lf 927828394254614662)) (node (lf 1062952877965025420) (lf 9371900836136794882072) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 44535120437257) (lf 16577151002) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897071) (lf 107761535320076) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 13745439023113) (lf 3375473) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916265447573) (lf 837768498280611892) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192777) (lf 891820490371940420) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056419) (lf 7674737325460087685134) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569877) (lf 107213927809064) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126004372998078618) (lf 1112497968739041288) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123159665246360) (lf 7305541231908302716936) (lf 123159665246360) (lf 123159665246360)) (node (lf 139105067180253) (lf 7674566195271317061658) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 1062957276010676272) (lf 10134560903)) (node (lf 124256760676515) (lf 131953073193006) (lf 124256760676515) (lf 124256760676515)) (node (lf 106115557171377) (lf 1112519959374577678) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007367) (lf 6493893502061884063756) (lf 15504007367) (lf 15504007367))) (node (node (lf 14161240211) (lf 3211591) (lf 14161240211) (lf 14161240211)) (node (lf 61027123585039) (lf 1144008873822109724) (lf 61027123585039) (lf 61027123585039)) (node (lf 14027399305) (lf 1112510064977739808) (lf 14027399305) (lf 14027399305)) (node (lf 9372026984762366017710) (lf 130851279847436) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 88520954912905) (lf 3449251) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515699) (lf 1135002771931463726) (lf 1515699) (lf 1515699)) (node (lf 5839151123) (lf 990900775847247923) (lf 5839151123) (lf 5839151123)) (node (lf 7852564533) (lf 7231817312605183361044) (lf 7852564533) (lf 7852564533))) (node (node (lf 103914654638221) (lf 1135023663659057236) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557187765) (lf 1112519958971924488) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332555817045) (lf 5682263782215928414216) (lf 53332555817045) (lf 53332555817045)) (node (lf 1720444884832141374) (lf 8781496940485470027802) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1188989886728962057) (lf 3277089) (lf 7305793462074738245692) (lf 1188989886728962057)) (node (lf 11745419399) (lf 12483231802) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 1112503467102568468) (lf 1728707) (lf 1728707)) (node (lf 131956832239784) (lf 1062930885315297292) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 10182981059645553156114) (lf 3391829) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 62125695688745) (lf 8855301932278463594524) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925327) (lf 882802291974373424) (lf 1925327) (lf 1925327)) (node (lf 16175194289) (lf 8117261024846317568014) (lf 16175194289) (lf 16175194289))) (node (node (lf 10404368998033204142098) (lf 3506559) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543157) (lf 98416223772692) (lf 4362543157) (lf 4362543157)) (node (lf 14295916741) (lf 1112510068198965328) (lf 14295916741) (lf 14295916741)) (node (lf 206716307161204) (lf 8117360107336654782484) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 34636831121435) (lf 139648178307096) (lf 34636831121435) (lf 34636831121435)) (node (lf 139100905971885) (lf 1112497969007476748) (lf 139100905971885) (lf 139100905971885)) (node (lf 9298167940976811344076) (lf 8117261021547782684680) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139654890127584) (lf 120956614574106) (lf 139654890127584) (lf 139654890127584))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 7305793446681575456800) (lf 1597573)) (node (lf 18144022470681) (lf 11544100904) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575611) (lf 693632411363393550) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 7231970428395444469768) (lf 6913040483) (lf 6913040483))) (node (node (lf 918828891447050372) (lf 3178801) (lf 1062963874422718532) (lf 918828891447050372)) (node (lf 19998916654) (lf 138553901154406) (lf 19998916654) (lf 19998916654)) (node (lf 98531217785703672605851654) (lf 846761396367941658) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127590573) (lf 7674638245168773726220) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838659603) (lf 3309923) (lf 5838659603) (lf 5838659603)) (node (lf 417811) (lf 1134992876326813724) (lf 417811) (lf 417811)) (node (lf 5436465167) (lf 990895284127760444) (lf 5436465167) (lf 5436465167)) (node (lf 811091) (lf 7231970431693979353102) (lf 811091) (lf 811091))) (node (node (lf 51129237069845) (lf 15302418532) (lf 51129237069845) (lf 51129237069845)) (node (lf 67624193466427) (lf 1112473779482869768) (lf 67624193466427) (lf 67624193466427)) (node (lf 14430150857) (lf 2023660) (lf 14430150857) (lf 14430150857)) (node (lf 9372081034554964132026) (lf 8117504222524730900500) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1105927) (lf 3358995) (lf 1062970469076664352) (lf 1105927)) (node (lf 106113677910173) (lf 15033794656) (lf 106113677910173) (lf 106113677910173)) (node (lf 35737953509409) (lf 990869989521514510) (lf 35737953509409) (lf 35737953509409)) (node (lf 130307497681093) (lf 8117504215927661133832) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1204243) (lf 3375425) (lf 130855172161606) (lf 1204243)) (node (lf 3288719399) (lf 9297870667660967264284) (lf 3288719399) (lf 3288719399)) (node (lf 110514274869385) (lf 792721498770374688) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438291503) (lf 8117459182130410602508) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 31338296188937) (lf 3539313) (lf 31338296188937) (lf 31338296188937)) (node (lf 9002857885867424759956) (lf 1135006073687605300) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1513271053890756686) (lf 1112503470323793988) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1859763) (lf 8781541969884674048014) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397517) (lf 116559776407636) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311931) (lf 990890333439754248) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255152219) (lf 1062926487000285192) (lf 8255152219) (lf 8255152219)) (node (lf 16980549853) (lf 7231916395095520575514) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 11208351879) (lf 3162395) (lf 108863462883376) (lf 11208351879)) (node (lf 19596607528) (lf 109963242962996) (lf 19596607528) (lf 19596607528)) (node (lf 12953559217) (lf 792714901700608020) (lf 12953559217) (lf 12953559217)) (node (lf 131407143526599) (lf 8117206980551277395980) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 29138736029715) (lf 3490121) (lf 29138736029715) (lf 29138736029715)) (node (lf 131404458762415) (lf 9297942725255005323292) (lf 131404458762415) (lf 131404458762415)) (node (lf 876623) (lf 16577200160) (lf 876623) (lf 876623)) (node (lf 9372022478413690945710) (lf 7305577264003856629774) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268876937) (lf 3187075) (lf 10268876937) (lf 10268876937)) (node (lf 2023609) (lf 8265096218100487585864) (lf 2023609) (lf 2023609)) (node (lf 14295916691) (lf 13289021510) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 1062934184387100692) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506572181645) (lf 138551552344184) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916399665325) (lf 1112473779751305228) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725987057749) (lf 7231790284410349322248) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114718399) (lf 107762474844186) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 756688309476966532) (lf 3227941) (lf 8117459208518689669180) (lf 756688309476966532)) (node (lf 1384489) (lf 125357211287616) (lf 1384489) (lf 1384489)) (node (lf 11953940565910847266882) (lf 9932529684) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 131956697792680) (lf 6936669403027247153164) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 117108525670547) (lf 3408215) (lf 117108525670547) (lf 117108525670547)) (node (lf 1369155862660497448) (lf 9298059818845317169180) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1794187) (lf 936845484885434416) (lf 1794187) (lf 1794187)) (node (lf 16175177937) (lf 6493974567954688507918) (lf 16175177937) (lf 16175177937))) (node (node (lf 87421711769747) (lf 13087522846) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543145) (lf 108863664611398) (lf 4362543145) (lf 4362543145)) (node (lf 14832804037) (lf 129756331376691) (lf 14832804037) (lf 14832804037)) (node (lf 8523849851) (lf 7305757411287486660628) (lf 8523849851) (lf 8523849851))) (node (node (lf 10551816850933027127318) (lf 98966515908636) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 9298023808194401697964) (lf 1112503466565697548) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9298154428528259072156) (lf 6493974564656153624584) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139654084690112) (lf 130852219371546) (lf 139654084690112) (lf 139654084690112))))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 1062957274936934432) (lf 1597575)) (node (lf 53330676293663) (lf 105564391079976) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325103) (lf 1112477078420455438) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 1062952875279745032) (lf 15504023779) (lf 15504023779))) (node (node (lf 25840603750407) (lf 3359031) (lf 8781641078763290329156) (lf 25840603750407)) (node (lf 163834346553390) (lf 8264843990133075312664) (lf 163834346553390) (lf 163834346553390)) (node (lf 7896134315035445444742) (lf 891811142845382682) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855504637150434525356) (lf 8781442889593360089100) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429659287) (lf 3424615) (lf 14429659287) (lf 14429659287)) (node (lf 1466515) (lf 810742502201393192) (lf 1466515) (lf 1466515)) (node (lf 14027448519) (lf 12617441340) (lf 14027448519) (lf 14027448519)) (node (lf 2023669) (lf 1062952875682398222) (lf 2023669) (lf 2023669))) (node (node (lf 18143888187405) (lf 16913031292) (lf 18143888187405) (lf 18143888187405)) (node (lf 8254873627) (lf 806241099449761800) (lf 8254873627) (lf 8254873627)) (node (lf 15101239497) (lf 16577839214) (lf 15101239497) (lf 15101239497)) (node (lf 1711436586065756252) (lf 120956211920916) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 4764803079) (lf 3178773) (lf 1071986464424575008) (lf 4764803079)) (node (lf 123708011454617) (lf 16912842876) (lf 123708011454617) (lf 123708011454617)) (node (lf 11806208975238779502624) (lf 9530433550) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 134706081079493) (lf 120955406614536) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1812127763) (lf 3547567) (lf 8781641085360360095824) (lf 1812127763)) (node (lf 26941189316623) (lf 810742501396086812) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512009) (lf 891800691847618592) (lf 13490512009) (lf 13490512009)) (node (lf 110621361578709332567638062) (lf 8117504218126684389388) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10330428900450345598984) (lf 3473779) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516153) (lf 1135009372222488634) (lf 516153) (lf 516153)) (node (lf 1080978823360118984) (lf 13154803780) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8389599349) (lf 120955809267726) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914386186389) (lf 139651064365182) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221977629) (lf 12013600776) (lf 35738221977629) (lf 35738221977629)) (node (lf 12765696388745191374874) (lf 5903597689503081414664) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16980353213) (lf 96767358402586) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 7305658333200028598407) (lf 3293467) (lf 1062963873080541232) (lf 7305658333200028598407)) (node (lf 3154452519) (lf 126455917625396) (lf 3154452519) (lf 3154452519)) (node (lf 12953526433) (lf 846758101792555028) (lf 12953526433) (lf 12953526433)) (node (lf 15504023753) (lf 5682263784414951669772) (lf 15504023753) (lf 15504023753))) (node (node (lf 46732801122323) (lf 3260747) (lf 46732801122323) (lf 46732801122323)) (node (lf 855780697969049742) (lf 8264952078723155656732) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1486246157188972610) (lf 135805525032992) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 202317723713584) (lf 1062930885449515022) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12416458905) (lf 3391869) (lf 12416458905) (lf 12416458905)) (node (lf 1564839) (lf 9298239993616737894484) (lf 1564839) (lf 1564839)) (node (lf 1744981) (lf 129755660607558) (lf 1744981) (lf 1744981)) (node (lf 1135041811574325428) (lf 7305631310497920057364) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 8117288054694580748428) (lf 95667712540696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021037) (lf 1112477078286237708) (lf 139100906021037) (lf 139100906021037)) (node (lf 12839492374438441861204) (lf 1062930885046861832) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114833089) (lf 8117459189826991996954) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 900812294652502150) (lf 3457321) (lf 120958896275516) (lf 900812294652502150)) (node (lf 3825606697) (lf 123158724870216) (lf 3825606697) (lf 3825606697)) (node (lf 125908377247941) (lf 129754385776660) (lf 125908377247941) (lf 125908377247941)) (node (lf 876643) (lf 1062934183850229772) (lf 876643) (lf 876643))) (node (node (lf 117110136316053) (lf 3539287) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783085) (lf 9298122869240100470812) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832771277) (lf 12013928496) (lf 14832771277) (lf 14832771277)) (node (lf 132507057660081) (lf 7674566188674247294990) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6862900449933387776138) (lf 11678081070) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639529) (lf 135805658841139) (lf 8120639529) (lf 8120639529)) (node (lf 14295802005) (lf 1071971067906097203) (lf 14295802005) (lf 14295802005)) (node (lf 8255266875) (lf 8781496937186935144468) (lf 8255266875) (lf 8255266875))) (node (node (lf 105014166282395) (lf 116558702215196) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808193998979228) (lf 12013633548) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 193520556802080) (lf 7674566185375712411656) (lf 193520556802080) (lf 193520556802080)) (node (lf 3227907) (lf 7305703374689027883040) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 548871) (lf 3514795) (lf 8781442900588476366880) (lf 548871)) (node (lf 7010483411371519295630) (lf 138548935098396) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523358271) (lf 129751768293388) (lf 8523358271) (lf 8523358271)) (node (lf 15101305041) (lf 7231916385199915925512) (lf 15101305041) (lf 15101305041))) (node (node (lf 1155085) (lf 3244331) (lf 1071986466303623228) (lf 1155085)) (node (lf 11879653543) (lf 139651399532616) (lf 11879653543) (lf 11879653543)) (node (lf 8412634141899923931268) (lf 1071938083161489428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943843) (lf 7305631306099873546252) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822230220957885309074) (lf 3277149) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1080961229026328744) (lf 8855464061865049227292) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 13758931085) (lf 135805525164080) (lf 13758931085) (lf 13758931085)) (node (lf 1007733) (lf 7231916388498450808846) (lf 1007733) (lf 1007733))) (node (node (lf 1286173) (lf 13087752250) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 1112467182413004808) (lf 12953526441) (lf 12953526441)) (node (lf 1761367) (lf 14765416540) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 1062957274131628052) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 9463472261) (lf 3326221) (lf 1062958374448578592) (lf 9463472261)) (node (lf 10625612834976808796184) (lf 138549740404776) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325151) (lf 882803942785318926) (lf 17114325151) (lf 17114325151)) (node (lf 8634112179769926238370) (lf 1062957273326321672) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 96217938911367) (lf 3359035) (lf 114362497499206) (lf 96217938911367)) (node (lf 103365905588364) (lf 6862999526919656341528) (lf 103365905588364) (lf 103365905588364)) (node (lf 44535120453701) (lf 990890334647713818) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856929895) (lf 7305793435686459179020) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14429642887) (lf 3285391) (lf 14429642887) (lf 14429642887)) (node (lf 7852236853) (lf 9298113868637915480104) (lf 7852236853) (lf 7852236853)) (node (lf 16040714383) (lf 1071960072789655603) (lf 16040714383) (lf 16040714383)) (node (lf 2056439) (lf 107761669537806) (lf 2056439) (lf 2056439))) (node (node (lf 51131384602653) (lf 878300893853155356) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126004373065261234) (lf 1112496869227397128) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1008923978503880856) (lf 6493884492663606050824) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980599021) (lf 1071986463619268628) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4765048839) (lf 3326229) (lf 7674728336952530599984) (lf 4765048839)) (node (lf 1008911880453079192) (lf 109962840309806) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691323553) (lf 135805524885518) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400242012121219110) (lf 1071986462813962248) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14161191059) (lf 3293509) (lf 130856648556636) (lf 14161191059)) (node (lf 7449600047) (lf 1035922482765021212) (lf 7449600047) (lf 7449600047)) (node (lf 13490495625) (lf 1112503467907874848) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452463) (lf 1062970467734487052) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88520954929289) (lf 3375481) (lf 88520954929289) (lf 88520954929289)) (node (lf 516135) (lf 126455380901990) (lf 516135) (lf 516135)) (node (lf 6107603027) (lf 936857579513495603) (lf 6107603027) (lf 6107603027)) (node (lf 8389566549) (lf 1071986463216615438) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521223348365) (lf 878307492936286266) (lf 88521223348365) (lf 88521223348365)) (node (lf 11658900736126696767516) (lf 1071931485487259656) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16846119067) (lf 8117206978352254140424) (lf 16846119067) (lf 16846119067)) (node (lf 9335178535360133824700) (lf 8117414153830718210074) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1188989885655097350) (lf 3178785) (lf 15839133744) (lf 1188989885655097350)) (node (lf 11342766215) (lf 109963645616186) (lf 11342766215) (lf 11342766215)) (node (lf 811075) (lf 936830091722645524) (lf 811075) (lf 811075)) (node (lf 15369576617) (lf 7674512144379207122956) (lf 15369576617) (lf 15369576617))) (node (node (lf 10182836931263069331474) (lf 3244369) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1071961176664227982) (lf 8264979100320919928860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679499) (lf 846773494955343920) (lf 1679499) (lf 1679499)) (node (lf 132507192107185) (lf 7231817309306648477710) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50029859659795) (lf 3383707) (lf 50029859659795) (lf 50029859659795)) (node (lf 2023575) (lf 1135039055815180400) (lf 2023575) (lf 2023575)) (node (lf 64327135043605) (lf 990906273405468723) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089207) (lf 8781370836397368541204) (lf 2089207) (lf 2089207))) (node (node (lf 1302559) (lf 131951596797976) (lf 1302559) (lf 1302559)) (node (lf 106115557073053) (lf 882803942651101196) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103322218709) (lf 7231817306008113594376) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980517057) (lf 114359544709146) (lf 16980517057) (lf 16980517057))))) (node (node (node (node (lf 1138821) (lf 3424519) (lf 103364830920736) (lf 1138821)) (node (lf 855771900802154638) (lf 95668115193886) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228243487) (lf 666610813599121422) (lf 4228243487) (lf 4228243487)) (node (lf 15101206689) (lf 96766150443016) (lf 15101206689) (lf 15101206689))) (node (node (lf 17985404941) (lf 3408175) (lf 8781541999571487998020) (lf 17985404941)) (node (lf 11879653513) (lf 126458870415456) (lf 11879653513) (lf 11879653513)) (node (lf 56630687899719) (lf 792718200235491354) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307900350637) (lf 1062937482385162252) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1677910035) (lf 3440993) (lf 1677910035) (lf 1677910035)) (node (lf 1466419) (lf 1080949680529866780) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 891816092325429308) (lf 1695823) (lf 1695823)) (node (lf 1007715) (lf 96766553096206) (lf 1007715) (lf 1007715))) (node (node (lf 51129505521691) (lf 14362894422) (lf 51129505521691) (lf 51129505521691)) (node (lf 1531963) (lf 1112470480947937288) (lf 1531963) (lf 1531963)) (node (lf 14430036119) (lf 1071977664975962163) (lf 14430036119) (lf 14430036119)) (node (lf 17114816699) (lf 108861583835156) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221601413) (lf 3260687) (lf 1062963872006799392) (lf 13221601413)) (node (lf 10625756967207516225560) (lf 12886310976) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738356162593) (lf 1112497969141694478) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603345245797105732) (lf 108860778528776) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 927837190347636870) (lf 3277117) (lf 1062970471626801222) (lf 927837190347636870)) (node (lf 129754989961356) (lf 774706007795548188) (lf 129754989961356) (lf 129754989961356)) (node (lf 1477220814650114056) (lf 129754385825818) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 69826572574767) (lf 1062957273594757132) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 18143619768329) (lf 3441009) (lf 18143619768329) (lf 18143619768329)) (node (lf 134702859460757) (lf 864790096044884020) (lf 134702859460757) (lf 134702859460757)) (node (lf 12396716473473078771784) (lf 891820486345408580) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056403) (lf 8117459183229922230286) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569869) (lf 95669055479854) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 936847137911209992) (lf 1548349) (lf 1548349)) (node (lf 123159531028632) (lf 7674476113383164837896) (lf 123159531028632) (lf 123159531028632)) (node (lf 139105067180221) (lf 8117288053041151606810) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11208302727) (lf 3473689) (lf 8781532981377116962864) (lf 11208302727)) (node (lf 6778429481) (lf 138550143057966) (lf 6778429481) (lf 6778429481)) (node (lf 106115557171361) (lf 693635709898276884) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911047) (lf 6936615359831718608908) (lf 16040911047) (lf 16040911047))) (node (node (lf 7748434236364146507923) (lf 3227975) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91277957943850287122137102) (lf 6641611578635998052380) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027399305) (lf 10737836064) (lf 14027399305) (lf 14027399305)) (node (lf 8855513644349823500462) (lf 1071986463082397708) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 101715631349909) (lf 3473785) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564857) (lf 8855392020763685584954) (lf 1564857) (lf 1564857)) (node (lf 6107586579) (lf 990900781685899334) (lf 6107586579) (lf 6107586579)) (node (lf 112434676557187076642734132) (lf 7674539170375017906196) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 121506840682637) (lf 1135023667417153620) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557187757) (lf 806222408020246540) (lf 106115557187757) (lf 106115557187757)) (node (lf 68725987057755) (lf 5903624711100845686792) (lf 68725987057755) (lf 68725987057755)) (node (lf 1720444884563640382) (lf 7305793443383040573466) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 92919001325703) (lf 3326241) (lf 8117450201319434911804) (lf 92919001325703)) (node (lf 15503581351) (lf 138550948364346) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 990873288056397844) (lf 1859779) (lf 1859779)) (node (lf 1080990369708572840) (lf 8781316788803793485836) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10182981059645553180693) (lf 3424597) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 62126769446959) (lf 9298023790048298139676) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794243) (lf 891809487940640816) (lf 1794243) (lf 1794243)) (node (lf 16175194321) (lf 84671925010446) (lf 16175194321) (lf 16175194321))) (node (node (lf 10404369013426501156891) (lf 13087473688) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825639465) (lf 135800021213210) (lf 3825639465) (lf 3825639465)) (node (lf 14295916693) (lf 13959299123) (lf 14295916693) (lf 14295916693)) (node (lf 1693419988264583224) (lf 96766955749396) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 18144022421519) (lf 92369446043676) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100905971869) (lf 936825693676134412) (lf 139100905971869) (lf 139100905971869)) (node (lf 8265136760400524181660) (lf 84671522357256) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139654890127552) (lf 1062970468674011162) (lf 139654890127552) (lf 139654890127552))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 7674728328156437577760) (lf 1138823)) (node (lf 53328528793629) (lf 95668786282536) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575599) (lf 806229005224329230) (lf 12953575599) (lf 12953575599)) (node (lf 7181475939) (lf 7305757404690416893960) (lf 7181475939) (lf 7181475939))) (node (node (lf 918828892453707914) (lf 3211569) (lf 8781587035567761784900) (lf 918828892453707914)) (node (lf 19999309870) (lf 16107110512) (lf 19999309870) (lf 19999309870)) (node (lf 98531217821732469624815622) (lf 882803943590625306) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497500845) (lf 8117360102938608271372) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838725143) (lf 3457381) (lf 5838725143) (lf 5838725143)) (node (lf 1482931) (lf 9372080982320913285148) (lf 1482931) (lf 1482931)) (node (lf 7449731143) (lf 1112510066856788028) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 7305757407988951777294) (lf 811059) (lf 811059))) (node (node (lf 33537051025421) (lf 15436636262) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124059) (lf 806232303356608520) (lf 4094124059) (lf 4094124059)) (node (lf 14430150809) (lf 15972810803) (lf 14430150809) (lf 14430150809)) (node (lf 2072701) (lf 114359142055956) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3391763) (lf 8781641058972081029152) (lf 1006706695)) (node (lf 123705863954589) (lf 15302230116) (lf 123705863954589) (lf 123705863954589)) (node (lf 96716463925156082222497824) (lf 990890333842407438) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443613413) (lf 114358336749576) (lf 16443613413) (lf 16443613413))) (node (node (lf 1543675923) (lf 3408193) (lf 1071986466974711878) (lf 1543675923)) (node (lf 4228259887) (lf 8264898035527627112476) (lf 4228259887) (lf 4228259887)) (node (lf 14027399367) (lf 846764694902824992) (lf 14027399367) (lf 14027399367)) (node (lf 69826438094895) (lf 108861046964236) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10330320810210796666888) (lf 3359091) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1098979476296319124) (lf 1144013272942362676) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1513271053890756680) (lf 990899682174271556) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1728691) (lf 8117504219226196017166) (lf 1728691) (lf 1728691))) (node (node (lf 103914654638235) (lf 125357413204068) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504349) (lf 990866692798906376) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241869851) (lf 8781280757807751200776) (lf 6241869851) (lf 6241869851)) (node (lf 16980549821) (lf 7305703371390492999706) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13355835527) (lf 3195163) (lf 1062958375522320432) (lf 13355835527)) (node (lf 160535408967720) (lf 116560312827956) (lf 160535408967720) (lf 160535408967720)) (node (lf 12953559201) (lf 806241100255068180) (lf 12953559201) (lf 12953559201)) (node (lf 131407143297191) (lf 78074720927756) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46730922074131) (lf 3162443) (lf 46730922074131) (lf 46730922074131)) (node (lf 131403519221903) (lf 6862999529118679597084) (lf 131403519221903) (lf 131403519221903)) (node (lf 745539) (lf 129753109913632) (lf 745539) (lf 745539)) (node (lf 1974385) (lf 7674512145478718750734) (lf 1974385) (lf 1974385))) (node (node (lf 12416393365) (lf 3219847) (lf 12416393365) (lf 12416393365)) (node (lf 1564851) (lf 9298113886230101524552) (lf 1564851) (lf 1564851)) (node (lf 14698602707) (lf 13288529990) (lf 14698602707) (lf 14698602707)) (node (lf 16443547861) (lf 6493974571253223391252) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719730837) (lf 85772107743256) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916399665309) (lf 720652909616037900) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332555767837) (lf 7674512142180183867400) (lf 53332555767837) (lf 53332555767837)) (node (lf 1148555360443678910) (lf 1062957274534281242) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 900803497552822404) (lf 3260709) (lf 108864268189756) (lf 900803497552822404)) (node (lf 3288670247) (lf 131954281152576) (lf 3288670247) (lf 3288670247)) (node (lf 1459212463588810818) (lf 12013699092) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1925227) (lf 7674539165976971395084) (lf 1925227) (lf 1925227))) (node (node (lf 99516339658901) (lf 3424599) (lf 99516339658901) (lf 99516339658901)) (node (lf 1369155863667154990) (lf 8265096193911231774748) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1925259) (lf 990888681219186736) (lf 1925259) (lf 1925259)) (node (lf 16175177905) (lf 6936696425724523053070) (lf 16175177905) (lf 16175177905))) (node (node (lf 102815008792731) (lf 13087604776) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 135804450734131) (lf 4362543129) (lf 4362543129)) (node (lf 16443482325) (lf 129756332187728) (lf 16443482325) (lf 16443482325)) (node (lf 8389615723) (lf 8117414150532183326740) (lf 8389615723) (lf 8389615723))) (node (node (lf 10551816850382935736334) (lf 102265050841116) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9298023808194401697948) (lf 990890333708189708) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9298167940976408625308) (lf 6936696422425988169736) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 138554573062336) (lf 1071986464021921818) (lf 138554573062336) (lf 138554573062336))))) (node (node (node (node (lf 1204363) (lf 3195149) (lf 8781532972581023940640) (lf 1204363)) (node (lf 35736342732825) (lf 109962437656616) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325087) (lf 792711603165724686) (lf 12819325087) (lf 12819325087)) (node (lf 15772459235) (lf 8781496930589865377800) (lf 15772459235) (lf 15772459235))) (node (node (lf 1215997190170861574) (lf 3408183) (lf 15839297604) (lf 1215997190170861574)) (node (lf 103915728511117) (lf 6641584554839210524696) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486430125394151096454) (lf 936833390257528858) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9298240007368015970476) (lf 7305757406889440149516) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671546515) (lf 3457383) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 954857690277511208) (lf 1482805) (lf 1482805)) (node (lf 16040730831) (lf 16577429564) (lf 16040730831) (lf 16040730831)) (node (lf 2056437) (lf 8781496933888400261134) (lf 2056437) (lf 2056437))) (node (node (lf 33537319477269) (lf 17047249022) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 1112485874110955528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101239449) (lf 5239505895649074839560) (lf 15101239449) (lf 15101239449)) (node (lf 1711436586065756220) (lf 1062970468271357972) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1543626759) (lf 3195157) (lf 8117414165925346115632) (lf 1543626759)) (node (lf 864779649745649816) (lf 17047060606) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11806208975238511067168) (lf 16577052686) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1099008066820260036) (lf 1062970467466051592) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 5570256915) (lf 3178821) (lf 15839395920) (lf 5570256915)) (node (lf 61026184060943) (lf 837764099160358940) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399365) (lf 891811143248035872) (lf 14027399365) (lf 14027399365)) (node (lf 110621361574202983892762670) (lf 114358605185036) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10330428900450345582600) (lf 3506547) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 466967) (lf 900825490133680192) (lf 466967) (lf 466967)) (node (lf 1080987069898670284) (lf 13154312260) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121131109) (lf 1062970467868704782) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506572230805) (lf 900815592314437678) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311925) (lf 9127780360) (lf 68723839311925) (lf 68723839311925)) (node (lf 14832853203) (lf 6493893499862860808200) (lf 14832853203) (lf 14832853203)) (node (lf 139104664527069) (lf 1062946279417839642) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1122313) (lf 3326235) (lf 8781587024572645507120) (lf 1122313)) (node (lf 6912548903) (lf 131953475846196) (lf 6912548903) (lf 6912548903)) (node (lf 12953460897) (lf 882803943187972116) (lf 12953460897) (lf 12953460897)) (node (lf 15504023721) (lf 5903624713299868942348) (lf 15504023721) (lf 15504023721))) (node (node (lf 29139004497941) (lf 3293515) (lf 29139004497941) (lf 29139004497941)) (node (lf 1071961176731410598) (lf 8855247889082935050268) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695949) (lf 1071944679626792992) (lf 1695949) (lf 1695949)) (node (lf 202317723467824) (lf 8781316789903305113614) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 12416393353) (lf 3416479) (lf 12416393353) (lf 12416393353)) (node (lf 1564823) (lf 9372026969911710318676) (lf 1564823) (lf 1564823)) (node (lf 51132995625029) (lf 135805525344326) (lf 51132995625029) (lf 51132995625029)) (node (lf 991351) (lf 7674566191972782178324) (lf 991351) (lf 991351))) (node (node (lf 8117414157133615939732) (lf 102264782405656) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100906021021) (lf 806241099718197260) (lf 139100906021021) (lf 139100906021021)) (node (lf 12839366271999406669852) (lf 8781316786604770230280) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114734817) (lf 108861986488346) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 900812294652502148) (lf 3506473) (lf 1062970470955712572) (lf 900812294652502148)) (node (lf 3288670217) (lf 125357748158536) (lf 3288670217) (lf 3288670217)) (node (lf 125907840311429) (lf 129752305164308) (lf 125907840311429) (lf 125907840311429)) (node (lf 1007723) (lf 8781343810401557757964) (lf 1007723) (lf 1007723))) (node (node (lf 99516339626117) (lf 3490139) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030849709) (lf 8412724189696705167388) (lf 132503030849709) (lf 132503030849709)) (node (lf 15906513101) (lf 16577331248) (lf 15906513101) (lf 15906513101)) (node (lf 1974481) (lf 8117288046444081840142) (lf 1974481) (lf 1974481))) (node (node (lf 8043492070650799079562) (lf 13087653934) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639513) (lf 806221308240166920) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206597) (lf 1071971072536854608) (lf 134705007206597) (lf 134705007206597)) (node (lf 8255135803) (lf 7305793440084505690132) (lf 8255135803) (lf 8255135803))) (node (node (lf 88521357582479) (lf 123155772080156) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564735) (lf 9396215820) (lf 1564735) (lf 1564735)) (node (lf 193520556703776) (lf 8117288043145546956808) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260675) (lf 7674638256163890004000) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 548883) (lf 3547567) (lf 7231970441589584003104) (lf 548883)) (node (lf 720663361889681550) (lf 139648446742556) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4228341807) (lf 1071933684510515212) (lf 4228341807) (lf 4228341807)) (node (lf 123709890896033) (lf 7305703361494888349704) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 17985404941) (lf 3260715) (lf 7674737355146901635140) (lf 17985404941)) (node (lf 11342766217) (lf 123159530176596) (lf 11342766217) (lf 11342766217)) (node (lf 8412670170696942895236) (lf 1112519959777230868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846282987) (lf 7674566187574735667212) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230218758660702340) (lf 3293533) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1080969475564880044) (lf 1026906485001322524) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15906611405) (lf 1071955129416925232) (lf 15906611405) (lf 15906611405)) (node (lf 958547) (lf 7305703364793423233038) (lf 958547) (lf 958547))) (node (node (lf 18143888236565) (lf 13087801408) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526425) (lf 666607515064238088) (lf 12953526425) (lf 12953526425)) (node (lf 1540295949585891350) (lf 129757137494108) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16980598971) (lf 8781532965983954173972) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 8781541979780278698016) (lf 10000343173)) (node (lf 10625756950164884652056) (lf 11678351406) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1581121) (lf 1112496869630050318) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 8781532959386884407304) (lf 1876069) (lf 1876069))) (node (node (lf 113811198828687) (lf 3391803) (lf 1062963874556936262) (lf 113811198828687)) (node (lf 129754989985965) (lf 8486457120597125791768) (lf 129754989985965) (lf 129754989985965)) (node (lf 40136939708425) (lf 10335182874) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929839) (lf 7674728317161321299980) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7895918115861830975622) (lf 3309935) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7852171285) (lf 810743601981456430) (lf 7852171285) (lf 7852171285)) (node (lf 1071971074416623758) (lf 1071960077420576828) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023651) (lf 1062957273728974862) (lf 2023651) (lf 2023651))) (node (node (lf 33537050976269) (lf 954870333855924252) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 891787497708085256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123159665344664) (lf 6936606350433440595976) (lf 123159665344664) (lf 123159665344664)) (node (lf 16980599005) (lf 6936696432321592819738) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 79187223900077411688054791) (lf 3375385) (lf 8117450194722365145136) (lf 79187223900077411688054791)) (node (lf 1008911880453062808) (lf 123156980039726) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953575601) (lf 1071955127135223822) (lf 12953575601) (lf 12953575601)) (node (lf 13208400238163494748198) (lf 5460875833932270125068) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 10403111059) (lf 3342661) (lf 1071986468451106908) (lf 10403111059)) (node (lf 7449468943) (lf 94568469954588) (lf 7449468943) (lf 7449468943)) (node (lf 13490495625) (lf 990879885126164512) (lf 13490495625) (lf 13490495625)) (node (lf 140203773255855) (lf 8781641047976964751372) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10805780631) (lf 3408249) (lf 10805780631) (lf 10805780631)) (node (lf 974871) (lf 1144046258291196016) (lf 974871) (lf 974871)) (node (lf 5704933395) (lf 936857582130823238) (lf 5704933395) (lf 5704933395)) (node (lf 8389566517) (lf 5903651739295679725588) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914654638229) (lf 1135014320964337722) (lf 103914654638229) (lf 103914654638229)) (node (lf 11658900734477227950108) (lf 1071955126732570632) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1126020867820241050) (lf 78074452492296) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2089087) (lf 103364428267546) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1188989886728839174) (lf 3211553) (lf 130853695766576) (lf 1188989886728839174)) (node (lf 15503532199) (lf 123157785346106) (lf 15503532199) (lf 15503532199)) (node (lf 1614019) (lf 936847138716516372) (lf 1614019) (lf 1614019)) (node (lf 16174882985) (lf 8117234002149041668108) (lf 16174882985) (lf 16174882985))) (node (node (lf 10182981046451145187346) (lf 3293521) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1450033) (lf 8855274910680699322396) (lf 1450033) (lf 1450033)) (node (lf 1695939) (lf 1112492473865175088) (lf 1695939) (lf 1695939)) (node (lf 1974511) (lf 7305604285601620901902) (lf 1974511) (lf 1974511))) (node (node (lf 50031738707987) (lf 3408255) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361316282518) (lf 9372081028500401651824) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12544308438262509879316) (lf 990906279244038224) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023655) (lf 7231916391796985692180) (lf 2023655) (lf 2023655))) (node (node (lf 18144022454295) (lf 10201530392) (lf 18144022454295) (lf 18144022454295)) (node (lf 139101174472877) (lf 1112496869495832588) (lf 139101174472877) (lf 139101174472877)) (node (lf 139103322218653) (lf 7305604282303086018568) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980385985) (lf 1062963871604146202) (lf 16980385985) (lf 16980385985))))) (node (node (node (node (lf 1204357) (lf 3490055) (lf 1062952876890357792) (lf 1204357)) (node (lf 855771350710796430) (lf 102265185058846) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 806225706689396750) (lf 8523341871) (lf 8523341871)) (node (lf 1843361) (lf 1062946278209880072) (lf 1843361) (lf 1843361))) (node (node (lf 774704907278172292) (lf 3440943) (lf 8117504248913009967172) (lf 774704907278172292)) (node (lf 12416524425) (lf 15033368672) (lf 12416524425) (lf 12416524425)) (node (lf 98531217821735768226848834) (lf 806241100657721370) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104396091621) (lf 8781370831999322030092) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080579607) (lf 3490145) (lf 2080579607) (lf 2080579607)) (node (lf 434227) (lf 9298239962830412316700) (lf 434227) (lf 434227)) (node (lf 5436465223) (lf 936852081955274803) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 1062946278612533262) (lf 1007699) (lf 1007699))) (node (node (lf 15944730714125) (lf 15033524320) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228358203) (lf 693629112828510216) (lf 4228358203) (lf 4228358203)) (node (lf 1108003719927611542) (lf 1071977669606621276) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846250171) (lf 1062958373643272212) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221666949) (lf 3293455) (lf 8781587015776552484896) (lf 13221666949)) (node (lf 10625756967207516209176) (lf 13423181896) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222010401) (lf 936826793187762190) (lf 35738222010401) (lf 35738222010401)) (node (lf 15906676963) (lf 1062958372837965832) (lf 15906676963) (lf 15906676963))) (node (node (lf 927837191354310794) (lf 3309885) (lf 8781641079862801956934) (lf 927837191354310794)) (node (lf 1062952877965025420) (lf 6641539521041959993372) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13490512069) (lf 1071941381091909658) (lf 13490512069) (lf 13490512069)) (node (lf 62129856700463) (lf 8781532961585907662860) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 18143619751945) (lf 3457393) (lf 18143619751945) (lf 18143619751945)) (node (lf 846777897163571348) (lf 1080962878159061044) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1513262256791076936) (lf 1112497972765573188) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056371) (lf 108861181181966) (lf 2056371) (lf 2056371))) (node (node (lf 85837127663781805736280084) (lf 107214464712756) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026805) (lf 1112503466297262088) (lf 35738222026805) (lf 35738222026805)) (node (lf 1794139) (lf 8117197971152999383048) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 87971265249306) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13355786375) (lf 3490073) (lf 7674737344151785357360) (lf 13355786375)) (node (lf 19596214312) (lf 102266661453876) (lf 19596214312) (lf 19596214312)) (node (lf 12953559225) (lf 806229005626982420) (lf 12953559225) (lf 12953559225)) (node (lf 16040911015) (lf 7305550241306580729868) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 3293511) (lf 1220629) (lf 1220629)) (node (lf 97318524477583) (lf 7822203199355556839452) (lf 97318524477583) (lf 97318524477583)) (node (lf 1646729) (lf 12013797408) (lf 1646729) (lf 1646729)) (node (lf 9372026984762365821102) (lf 5903624714399380570126) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805780629) (lf 3506553) (lf 10805780629) (lf 10805780629)) (node (lf 1515687) (lf 9298113878533520130106) (lf 1515687) (lf 1515687)) (node (lf 14430150867) (lf 1112510067527876678) (lf 14430150867) (lf 14430150867)) (node (lf 16980549861) (lf 8117261028144852451348) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719763613) (lf 125357412778084) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187741) (lf 806225706555179020) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555816989) (lf 6493920521460625080328) (lf 53332555816989) (lf 53332555816989)) (node (lf 17114816751) (lf 7674728324857902694426) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 110512261111943) (lf 3178789) (lf 107764756545596) (lf 110512261111943)) (node (lf 15503515783) (lf 109964048269376) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 990890334245060628) (lf 1613893) (lf 1613893)) (node (lf 126459139653800) (lf 5903651734897633214476) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 99516071190675) (lf 3490133) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446953) (lf 7822320292945868685340) (lf 62126769446953) (lf 62126769446953)) (node (lf 1925315) (lf 891811144321777712) (lf 1925315) (lf 1925315)) (node (lf 16175194289) (lf 1062934183984447502) (lf 16175194289) (lf 16175194289))) (node (node (lf 10404369013426366930962) (lf 13087506460) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 3825639449) (lf 98416626425882) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 13960110160) (lf 121510330785989) (lf 121510330785989)) (node (lf 206716307161144) (lf 1062946279015186452) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 34636831121423) (lf 11544002588) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100905906333) (lf 936847138179645452) (lf 139100905906333) (lf 139100905906333)) (node (lf 9298167940976811344028) (lf 1062934183581794312) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139654889996480) (lf 8781641055673546145818) (lf 139654889996480) (lf 139654889996480))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 8117450185926272122912) (lf 1204359)) (node (lf 35736342749209) (lf 98967321215016) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 720654009127665678) (lf 12953575583) (lf 12953575583)) (node (lf 7181492323) (lf 8117414143935113560072) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046286980775231620) (lf 3309873) (lf 120959433146436) (lf 7527046286980775231620)) (node (lf 163834346553390) (lf 138554572243056) (lf 163834346553390) (lf 163834346553390)) (node (lf 98531217821735768159698950) (lf 1112496870435356698) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9298240007368016167116) (lf 96766418878476) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671562903) (lf 3359079) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 837764099294576670) (lf 1532083) (lf 1532083)) (node (lf 5302181903) (lf 12616958003) (lf 5302181903) (lf 5302181903)) (node (lf 679987) (lf 8117414147233648443406) (lf 679987) (lf 679987))) (node (node (lf 51129237069837) (lf 16107724912) (lf 51129237069837) (lf 51129237069837)) (node (lf 8254890043) (lf 1112477078017802248) (lf 8254890043) (lf 8254890043)) (node (lf 15101255833) (lf 15973376110) (lf 15101255833) (lf 15101255833)) (node (lf 68727731888189) (lf 1062963871201493012) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 1543577607) (lf 3490067) (lf 15839002656) (lf 1543577607)) (node (lf 106113677893785) (lf 16107536496) (lf 106113677893785) (lf 106113677893785)) (node (lf 11806208975238779568176) (lf 9529876494) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 1062963870396186632) (lf 15906676933) (lf 15906676933))) (node (node (lf 1812111379) (lf 3440961) (lf 120960238452816) (lf 1812111379)) (node (lf 3288719375) (lf 9297915703657241051164) (lf 3288719375) (lf 3288719375)) (node (lf 1646791) (lf 846775146974248992) (lf 1646791) (lf 1646791)) (node (lf 110621361578709332567834702) (lf 1062958373106401292) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10330428900450345598996) (lf 3391859) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1098981675319574676) (lf 864793394579767354) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8855446076609906966728) (lf 1112510067393658948) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9224480056518695862450) (lf 114358739402766) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506840682651) (lf 131952939196528) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860085) (lf 1112510063367127048) (lf 68723570860085) (lf 68723570860085)) (node (lf 6107586587) (lf 5460875831733246869512) (lf 6107586587) (lf 6107586587)) (node (lf 16980484317) (lf 7674638252865355120666) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13355901063) (lf 3244315) (lf 8117504237917893689392) (lf 13355901063)) (node (lf 19596607540) (lf 123157382692916) (lf 19596607540) (lf 19596607540)) (node (lf 106115288670369) (lf 846758097833058324) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 1062927586780364812) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 29139004465171) (lf 3195211) (lf 29139004465171) (lf 29139004465171)) (node (lf 131403384938639) (lf 7084360458003596869660) (lf 131403384938639) (lf 131403384938639)) (node (lf 876611) (lf 129754385874976) (lf 876611) (lf 876611)) (node (lf 62129856716849) (lf 8117234003248553295886) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715631349897) (lf 3309947) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466535) (lf 9298167929425630068808) (lf 1466535) (lf 1466535)) (node (lf 14698569875) (lf 16577511494) (lf 14698569875) (lf 14698569875)) (node (lf 16443547829) (lf 6936696429023057936404) (lf 16443547829) (lf 16443547829))) (node (node (lf 121508719730829) (lf 92369177608216) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021045) (lf 806232303625043980) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057693) (lf 8117233999950018412552) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114833137) (lf 8781532969282489057306) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 900812293645844612) (lf 3309861) (lf 8781541995173441486908) (lf 900812293645844612)) (node (lf 2751782921) (lf 12885884992) (lf 2751782921) (lf 2751782921)) (node (lf 1459221259681833026) (lf 16577101844) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 8255299691) (lf 8117261023746805940236) (lf 8255299691) (lf 8255299691))) (node (node (lf 117108525703317) (lf 3473751) (lf 117108525703317) (lf 117108525703317)) (node (lf 1369155863667154984) (lf 8412670146501176623132) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8634058124478226382986) (lf 990890336124108848) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16175177937) (lf 7231844330904412749838) (lf 16175177937) (lf 16175177937))) (node (node (lf 120407194837147) (lf 1409163) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120705081) (lf 2023475) (lf 8120705081) (lf 8120705081)) (node (lf 14832803989) (lf 129756331696208) (lf 14832803989) (lf 14832803989)) (node (lf 8389615675) (lf 103364025614356) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521357615255) (lf 105563585773596) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808194401632412) (lf 1112510063635562508) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1843297) (lf 7231844327605877866504) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 6936768493214165762080) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597587) (lf 3244301) (lf 7674737335355692335136) (lf 1597587)) (node (lf 53328528777241) (lf 123156577386536) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325179) (lf 806241099852414990) (lf 17114325179) (lf 17114325179)) (node (lf 15369789603) (lf 7674728314962298044424) (lf 15369789603) (lf 15369789603))) (node (node (lf 1216014782356905990) (lf 3424567) (lf 130855037943876) (lf 1216014782356905990)) (node (lf 130304812916909) (lf 783720903363379224) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466154191170060422) (lf 936847139119169562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298226494919463764140) (lf 8117414146134136815628) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429642899) (lf 3506535) (lf 14429642899) (lf 14429642899)) (node (lf 4094107701) (lf 9297942731852075089960) (lf 4094107701) (lf 4094107701)) (node (lf 14027448463) (lf 129754990010428) (lf 14027448463) (lf 14027448463)) (node (lf 2007267) (lf 7305793436785970806798) (lf 2007267) (lf 2007267))) (node (node (lf 51129505521685) (lf 878287699444989976) (lf 51129505521685) (lf 51129505521685)) (node (lf 105016045559963) (lf 846751500763291656) (lf 105016045559963) (lf 105016045559963)) (node (lf 14295834777) (lf 5460866824533992112136) (lf 14295834777) (lf 14295834777)) (node (lf 14020088513050675216444) (lf 8781641052375011262484) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2617368583) (lf 3227925) (lf 103365904662576) (lf 2617368583)) (node (lf 1008894837821505688) (lf 98967723868206) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11806208974138999439392) (lf 129751901954062) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1892455) (lf 8781641045777941495816) (lf 1892455) (lf 1892455))) (node (node (lf 82814444134824463330082835) (lf 3195205) (lf 130855843250256) (lf 82814444134824463330082835)) (node (lf 3154436111) (lf 864785696924631068) (lf 3154436111) (lf 3154436111)) (node (lf 14027399365) (lf 936836688792412192) (lf 14027399365) (lf 14027399365)) (node (lf 140203907735727) (lf 1062963870664622092) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88520954929301) (lf 3539315) (lf 88520954929301) (lf 88520954929301)) (node (lf 516147) (lf 1135012670757371968) (lf 516147) (lf 516147)) (node (lf 1080987069898670280) (lf 16577495108) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8121131093) (lf 8781641049076476379150) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914386186381) (lf 878304193998700596) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311901) (lf 16577003528) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846135515) (lf 6936615357632695353352) (lf 16846135515) (lf 16846135515)) (node (lf 139104664527037) (lf 8781442897289941483546) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 22541666164743) (lf 3440925) (lf 120958090969136) (lf 22541666164743)) (node (lf 6912598055) (lf 138550545711156) (lf 6912598055) (lf 6912598055)) (node (lf 7121298999747529801888) (lf 891794094777851924) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16175128745) (lf 6493920523659648335884) (lf 16175128745) (lf 16175128745))) (node (node (lf 46731190542357) (lf 3342667) (lf 46731190542357) (lf 46731190542357)) (node (lf 1071953480082833550) (lf 9297969746852769595420) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1679555) (lf 1112519960582537248) (lf 1679555) (lf 1679555)) (node (lf 16175194349) (lf 5903651735997144842254) (lf 16175194349) (lf 16175194349))) (node (node (lf 6789122479188201341064) (lf 3441021) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2023615) (lf 1135023662652391508) (lf 2023615) (lf 2023615)) (node (lf 51132995624981) (lf 1071965574978715718) (lf 51132995624981) (lf 51132995624981)) (node (lf 1040503) (lf 8117288049742616723476) (lf 1040503) (lf 1040503))) (node (node (lf 8117414157133615939724) (lf 105563317338136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557138605) (lf 846753699786547212) (lf 106115557138605) (lf 106115557138605)) (node (lf 12839492374438441861148) (lf 5903651732698609958920) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114734785) (lf 1062958374045925402) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 1155211) (lf 3522857) (lf 8781641074365243818044) (lf 1155211)) (node (lf 3825541129) (lf 126457259802696) (lf 3825541129) (lf 3825541129)) (node (lf 125908377182341) (lf 135805524934676) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040960235) (lf 6493974566855176880140) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136348821) (lf 3178845) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 8855446047466539712540) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027432077) (lf 129754183655472) (lf 14027432077) (lf 14027432077)) (node (lf 1974449) (lf 87970459942926) (lf 1974449) (lf 1974449))) (node (node (lf 8043618172539944263818) (lf 13087703092) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526453) (lf 1112466082901360648) (lf 12953526453) (lf 12953526453)) (node (lf 121510330671253) (lf 1071971068510322768) (lf 121510330671253) (lf 121510330671253)) (node (lf 114248139091603012690067514) (lf 7674728321559367811092) (lf 114248139091603012690067514) (lf 114248139091603012690067514))) (node (node (lf 105014166282383) (lf 125354795368476) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592315) (lf 16577036300) (lf 4362592315) (lf 4362592315)) (node (lf 15101305041) (lf 87970057289736) (lf 15101305041) (lf 15101305041)) (node (lf 3293443) (lf 8117360113933724549152) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 141841429315590) (lf 3358983) (lf 7305757417884556427296) (lf 141841429315590)) (node (lf 855771900802187414) (lf 92369580261406) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4228341791) (lf 1071955127001006092) (lf 4228341791) (lf 4228341791)) (node (lf 15101304993) (lf 7674638242969750470664) (lf 15101304993) (lf 15101304993))) (node (node (lf 2195469) (lf 3309867) (lf 108864805060676) (lf 2195469)) (node (lf 101716705222793) (lf 138552693194836) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670172895966150788) (lf 720660606197432346) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104396091627) (lf 8117288045344570212364) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822230220957683957892) (lf 3342685) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1080969475564880040) (lf 9298185919634883772444) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14832738445) (lf 882808893070671932) (lf 14832738445) (lf 14832738445)) (node (lf 958515) (lf 7674638246268285353998) (lf 958515) (lf 958515))) (node (node (lf 18143888236557) (lf 13423370312) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416524441) (lf 806225706286743560) (lf 12416524441) (lf 12416524441)) (node (lf 14430134471) (lf 129757137002588) (lf 14430134471) (lf 14430134471)) (node (lf 17114816747) (lf 7674737328758622568468) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221568645) (lf 3211535) (lf 8117504229121800667168) (lf 13221568645)) (node (lf 87046201075363972919820312) (lf 12081004596) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 35738356260913) (lf 891790796242968590) (lf 35738356260913) (lf 35738356260913)) (node (lf 6778806341) (lf 7674737322161552801800) (lf 6778806341) (lf 6778806341))) (node (node (lf 783713206178758790) (lf 3440955) (lf 8781587036667273412678) (lf 783713206178758790)) (node (lf 129754184654988) (lf 8855392002071987912728) (lf 129754184654988) (lf 129754184654988)) (node (lf 44535120453641) (lf 12013748250) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574823) (lf 8117450174931155845132) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1253401) (lf 3342703) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337364) (lf 95669055324206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 891820483057057843) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 8781532962685419290638) (lf 2023635) (lf 2023635))) (node (node (lf 51129237020685) (lf 94569275416616) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126003273486450842) (lf 891811141637423112) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 117661972889752) (lf 7231754255613330292744) (lf 117661972889752) (lf 117661972889752)) (node (lf 16980598973) (lf 7231844337501482516506) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 9597689991) (lf 3408153) (lf 107763951239216) (lf 9597689991)) (node (lf 15235080355) (lf 125356003328046) (lf 15235080355) (lf 15235080355)) (node (lf 12953575585) (lf 1071934784626606094) (lf 12953575585) (lf 12953575585)) (node (lf 16040911075) (lf 5903597691702104670220) (lf 16040911075) (lf 16040911075))) (node (node (lf 14161207443) (lf 3162439) (lf 15973843054) (lf 14161207443)) (node (lf 61026049777679) (lf 1135001674567352348) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712329) (lf 990890335050367008) (lf 1712329) (lf 1712329)) (node (lf 9372026984762366017742) (lf 15838838796) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268893321) (lf 3424633) (lf 10268893321) (lf 10268893321)) (node (lf 93696104730989123072213014) (lf 1144052855360962684) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6107619411) (lf 1112503470458011718) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 6936669407425293664276) (lf 7852564565) (lf 7852564565))) (node (node (lf 121506840682645) (lf 1144021520219095098) (lf 121506840682645) (lf 121506840682645)) (node (lf 11658900736126696718364) (lf 1071931486091722760) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1810525) (lf 1062927586511929352) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 1062952876487704602) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 9740205152083657170950) (lf 3244321) (lf 1071986465498316848) (lf 9740205152083657170950)) (node (lf 15503515811) (lf 131953878499386) (lf 15503515811) (lf 15503515811)) (node (lf 1630403) (lf 936830094340128788) (lf 1630403) (lf 1630403)) (node (lf 131956832239816) (lf 81373255860236) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 10182981059645284720658) (lf 3342673) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 35737416622121) (lf 9297996768450533867548) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794255) (lf 882802288551682096) (lf 1794255) (lf 1794255)) (node (lf 16175194321) (lf 7674539167076483022862) (lf 16175194321) (lf 16175194321))) (node (node (lf 10404224882845128286226) (lf 3441023) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515577) (lf 135799215906830) (lf 1515577) (lf 1515577)) (node (lf 14832804051) (lf 990906275217506384) (lf 14832804051) (lf 14832804051)) (node (lf 2023639) (lf 7674638249566820237332) (lf 2023639) (lf 2023639))) (node (node (lf 18144022454287) (lf 138548666662936) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472861) (lf 891811141905858572) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103053717661) (lf 7674539163777948139528) (lf 139103053717661) (lf 139103053717661)) (node (lf 16175079617) (lf 8781587012478017601562) (lf 16175079617) (lf 16175079617))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 8781496943784004911136) (lf 1335429)) (node (lf 1318945) (lf 109961766567966) (lf 1318945) (lf 1318945)) (node (lf 8523341855) (lf 1112470481350590478) (lf 8523341855) (lf 8523341855)) (node (lf 15101206689) (lf 8781442887394336833544) (lf 15101206689) (lf 15101206689))) (node (node (lf 918820095354028164) (lf 3522863) (lf 114362363281476) (lf 918820095354028164)) (node (lf 828759099802173576) (lf 138553498501216) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 98530627489893313900199942) (lf 792718204798894106) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091565) (lf 7231916387398939181068) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838675991) (lf 3514795) (lf 5838675991) (lf 5838675991)) (node (lf 483379) (lf 9372026939125384740892) (lf 483379) (lf 483379)) (node (lf 7449747535) (lf 990895278289027123) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 8781442890692871716878) (lf 1007667) (lf 1007667))) (node (node (lf 33537051025429) (lf 15033983072) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638710399003) (lf 806229004821676040) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101255893) (lf 1933491) (lf 15101255893) (lf 15101255893)) (node (lf 16846119099) (lf 8781541973183208931348) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 882786900221427845) (lf 3326223) (lf 120957017227296) (lf 882786900221427845)) (node (lf 88521357631641) (lf 14228488276) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738221944865) (lf 936826795805245454) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369789637) (lf 8781541966586139164680) (lf 15369789637) (lf 15369789637))) (node (node (lf 7600842271574514024582) (lf 3350935) (lf 15839313990) (lf 7600842271574514024582)) (node (lf 1433647) (lf 6862900449926877265948) (lf 1433647) (lf 1433647)) (node (lf 13490512069) (lf 1071955127940530202) (lf 13490512069) (lf 13490512069)) (node (lf 61030076833839) (lf 7674737324360576057356) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 31337759285257) (lf 3482023) (lf 31337759285257) (lf 31337759285257)) (node (lf 1098981675520925874) (lf 98967590207540) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1513271052884099144) (lf 936856486645727300) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 1859795) (lf 1062958373240619022) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397525) (lf 109964250415176) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738222026781) (lf 990866690986631176) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241869907) (lf 76974940848136) (lf 6241869907) (lf 6241869907)) (node (lf 16980549869) (lf 1062937483324686362) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 10134610055) (lf 3522841) (lf 8117459201921619902512) (lf 10134610055)) (node (lf 160535408967720) (lf 105565196386356) (lf 160535408967720) (lf 160535408967720)) (node (lf 106115557105825) (lf 1112477078823108628) (lf 106115557105825) (lf 106115557105825)) (node (lf 15503777959) (lf 7674485122781442850828) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944596496403) (lf 3424585) (lf 15944596496403) (lf 15944596496403)) (node (lf 105015240155279) (lf 8264925057125391384604) (lf 105015240155279) (lf 105015240155279)) (node (lf 745551) (lf 10738393120) (lf 745551) (lf 745551)) (node (lf 9372026984762097385646) (lf 7231790287708884205582) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 101715094446217) (lf 3539321) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515671) (lf 9298239979323086733370) (lf 1515671) (lf 1515671)) (node (lf 14698586323) (lf 13288128563) (lf 14698586323) (lf 14698586323)) (node (lf 16980549845) (lf 84672327663636) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914386137229) (lf 1135032463510175844) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472891) (lf 806229005090111500) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718605909) (lf 6936642379230459625480) (lf 68725718605909) (lf 68725718605909)) (node (lf 17114816703) (lf 8117450182627737239578) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 92919001325701) (lf 3195173) (lf 8781532987974186729532) (lf 92919001325701)) (node (lf 8486285992611741450374) (lf 123158187999296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042054213) (lf 990873289868673044) (lf 55531042054213) (lf 55531042054213)) (node (lf 131956832010408) (lf 6493947545257412608012) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 99516339626131) (lf 3359063) (lf 99516339626131) (lf 99516339626131)) (node (lf 1369129474381430824) (lf 8265042150715703230492) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1925339) (lf 891809491229130800) (lf 1925339) (lf 1925339)) (node (lf 1974509) (lf 8781343811501069385742) (lf 1974509) (lf 1974509))) (node (node (lf 10404369013426501148690) (lf 10604339230) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8120639541) (lf 135800423866400) (lf 8120639541) (lf 8120639541)) (node (lf 121510330785941) (lf 13959618640) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056315) (lf 7231970434992514236436) (lf 2056315) (lf 2056315))) (node (node (lf 34636696870927) (lf 95667980976156) (lf 34636696870927) (lf 34636696870927)) (node (lf 7084401006900703232156) (lf 936825696293617676) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9298167940976811278492) (lf 8781343808202534502408) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1144052859925168320) (lf 15838953498) (lf 1144052859925168320) (lf 1144052859925168320))))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 107762877497376) (lf 1335431)) (node (lf 53328528793625) (lf 102265856147496) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114341567) (lf 806232303759261710) (lf 17114341567) (lf 17114341567)) (node (lf 13060772241828668530754) (lf 103363220307976) (lf 13060772241828668530754) (lf 13060772241828668530754))) (node (node (lf 1171471) (lf 3391797) (lf 1062970471492583492) (lf 1171471)) (node (lf 19999309882) (lf 6641530511643681980440) (lf 19999309882) (lf 19999309882)) (node (lf 8486466157489772093634) (lf 891797393312735258) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9298240007368016167084) (lf 1062946278478315532) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268893319) (lf 3408231) (lf 10268893319) (lf 10268893319)) (node (lf 1466531) (lf 8855220868584682405918) (lf 1466531) (lf 1466531)) (node (lf 7449731087) (lf 12617932860) (lf 7449731087) (lf 7449731087)) (node (lf 111830139851395718072385586) (lf 103363622961166) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51131384569883) (lf 1597560) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228341787) (lf 792708304630841352) (lf 4228341787) (lf 4228341787)) (node (lf 14430052505) (lf 15972884590) (lf 14430052505) (lf 14430052505)) (node (lf 68727329235005) (lf 8781587009179482718228) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2617319431) (lf 3522835) (lf 130852622024736) (lf 2617319431)) (node (lf 123708011454621) (lf 1409144) (lf 123708011454621) (lf 123708011454621)) (node (lf 11806208975238779568160) (lf 12013649934) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 8781587002582412951560) (lf 16443547845) (lf 16443547845))) (node (node (lf 5570207763) (lf 3522881) (lf 1062970472297889872) (lf 5570207763)) (node (lf 7449485359) (lf 783720903631814684) (lf 7449485359) (lf 7449485359)) (node (lf 13490512009) (lf 1112496870838009888) (lf 13490512009) (lf 13490512009)) (node (lf 110620845065368920025317422) (lf 8781541968785162420236) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330428896601853558792) (lf 3424627) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 466995) (lf 900822191598796858) (lf 466995) (lf 466995)) (node (lf 1008921229322191048) (lf 13153894451) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007157) (lf 1062963870798839822) (lf 2007157) (lf 2007157))) (node (node (lf 86322065875085) (lf 13087637624) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 9127223304) (lf 68723570860061) (lf 68723570860061)) (node (lf 8255135771) (lf 5682236760618164142088) (lf 8255135771) (lf 8255135771)) (node (lf 16980484285) (lf 8117360110635189665818) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 13356032135) (lf 3277083) (lf 114361021104176) (lf 13356032135)) (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (node (lf 12953526449) (lf 846775146168942612) (lf 12953526449) (lf 12953526449)) (node (lf 16175128805) (lf 8781289767206029213708) (lf 16175128805) (lf 16175128805))) (node (node (lf 46731190509587) (lf 3244363) (lf 46731190509587) (lf 46731190509587)) (node (lf 131404458745999) (lf 7379508363183486566428) (lf 131404458745999) (lf 131404458745999)) (node (lf 876635) (lf 129753110470688) (lf 876635) (lf 876635)) (node (lf 202317723713616) (lf 81373390077966) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10805780617) (lf 3375485) (lf 10805780617) (lf 10805780617)) (node (lf 1466519) (lf 1080980466855444564) (lf 1466519) (lf 1466519)) (node (lf 8043744303020015894674) (lf 129755661099078) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443416757) (lf 7231844334202947633172) (lf 16443416757) (lf 16443416757))) (node (node (lf 6936696433977169445004) (lf 11543969816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399599773) (lf 720652914179440652) (lf 103916399599773) (lf 103916399599773)) (node (lf 68725718556701) (lf 81372987424776) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114833121) (lf 7674737332057157451802) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 7379454317793297612932) (lf 3375401) (lf 114361826410556) (lf 7379454317793297612932)) (node (lf 26940786663433) (lf 138551351017536) (lf 26940786663433) (lf 26940786663433)) (node (lf 1459221260487139394) (lf 129752304607252) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 909419) (lf 84671790792716) (lf 909419) (lf 909419))) (node (node (lf 99516071190661) (lf 3490135) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318524526761) (lf 9298113862040845713436) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432133) (lf 11811577904) (lf 14027432133) (lf 14027432133)) (node (lf 16175177905) (lf 7305631307199385174030) (lf 16175177905) (lf 16175177905))) (node (node (lf 102815008776339) (lf 1597612) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825541145) (lf 15839158391) (lf 3825541145) (lf 3825541145)) (node (lf 16443416773) (lf 135805525426256) (lf 16443416773) (lf 16443416773)) (node (lf 8523833403) (lf 1062952876085051412) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521357615247) (lf 109961632350236) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298010295745849426076) (lf 9395658764) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332555735073) (lf 7305631303900850290696) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195139) (lf 7231916398394055458848) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597603) (lf 3260685) (lf 8117459193125526880288) (lf 1597603)) (node (lf 53330676293661) (lf 131952670539816) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819226783) (lf 846754799298174990) (lf 12819226783) (lf 12819226783)) (node (lf 15504007331) (lf 8117450172732132589576) (lf 15504007331) (lf 15504007331))) (node (node (lf 1216014783430647814) (lf 3506487) (lf 1071986466840494148) (lf 1216014783430647814)) (node (lf 130304007577741) (lf 810742501127651352) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466157489704943750) (lf 1112503467505221658) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298240007367613317292) (lf 103363488743436) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671546503) (lf 3539303) (lf 10671546503) (lf 10671546503)) (node (lf 3825639445) (lf 7379508369780556333096) (lf 3825639445) (lf 3825639445)) (node (lf 16040714439) (lf 129754989518908) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 7674728318260832927758) (lf 2007251) (lf 2007251))) (node (node (lf 33537319477261) (lf 783709907374686232) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001394393243) (lf 846775145363636232) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101141145) (lf 5682227753418909384712) (lf 15101141145) (lf 15101141145)) (node (lf 14020088513050675216444) (lf 15838904340) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4764852231) (lf 3277077) (lf 1062952877964099632) (lf 4764852231)) (node (lf 8265006124671624773784) (lf 102266258800686) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115691421873) (lf 129754385727502) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808365639) (lf 15838806024) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10134659219) (lf 3227973) (lf 1071986467645800528) (lf 10134659219)) (node (lf 7449468967) (lf 954857689472204828) (lf 7449468967) (lf 7449468967)) (node (lf 114912455598217) (lf 936847139521822752) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485231) (lf 8781587004781436207116) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84122774184073) (lf 3228021) (lf 84122774184073) (lf 84122774184073)) (node (lf 417831) (lf 116559776251988) (lf 417831) (lf 417831)) (node (lf 1080987069898653896) (lf 129755526881348) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8121131061) (lf 15838855182) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506572230797) (lf 878307492533633076) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810909) (lf 129754385678344) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832853147) (lf 7231763262812585050120) (lf 14832853147) (lf 14832853147)) (node (lf 139104664395965) (lf 7231970438291049119770) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 40134926082057) (lf 3440927) (lf 1062970470150406192) (lf 40134926082057)) (node (lf 11342766243) (lf 139650057355316) (lf 11342766243) (lf 11342766243)) (node (lf 565315) (lf 891811142442729492) (lf 565315) (lf 565315)) (node (lf 15503794345) (lf 6936642381429482881036) (lf 15503794345) (lf 15503794345))) (node (node (lf 46732801155093) (lf 3178833) (lf 46732801155093) (lf 46732801155093)) (node (lf 1071961176731410574) (lf 9371756723147742019612) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1794253) (lf 846773490995847216) (lf 1794253) (lf 1794253)) (node (lf 16175194349) (lf 6493947546356924235790) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (node (lf 1368215) (lf 9372081013107238862932) (lf 1368215) (lf 1368215)) (node (lf 64327672045637) (lf 1071965570952183878) (lf 64327672045637) (lf 64327672045637)) (node (lf 974951) (lf 87970862596116) (lf 974951) (lf 974951))) (node (node (lf 8117414155484147122316) (lf 109961363914776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557138589) (lf 846775145632071692) (lf 106115557138589) (lf 106115557138589)) (node (lf 12839492372788973043740) (lf 6493947543058389352456) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114603713) (lf 8781541976481743814682) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 1171595) (lf 3162411) (lf 15839232060) (lf 1171595)) (node (lf 10920724719606218145800) (lf 131954818023496) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8412670172896167502018) (lf 1071938082557026324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726115) (lf 6936696424625011425292) (lf 15906726115) (lf 15906726115))) (node (node (lf 6641530511650192507012) (lf 3195229) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 1008892086491807772) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832738501) (lf 129754386006064) (lf 14832738501) (lf 14832738501)) (node (lf 16174948529) (lf 1062937482519379982) (lf 16174948529) (lf 16174948529))) (node (node (lf 8043618171440365453450) (lf 12483387450) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622761) (lf 639585917299965960) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206549) (lf 1112519963803762768) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114833147) (lf 8117450179329202356244) (lf 17114833147) (lf 17114833147))) (node (node (lf 87421577519247) (lf 131951865233436) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592303) (lf 129751767736332) (lf 4362592303) (lf 4362592303)) (node (lf 1843421) (lf 1062937482116726792) (lf 1843421) (lf 1843421)) (node (lf 3318163) (lf 96767761055776) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p42605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x243c4305257831239ca90ac1892429495647f88e0a4a715642f8483b92a620ea928c4c70a79493e1ad845ca49b207c434822c919f2524467524b81d220f64a0883ca49302d40b65247928e242a428c851248b254445d5243921623ce4a488f2a483098416d43a3862a0e8a91fc6e50fd148f6023802300e948ee2df92398bfe17ba435c8af10d548de19080e28d071a143418734815b01fc0565235885e08a2919c465004e130c2415231a14624ce28790b091d324cc474522f816a038a916c4f90c0a14da915c127020148a615a8a24a44f1d3c39a52258f0a0e8a911c46b0e69488615a82f29153254c454521f870a1172375c60f0dd5487626791aaa43705240395219855e0a4a90bc5590bbd22ae49188aaa42b0e4c1e14823915e208a909c5710bd54846023912ea41f1b943e686cc90d3248c434520d90fe254444848ff92a623fa905c9191292259a904c3930529480603e9200a40f068c2ee5205810203048a6520380fe480602380a8a3ff067c04451fd8a0e01fc8fdc1cb011d47e644a88e4a3ef073412251f5816204028f9c18723a602d48d048579246215a8f8c57503a617b28f7c7a70f661cd28f5c04d0962126a8eec26b05b543e68ee850d0a1e144487c91eb215e014c79f51eba3d642ba8f6c6e50fe547ae26d91e3218d47a6223845906c9479e18c83170041479613d824ca3c7192c257849aa1f3143428785111e46427484384db00a6137425a90f8a3c31fcc35e87eca3bf0e4c51451dd8a1a143c28884dd09b614048ee8f23213a421c02990f8a3bb140428691dc912b242444a51dd896a421a8edc8e7120e14b426785da8037006c0068509012947668eb828506c9475e146814f00ed475601684ff0afa12028e9c199010947460fd81fd06c9473e12d90c8a39b17dc29951cb8a060252197c31507a20cba8e4c027098612128e3c7710eba1aac3e351c5862603cc1c0833087430c541d046eb8dd614ea8e1c60d0fe52096031882512a2203a8e0c34f069608328dfc6250dba1a5246ec8dd09b146f645e88e0a377021c8dcc52d236f208c45788e6a36b18042f743a188360e828d9c4c70a6d46c6043881d00ca204e4a08812a2ef45dc229807d054625d28bbc96f1ffd25868bb896087370c3c1cd51ad869e0d2c101496fa35a083c040807f040a25ba8d7c96312c146b6040807f1f72079c78551ab816a05a28d4d19b010d469e41388bd92a622f28d2c5710901468e3738534a34305a48cfd0e91031467604284732337208c45788c4a333232c4a08828a32f0544039519581be0c9a451c96311451db63ad876ca327044c47751918c5a1cd2104c209064d463e0ab8072a31b055c11f518b8ace1cd28c4c14d01fd461e21086caa30b03e42f548ef8eb61cf486f876b22ee23ba8c1c751066546060d48e74864f0c34193517f92b623a28bece831d02128c742517b83223e9a8bcc31307c20df43a88330a2ef258c4a1517186f21d6c8b8487990f209fa8bac8b5128f25244a351738272200c4a6433586260cd28b4c31522d145c613f876b10f321e4497894aa2df0c4c1be8330a2db1a3c1544209912e2512102c20506b608228b5c1911cd93d1e40d895310c922de7a381951ee5201640288b6a2cb459409c4849929221228b4c4110741459e47a891b925e246a499c95b108d202640489330e2d22ce459889792b6225a44cc80911320d1a48ac963122943f609a834721fa21128b2c849129222d2496c92f12593d160d08f44a2c71d54199516182ae01da8afc4a3174d21360ca81871eb9200e401884ca2bb0c543b1878b0e69456e189832e86670c4c199515982a201da8abc4cd00e9455648a89631089454e4b188ee85bf36ac6d384a31b510b7616e835905bd4546300814d038e09128a7c8c1107f248c41f514d8b7e05ea196c3130659452e18a8785074d452618a83a0a28f1d3c3e1514587fe10ec1a390fd1161450e0e5802b011d45060e1913f80fa00a4047513d8fa21fc289dc457088a0d9289cc50f1e6922fe4a088bea26f141c01481d1011d435e01590d6a26b0b2c1a3888d1292227224dc467093544ce03e802b0a060242898c31902364372897c07f015544b604382f12257206c4a98892a25301fc05480ab00ea01cc090841f070e4372892d125224f254443f512588be206445d84732247156404581830be1448640f88879246240a3ffc7ff110d447e33e84f4a23b117c23a82552237230c43ac90910e922064a98880a2330aec04f5117a1d621b288ac09f21cf439c44051138a3a14e2872d0e5010d44463788698a21f09ec886c4a5221700e403251098cee0adc1495107802e003c882c28b00e9440e2c2871711e244064ad8934918f254446350ff90de254c40850fd92c6226287dc2af0da60c0a87cc64b093543de0968224a1eb21fc4a88818a1e700fc04f46e189f61b8428d8538a1e3027c877c4d1052543b640c90eb92a220920a1c14306c943a64a88850a1cf254c41350e584a2438e40e8871928221c229fc51d015514f629e84db0a7d43862e887430f392436487890ca1bf15042c250dd8eca09941b250db883a1e2c1d250d98a4602ba86bc5030905435620082190875434e3b186c321a309ac32a50cf8b1a04642d550cd85120a0c1b250cb86d20eb421a50c98c22190a3b4c75b0ed12d0e3ad875f1685) (q (ReplayFast.packedGroup 6 0x22ea98fc0270af24bd24b4d2951191218643089690eb94c76463880ea637140437986350d314c6601481068aa31544065531789620134039531590022312989c60d0b554c4605a819102d1038612a80e108ed4c3e90c912ea61b0d94985c11b023e0082984d0eb01394c1e42b882b01394c163698271060d4c0e3258666a603209c04e52ff921e46d297ed0e705254a9e0158507254d4bee3258496a5f322ec2d98836a5ef0abc04f52f589861202979c04d00414bc695c8474a5df1d54976c38122b54bae14992e991122372973c5030056023a972c03322314b8e3e987eaa5c318342d452df899a16aa48bc8db122d4b760d79292a5b70a2c18352d9858a0a4a96bc8b5086d4b5615780aea5a716cc0b552d1834e022a967c1af22714b362b08476a59718f433352c7a1d216cc9638168a59343a42d9816d258f001441b52c58b664922961c4c500f14a6e3e286b4a52703040bd52678292499a932c2d3225d498e8668306a463147c912c64b0d95483e019809c829704f40a58364a3c70b4c8ecc5230159475e01982c5013d473e019809ea367148402980aea273030408051298f1610741d150df857643ca867c0010139432e25a849aa193192c24d428780a622e2140c281050e0d924b1c52100a602a24add0eb12b30ad48794955856a027a4a9c31524c5254601291d89293011c89449418a2e44e249fc767219d24f6286929a9277143494946eb8a361baa49cc52324c924de30491b2926b1a149074933804a475a497c75f239d21360c6884c92271d7c86446458ebe1912321c75f0c8511ce22f847288ef117c23b447188be11c223ac45f08e916163b085848f931d8486f476b8eb61daa3aec75d0f911f2e3ae87ca8f8f1d743e3449588c21252246c4610919124e230849289231184248448f88c2123a488c3fd2195243e18a9224921348c4475c50d126522e628f91e2901b22e4406488f9172223a43ec8b910f9213e45c884e91ab252446a4835929220d2405c949101522be4a488ea900322bc4004889915e222242dc8af10b5210e4578842905f22bc417489d92a622723fbc9530fed21be4a9886e8b73243c2dc4833921e20ca3fdc90f0ff523de48788f691db243c47648d1921e234247dc92f1225236e4ad8934900f256c40348d992b62562452c95b114902f64b180bc808b258c022477d92121df230bc9090c2d22b648488ac8e9725043a547f992821fe2465c941119520de4a888368feb25443fa477d92aa1df23a5c93f0e951c5e49e871691af24ec38b48d5926e1c5a469c9390e2d185e48886168b7323ec2dc44d991b2136244fc8d709b1227646a84d89137236c26c483791a613621a3c89f068d20d644e83469063226c1a340bd906202f2419c8350179203641b80bc900f20cc05e4045900e0112405c80b00891fee4068044800f1fec00347f78fee001a400c801000d1ff63fe80068ff31fe400347f58fea001a960c1b1011e137c0bd50f38a2a43ca95fc0270905472623291c8a39701f48e551c7881a471a8a6c081229905f6040817c82f302040bc417f810205fa0c0c0810301127e233849e892f119c24b40a780fe029a86cc07f21b102be03f80ae87530c541d443a7862a0e9a3e9c7630fa505ee040817a8aaf11a42ab409380fa024a04ac07d0129023603e808c8903119424040cb8632032a198c313066143463b290d08cab1d9432a449d88ce127224cc4670931188e235862288ff119423f448788ca121a242c4650909120e232848284930c5c12440a980fe02a229fc07f0a7d024603e8090811f01f4047458d8ece1632055c5230155475623291d4a57b1474901513780fa44da86bc46521ad4aee2ac85eaa343063405a91a101154ae645e8810a56f1bf43f852b58c02484a959c51f09e94a2e2de928aa563119c25691d4a42713fc90952af90be07c2956c4db09ce17aa955c2cd06c924964848924a55318bc31b8734a54f11942b88486a54b148c16986ca9037254c40d5291899a4a4240dc81b010d4a8e408882700c6027409381e304794a7e024929ea54318f4335529f80960d928fdc07d0a0e47ea94ec07d0a0e072c011808ea52f128c94b852e902f22bc40b529ba52e4a4a8a1c4ff00fa450a94cc583024e168a94bc8e1252b49c40425293894e14ba948c15700f70a2c03cc079001201ea937c4f924dd44061a387172202226a055c07f00a20b54055528f8e9a1f0a946c1ff06c94a2e2dd8734a513134414b5231a462144c85e5287899a01ca942c28d06c9495e942819f24ad4a1674281931f514a0e3ff885891430d1c45c88a090a7254c4295281a502065c0d18fa8a503409c0c48fe0a4ff0e0c22e527d92ce49ee4a38768a4f319c433786190ca9469623284ff098a009c8d2527788ca13dc2405275a4ea39fc738818b1d3949d693a818703423f0a93ad009032a3e92939c81124e3254c40d526f898e180e3018534a4db34446898364a4d711a427a50db8ab216aa491c31521b5240e481892311814916265853ca25744ac17a487fa48a21fa934c04724cf009403852658fa20b5c3665263a44a17ba1d2c31508360e92736ce6d033e06240d18e749cdb498c0d581971cd9498e74381931f55498618a83a4a4bf10bc17949199292246292ec54d0e69496e09380e2926b24d438b5259805206dc060810690c3) (ReplayFast.packedGroup 6 0xa5c35486790c8553763fc881ca9b718d499854d9898241b2a6bc7b50c0e17bc2778694a9ab0abc05654d38f6a4032a68c45b0489533e22d8308a6134c2446f54cd8bee079c28894c50a59532e41788e6a99316cca63c83711bd531646f90eb241d4c0605a9300a987079c04e54c18bee14b2a5fc81711cd52f636991cca977201c41854b98072503aa5bc7b50bd152d646588e2a4ab49542f054b3a36e021aa58c5b3113952be2869072a95b0bc405094aba1d62242a54c01500ed529e1a7834b041552964388250a94719f436654a18a2a129490791a708e9527e31a82a4a93b1d548ad549b88ea21fc1495491a92211d2a4cd33702d950861579420a50f054494354978f0a4982a4ac02909824ff2a49c62521ad524688d8250a91f101489a548d84e20c0a9d8c5132761522e40b8064a9130004030548791020a4aa42c0290a064feaa41c03f0a2a0272a40c58b093148ae239922b00c551fe2d885af094a123c031810f28fd48ae2ac922aa8ff11cc23a848f0922157c3089102a8fb133403c536f898a4dba9fdc4c127f551ee26091d4a88315e4a205479a402107c908547785760282a3ac2b5052151ce0bf93e102f551c625b89498a42013424d894909310a060268280a233145c88c546f8a0e06fc047546da6da256c45d546ba1d6519aa34c36f0ed5519e16290f2a8cb0d7c16d546390fe11d2a12d4252299518646088c5107e205ca2dd45b01c94ae601c84a52571517e2f785eb0e9e1e0439a545d896a4322a2dc00100c551662ac8472a8af0abc2128306a5734f7488ad2b926d92a2e20d817e9513445496c4a7994f22a242458a8aa8ab23643cd5453853e0242a27c5c30b82513aa28c84311b9513e31886390e6951364178906a8974b6487390f2a893099c124521d80664872a23c03327ba2044407885321d64872a22c1e7241d510e2b89441895a1202980c461007e079c3fb9300a87f215c003543d8056140c2b884c1090150ee010861f84ce187c1244281897243220a7c04725560a040a7543986360932a1bc365029f053c9345285850a4a12a1ac15b028e0d92955c0a9255644baa19c381066150c64218906a85f0b5416b8364a85b15bc9e3542b8b061232955c41f255550a60dd9427818205faa12c201284713d40bf878d074550860f180aea83f1204241941d8c5e4caaa0dc31b04a9506640489570f35505e1388670a82b0d2c10354138bea16aaa08c5ff0bd1503e0cc939527b950362c28492a817195433454098cee0a4aa03c52301514a36100928ca7cb03049f29292a80b05fc100890e8b6b16d42db856511db23b446b53e582fe08049f254038a8216142b2917f11e15006280931ea7ff00b49fec50127f715e424053f9914223e42c287c90b5e176a43bc5b303ce4c1c0b4415390ee09fa0a0c15302820d929fbc13127eb228447c53f3a1ce0282959c467256544e60a89138a2b300948ac53f180ae0d9290ec1e7243a02729f7c0b501c94fb606080250aea054408053eb8de61a629f4c03f0a2a079c0c39369a6d202729f3c63d0cd94f9648785f0a7c717c40bf93e18836243a9efc03300c54f269e48084a7bb04b403150c98a3e43229edc63521ad43c615a90f0a7b3008c0474399872e0e6488040d1849a03443fc53d78c9619aa959c67d25654f56284829f0125466e8cd92cca7a720fc40f53d1907a21529b7c50126dd4f3e07f875702014f3629180ab23a2480a932c52324c94f2e04393c9a33611d29e3c681278b19fc39a53c381fe04043ab915aa7831d5419a53bf8dee1ed434d53bd89220abc9ddc63d0d954e1e9c38086a7731e4c2ec52d98cee4b629dbd28b0e6a1a0427a53b58c4a11d29d9c4650a0213d29d8c67711394ebe2ac86010bd5489633e851f0dba48929d6c7352757192433353a984f64e4488553a789ce4ad2084c491233243ca081c109001a040a9d2c15904894e8e2e08734a4d7478c16980ab03fa07ec8e890cd08aa0c1a3d4c5050d2a1eec3d4928b24d61cd29d0c1f725b94e7e31e8490a73b1414319862d251617bc2f587a923154e6e13d91b0a733106448753978cee20da9c6d38d01094e569398084a727443c9c8d273010d4e3e0d3856123394e3640e881300c54e2e0439389903243ac9a6538792b620629c2c52324014e0e2b080e4a70311cc4ef80df14a14c5e0139316a6ff130c039537d808e13148c7537b850201c29bcc7af0e694dde28293758f6a1a529b9c08b26e343d4884536f8c6a4afa9b6c56108e54dae4ac9369a52a209a9b3c7f526b94d9631a93638982435a9b0c29f2265489e2338501095e18d427a849b093211fc34a86490a9a1e0c913535f8f261a529aec81901154d6e2578482a6b318349abc7f30fe21dfc3e953558f061cd29a9c41d0f161f4a8c8c63323214d463da87f2a69f43bc8e7534d8a2e475a9a5c4db09d21a629a4c02d0c6a4cfa9a3d0f505254d0e379934305120a0c9a2d1d1015202b402782cf06c94d0e1848303088608c422a82cd268302a40278364a67f15e4243533d90e22074045533b8982120a99cc67d0dc61a62972c51725c94cde42b84d8a66b189434c533388be00e42528801118a11ca998c67d0dba1a62997d31b265b1a0433f932b8ad215dc39a53298b6605b20a1c15502854c9e462932590460212991c7f910aa059a990c473118e))) (q (ReplayFast.packedGroup 6 0x1ee41f9558991be14baac3c6df2a2156164388854ab0718b4945411d823a0082ac0c4ef09ce1d943b186d086671d5c199557f8066026aabec7712a3a1e7446c8964aaf7144405055798a2214baa9bd5370a5d51a639f9468aaef251c4955575899a16a2ab9d1a908e555c6286852eaadf13bc273956d8eca1d8c363556b80660192ab4c0550935469e8d390f2a347146c8d15567804601caab2c1a725a2558e89085daaac354ec251955f91c222f49b6555d903a49c445f88e108e614b42ac85f50bd9556e01f84908bdb17b426f85f2aab3107c16d5447830a511aaabc11f022a01caaaac07300ea0984a1a55538046514aaa8c51d0a6d553e0ea829b012555362278304aa9700fc2474949804e12c44a45549a58a03a41da85dea62316cc98855478a46480aaa2c9030bbd550e229824490b7216c483554188e6240c2ed414f840207fc0a7553f8a1244faa9ed1b70a6154ee25194c0aa7300e42475537a37a11caa9ac195010948760968185016a039441c90eb21d24872a29c50928a554ce29192108d3f1cec3b446978d2e138434f517180be45c2a98c10d042e04e2a97c7810f0613d29fec02d095a4ff2a96c40d0f8d54ae16b81fd01590a5615b8294aa53128c29655278a0e072c2f555258eee0e6a930c41124c1548e3a185d70f395486106951f80a61484897551d8ee21f1a8cac74306e60eec8ca4437880210da8e2c3eb2389546e06f8134874b05cc1d2551986ea1daca8bd175086d545630685a4aa27144429794cb013d544633e869aaa1b1bc427d8534aa131b8c29186caa9ef09d4087903ea9b352d449d4397a0ee53641cb8e16a96f108c3e954af9a2613bc9ba503b8aae4f12689c5ff296d338e33e9374872f0e5ca578ce320e5339633987930d35338e672803908be128468994f719be338ca86903aa9f7534c49754f7807253dc46288bf102e238c9ee94c11ee641ec0149452a9ef00e422f847508e641e4a6088e111be238c46388130922123c03180650ebe04aca69892f276251fc18887f6a9a724749cfc8f70f91344e81e8ce50072128468988c31176231445f87ff118e205c4718491091e018c032893b2687043c12d926ba07e490e33b90838d520a4a689c03908be11d423986250e8e344c9b6855b29ee420c4078813118e238c248848f0a5a24ec3af86110b9220dc9d8867b0db224ac47988d506821f22841c7470072018c03283772486231c841524386ee123c087813529a62112841c8df0a5a24ec2e4889d276219e433d86d9125624b44248135068a0d044694d13a012344c688907b22820a7c37993d51ee64cc434c81b120fa13a47e19343016a3c543fb82c5104e43ca7fac557278d33962508ce521063fd481e50838072117c46188bb118a22fc3ff88c7102e238c248848f27ba018c032893b0256096c81f86770d52227c2a3858511e21fd414c831102ca201a81fc6d912561c4648c88f30c861c442c24ff58b8e00e423a84730c4a1d1c81f88df11c6231c4098ff49a433484031503f92761b4c83f829f0f6a1a7a7fad3dd00c6123c690c12b280533962508d2119c233947fa81cb0c02420c45f88e312761b4c81f939d29ad420e23985590be61ed481f4d2188be1284690939f005245040e88095053e4032690c5c70072128445d88c5117e22f4463881711c6123c031852d1276160c08781270bea1b4c69086772485348601c84a10b4a53ec9ea900d1a423474841926b25463c62a7dc1cb0bce403c806867d053e1a6a921c8370a8e17e49218584a73f00e422f8473273e238447188132a22544aa69d1530f914e7e239855908ea189401c845f0a5a24ec2fa86d32a12534ca899511101e43ac463939f29f5544e7aa94e51eed534e22f93b10b5a17a42f581cb29a553eea7d829f2662539480754fba01a348468e9083039649ac2f58f1909ce13bca7d551180c6034c3fb55098da6189401c881111920194a808490872f0e5ca5795091d3d543e409922aaa1b530447088df11c622f4463881308ea11cc24880650e8e156c308947f113a4ec433d8917922e24baa3fc03928fd542e2c185f50b49542683984a129d65422545ca8b2525542640d821d8072503c22f881111922384031848f0a5a04ac10e8085233a2074a0188bf0e8e11d21cbd4af072e41caa83c5c908e50e5e250839698b31ba4935439798b20e5c74f54f780722044464806300ca123c0878377026a21148a987c90b0a15249994397819a206c01c845f1022232403180650922123c0878377026a1d7c422839722a61c542c24c599d3e117ca7b8c592a0d53de40d8039102253dc03153518de618049a8550798aa206c1cb550589de1a621cbc03910222324470806300ca123c49d810f06ee04d4422808710320e5c3fa85490179540e31295018c7a09c433454ff8b7e17aaa7bd4f701ba033c99954fd906e151c2c2535188b64d42a7dc6cb29f30abc87954f788be46740699366a9eb13bc2f554f38ed645d421a54f18052074404a54ef8ace15cc9e354e38de600ac14f863529c553b60db9292a9d753a48db94c0a9d3068404254e7a97e14b2a72c1cb27a9538e04a84870bce1a7aa70c5bf02fd537e0ac814506c90e5e01c8821103220743ff88c71026123c248910b072e018a9e2c69f0d321e049e24397821e096c1bb8135108a245444c83970522) (q (ReplayFast.packedGroup 6 0x4a12b79c027098a4412b78c62526715bbe1529132914f251c453495b92b6237ab76c17b09ce02a2b75c87111055ba6a2c92acadcf131caa856e5a4e601a2b71c03325455b860768020adbf433418456dd8ab255caa76c05328b9488e2349222a84b00340089424a7c7141c0e880c10b7e4f8ca7656db836e0304915545b8bee12a42b0812d033a476c40b884328b54fbe0c293eeadb309ecb11548d855e523299fc02d267d5b5e2df81b525695b5631a95a6ada7140425696d18c6a11fab67c6910bd15b3601384b10901510e27f9442a98b1444a6294c0ad9722ec46288bf21d6205c471809f00ca0ba429754ff8a0e53fa87fd0ff04995b0613d80332d815b269b68134aa971294aa556c7805615c4aee56c58a225302b61c02901295b0603296bf901e43ac408888121e1522ea4588c4ad7b182c29e5555808e499295ec047257a5554b0f46cf87b24e62364c6cf09d21b22b5dc509012952661c9867729315ae606081788d8b069c0d28e148d7f1afc36284f4a4eb1dd43ce47498e920c9a736ce6d24e95ade3ab80f928655ad612e86a912255ace39d96b186f21daab57c37b2b415ab61bc876cad570dd43b6568b88125a2a93dd27b12b95a568d7875ca2cb5a544a1420d8242083221bc10d06e6459421b56a99042021ab53c10f02695a961b896a38e7e53ca1d4c3a908320c02b50c7390ed55a7e3a28326ad3b0df4b4dc75122b55a6607981d687371dd41cd475d8ee21d72a98c347100654c2b4bc18b01355a568d7875cad27449c14853f38a2e4fcc96c5691810e438e8718254aa331ce4a8c54dda9ba021ab47c7b90bdd4e56019939500c95a361bf9162ad171ddc3ae5689807600f441a534f903243ac41087ff269d4ef628a93bcad0f0fa42f8568581165a0e1e296819156207ab3fc2af060d4e269c48084a2df1d5c07e916eacfb1bdcb3dc7b70d3559e63e0869a931b263c4c68020a58307dc0d892c1011e005426d80a8aaab107caaa555780ea555c9425677804a465ab3ac5b3072658649418294ace70e1c1b256718aea16aab37c0a129560bcab36c2f106e20bcab35c1bf012959a62a6858caccf06ac044566586422952b31c0730cca01c2b30c7bf0e69570e01a95c2acbf1284b08565d80a60082b2dd0eb12a959660db913eacaf04b413d8060acab2554ac4d0eb2b11594e4aa94ab05e159462fb8530abef16cc1c995f6ac9f0804060942292a7254c0bf50f7833a43da14ac677052959361c3828eac4700e425396228a6f182c29b5623ac4624eab25c3810659592609695e4ac8f0d94a1a828d00f159161248020ac87013403a546ba8d6237a964c3930cee4b22b20c0b51076214c454963f81c6059c10a83c0ac7b049c116563b801a0252ae8d1cf04b200cc04e8063021a102cae8529f86fa4a7ab1cc4ed004158de169951ea98f531c2955635807607ac04e563382a201e2b18c1e3024e08fab17c1e3084a08a2b16c6b7124f2224493562b809a126ab14d2d921ea4b42b13c1270bea090ab12c511006614bcb11d4bf00c958864708530ac3f011c29f51f7889e47da26ac4d3000a1354b0c839310b258763ff8296ac37072414d808cac330e4c0cb816c82d3141c0df93d88137079c114886510c6214c87580a10136133c0008168ac2f03140fa817aac2b0dfc1965613834648d2b08c0532191583ea9e92d0846708cc4b150f9a1f214ba412c2c510490876286821caa0b137ca82560d804e1212b05c30f080e2282b04c6110c89581e0f6920eac0b1bc427d8538ac0720744098819118e00e428980632532123ab00c5830b4557fe287852eabfb259c3ae53bd807e43ac46393bd013d57ee28482a101250bd621782f4abf316cc0c58168a5eb008c28192f4abef43a4893816b052253560f194d4abeb12a423955f3808e57c690894792aa9569e26085712b4d180e27c8602abdf474412146878a0a13bc34385f0abdb00e424852bb83064aeaaf5c47312061762af4c6090a79579e30485aaa64b17749928906abcb09ec03455e3855e0a62af0d0cd06ca112418055df8f6e1a5aab1d5630111344e2828d12aa370bac114433b86da546a09dc1130f9104ce09d833b02654fc602a93f0abbb140c24054ff837e53faaedc5190b1957662c181270b49575e4a7876aabab06940cc900caba712a40198511103220748758813013e02740329595021a102c12c95d186ee43f2ae7c02b090d57360a68102ab9700cc28894e7a9ce018aae4c1510b55571e49f85a0ab8b00e42528062ab8700dc44c55c18a8215928dcd1b9010956fe029852109314bee28f92faa443225491055bd84960f1aaddc4ad08fd56e6254852cab6f0c844f855b5896a19c2ad9c50f0daa14baad8c6012a4d56be28a954aab5b074408155ab8a2214b2ad4c1a50109569e27f847eab4b141c0e58092ab47074c08155a18e7a1daa59ac50703aa0252595ca310a5228b21d9cb3507662ae41d68abc87672cd41d783b31655567e32586cb05b2567602990ca966b2aec59483b91669566e1908c52ab170c54189958aab331ec43f94b3d839a0fd2598d599167a2cc41d68b38ab33566459a83b5165556661d883bb1651565e9789594866703e419955958952018aac9c511013d20962888033104a027aac8c6e50ce14c6618983192631563e0e6958d8f7217b2ac5c1cd08a6) (ReplayFast.packedGroup 6 0x2f2231c4630c2d20ce1888832901b0c4440648078622201aa92c5092e0553c6201875ca9bb1454aad54758c0e563aa20c5072a9d4fee01693faa7db1024a9252c58a4654aa8e2c02d2881465e0c892c4a2df141ca784ceb87be45ba65cc3e12d3931c601595dc972f140cae7433387020cca389c75123891b9e274869a8133026422f831119d61b9c14e80870e26206401987f48e2732e45cb46e781321b9c38987c119d6494c34b86d30de232e463846e7a4a61bcc675809904a6117c18886970f821b9a891c8830ffe22fc410912308ed33ae22f8311232e021c41088190ffe1fd401f8ceb050236046c953818cee0a5a94fc5f50bdd4a1e3e0869724a718944a8523b88be0c443fa972f1176060c9298476a32f0c348cb86252d21465e04c9183853a33c637995de98e32e5cb8e8cf098bb350c2974a598a0a59e20d9c44f0611026665c8a590366317467585050132322c04085bf256631c2675ccb919d519163fa880f00c906ce52c86450132094c22f8311194233cc0438821103222b43fa970d007e00cc6628d49175e12e418581250365360633b879e9a9f021c87a82969a8746f423a4ba5904219dcb0e4a598132094c22f831118ba29640438ba5104220643ff87f500662ebc5c68505010216fc96c92b31b252e9622f831117491b9e3738bae94b31bcc52c808712a2189441087ff0a0a0c3c14b867326e929661458c5d14b13426266867098e3021c6c98b75904219dc3ff879e94b302641298d49009a12e48ac81b28f3f0c3c14b46458132094c6878c910a0a02042df8c5d1a124acc6c985f3ad524b621e9c1bb27d9026604c81931a29026622f8311061e5cbc042882110321ffc874816702da026426b8298836731c40d985f307a606640d28cb287a7094c6388b75036617cc2448311061a0214686881d107a038c1e9808524e2238441088ad0a220c3c186933d08de14b411083c11a2917ce1298d810be6070465245f38f82141432281991a1a15642ff85f28c8b1f04282923b190d06ce638929100b619140d98cb9191506ce0d987130a0a350a389c253197233ca322c20f04a60d0419b83110e1e1c1c187830d0f3e19143898d0e8c8b1414300864514af16fc0da85ee8f3f0d0419b83110e1e1c1c187830d19221c4ead481a510422074456883d078a038c09c879911b2211a322c30f061a1e4c3228c912b520694b4146458c0214142df81b50bd6156468681a51972337a1e9c05b06820cdc188833f0e260c340428d0d103a20f445f80e3024e04e403c8845108e245446c83d3270211bc3228a570cb629621e9c70f0e0e0c3c1bf832d23060eac3cf8a0307a629aa5bacb751ad5350e2df87c123693436188830d2e46021265cd6a928e92dd628c960492a3021c41088752e4d094e4a8928702a2094c2648025233e0c2c5ba8ca501823434665860b243606bc65c8245253e03fa686c951250e054412984c9004a117c0d0972f006201ca37ac6f50a79094e1298951ae4a31c2129c951250e094c6c9851708be0c440a8839d1a8600fc3fc972f1052060c0d581a1223202746868cbd19e2078c227823a92a34a1c8cb8d4f073b013425b9676824b013425b915902a2009406081af279e03fc499915b073a25442c581f502492546026893312a243743b3849ca59f1fe4414528784a6364c22f8311176e00cc3fc8829269944e6012928684a7094c62e82811a9d317622f83112e1d094e22f83112e1e117c1888253174b2e94373c03329b9094e62e84c72192117c18880310fea21b418686e70c96199c337862504e2094a65cc1af03f25ae4208823e98bb35ac8cb92cf2e4a32e41408c5c997335ac8cb92cf2e6244e422f8031009a5cbc0d08cb8a32f144422f8311007e128c3fa972f1176237c23985d30a5944e696780252272465ab98d2cf22725cc4018921aae63117c18894dca59f44e422f831129ba00c401f803321922e928cfc1952a6a467cb995139ae625ce40ca81a70306128422f8311259e5cec23985590ba656ac47087f7007e5cdcb9a802522715cee18888bb0fea00fc25b8d4ea59f5cc4b9c81a1032a069c2508cbd18c6326cb6e92ceae73117c18894dd007e00cc25a8ba4ae63117cb98972f00662edab98d73109425ce4a74927111c25b1425b8d42ae73128422f919d010a5c942ac881921d25cccb9a9737259e12dc65c5737896e3172967c02502924b3ab9ac4b7192d5cce188830f26515cc622f803f2e5f0c449b35187a30e1b1ab96c8bb08e95cae0fc844388860902b94c311061a069c074533da67a5c9a9bdc0c102fe4a4c20d80250292585c9bd572586220c3496885612e49466e8cd92d0ae4f0c3412a5725834e5c8e925881ca57711cc95d8084ae43117c8ce571f82da32b2b8ec51108be0c4401984a90a5e2004473571b907e001ab8cc311061a158407451cb8056472a902c1bb24095c5e25892bead531ffcb5457158a0648cab89c30d23c95c46186824cae1b0c3c186819f2e195c3e01f94dcae1b10bc1e05475861e51d2b85c0392b29557eaaf94c0ae13143425395ecaaa313e42fe9550ae0f14143e082072e0b16fc0e085f08a5746f4295439d83660e740fc8178ae070a840485701839e4f62b7fc4fb0df214e290dc02524355bf615d912cadf750d403b56f9aca25bde8db94e8a31f011c8c756f583fa)))) (q (q (ReplayFast.packedGroup 6 0x324465e8c631b0206840dc82912e2235e417382e90dba2b6c57283c915d132460f9808710421ffc43a830f061a31561488b9d85d209323cfc08724e2238441087ff10ea0c3c6b18b7922120a44b89971109a2362c5d782e9050214bc2518d48829f053c5ce8cf708be0c4404388190fea00c487488210ffe0c3c9328c5119221e7c6c084d72e3d314622f8311010e20643fa803110421ffc18781f7018e029a5cec45f0622028c04388190fea00c441087ff061e0a7462a8c5103ee4e8414884e725a9053e051809906820c4419f833d061e117c0438821103249c43ff87f511c2053c62a958f053a33148cf879f1b020a4464d84d1059654ec2fb95b9101622320a7ccf7186a02640438821198a348c22f831110321fd493888e1103a22fc45687ff061e0c345ce83c5078235ac0a78bb7095257d42e8852d09a21e7a0a7cd23006201fc1a08337067e0cf4383808300b6053c28584e51a1e1dac50081e1018200940108d4f2982332a6a7c4a1220d343e4a1894f008a2014a9d843a973b021c93888e110421ffc1879077196658142fb82972aaa1344adc8b9c998b22b43ff870f067e0cf4383830f061a343c662819f078a360414882cb0f3223644454c3581460a7467b40a38132028c61a4ca1836a07dc8a680150151028e92980a2992332848cf81ab1921328668781931941028e05184fb222219cc5bc4d238356578c6594d0d8eaa0534a194cf38b864e8a678c0472435337e27785ee8147494c0514cdb861e44241488cdb1a45322e2828311061e337c6788c8b0326021441088190ffe43a40b684d70f3d33c60af81b50b7e33c40d293af1a1914ce23991bd0a65312e8cf97251895336e15790d898a33144b928cf2990f321c8cf8ca4990f0c44186845f010e208440c88750fea5c4c1268031175e09c49334c559916467c6794b79861e353a051c6ef014507ce665830f29d2208493887ff11c24a24b2840a381460264a8286970f26577c6438b7916e607cc66d907696f32de48cf972519b631549d08c9099b70c3c1868cda99e3322c9d08c5083e70c3c1868b7303e632cc66dc1ab2d09321e18785050d3219cc6a74b79861e0c346878087104222b41e281a5032631ac9d08ca096eb01fc90281bb2c9d2dce6878cf3198a2dbeb869681010d07cea7481a10bee07cc40f84a929d6221c26785dc83e75c948cf8341066e0cfc19e845f29d206842fb881f24e25cbc43488e12a76202c022885f108a07cc09b822481471bcc929809901461a5c5b9809901462dbcb414b738f6a30c25b7d25319e12dae44488e694d354f404240a38de6028a3d5c4db09d21a7221fd1d12681047e3b3812106c9028e0518311061e117c0438a2910321fd4018811f060a44bc2089286823f021c41087ff061e031e15782908147028c185811f018e2dac28287c114b21a5c27484ef0c4a48ecae780310bde44bc157860719b5031e051830b018e0c0c18280a7050610fc227804f16de5782063c0a30616047c534830f061a11b404182af059a0b3c66d844f061209c40638b790cee0a64b75824c818f113c184807f219a013c05484db09ca13a434d86990f7a1eac31687350492031c010802f038a052c11d4b6b86162dac1818305087e113c5b78cc5219a467c0ff8c8696d70c2c15782cf19b6113c0fd81f7061243345b5919f16e5028e18780a30a0a1f0452c869709d219cc2778625224648ec01895dc81470c2c08f845f01464decb978031014e02a415784e916e9028e05180a588a20c12051c0a5014643d626396fe8147028c05282cf03c60c2c3db84510d2e0c2432d866309361fac87a87632cf707fc866411f85a6148c33e956d24ca1b3418180ad023e108c86656798fb20c02b02c30f1a4619dc6a7538f8c964e3a9bdc30b2c0a4dec0d085c32a0a17045b99190ab9f060c99e50f586220c3c9bd8085103249c487488e102ce328464d953b192d336e18795cf19b52dd6b3d84df0a0a43d4b028b75010958169bd8183034206649498c6aa1eb0c3c6c590f529d1578e0cf81a11a1d563e643919f19892b7e56f8adb0d562b2a9bdc1a1030e3282224c44906114a1e187830d09b613a434d890f19722ca25b3c51d0996581209fc13f24d129a6379809914d22d9c9438c1f06220c2c22f89512cf2021c3128183032606940cf88192a0a30446058c150fea00c49bd4a698de64a1c534958ea1eb43d41484a698a0a016c1728337067e0c3c186828b2d3a0c0c1848681059e0e8c50b8a4d04fe32e443e8a6914d6253cb5052878de64a1cac755ddabc644baac7c6f32bba563c04c96912d075a0c60f5691abba563cb48814f09d25a7634d830f061a0a2c1818309059e32e44878a4cabbb0264aee4a5f947a1ac452f56918132136cac795dd029e307c3799683835659e60428821115a0c3c1868951078a586631295978f261a5a0a7d725233e0c3c023814f225e19dc1579596abbb30c4aaa8d8b2d523602ac7c6f30516563aae7c6772b2f5aa414c414f808e02a4aaa830b16f231fc0a78cacab1f0c3c1868a2706120f2451452c9832e4b22980c5152601507e260941e90ef062c43b555b85da5a9221bc215086d4fce16293f2aa771434a9d554f8952565aa6bc50529ad552e28a954aaa5716ccb0c55098e761daaa71c50929c54e3e16995088c2f117c9c740bd8622) (q (ReplayFast.packedGroup 6 0x499e266923ca3e3318c7638023008e01fc266923d00e647c44c382850a16148c8f3943524ce1b54863526784e214bc53f88e50cc2197444a8a7b150229f4178869f0c220abc12e8943014e245421186430d622a0a625c4cd1895494e011850727b202440ea82a4a3f347e4178523b839e02328f8c023008e01fc625898723cd47462668a2ca37f160c2d351bd8b4e18f4a1551ab8da634228cfc4cd2aad1ade31e86b6a24713348ac5111899a5bea882c7b923e14366472907d924a1ade33b86b6a013062491a4c6398c64024574907d175a12946a3507d8952128c5d44ae98a422ba2804cc631aee1d9c3b284a1008e12742518d5a9f57062c09680b527053d760c291aa9eab1ffc43a825105d20a4a6bcc5b31af13d16157951e98c7318c6b984a909462ee46ab804700fe119c8f3802317f1030e05f80c30b19362e92c81b70a0e16fc8b7968727c535e60c585da9ac7428c2528e32992f325c2ff87a50f62462ca7f4d4f8a0e59aa631cc6321753526a1a85aa9a4700940a88d0f818206e40804cf7850a19343374cdf838217fcac64cdb86420f1a662c0c5030132ce2df85f098c7318c25190ae98c7318c85d4cad885e0e4c17996931121329606081b70201326e2df817c992f141c0df8c918bfe309a631cc63095238fa645d45f09e9321e4b195592a3d318e25085211896014c24d863d2c223a54765850f0daa19dc15b962d22111ade15b86b698a3105422e4c4b808e008caf84c35836e5ae2618cc270bd61efc9454c2d984e1ec49454c278bde17b42b9928a983f19f49c74b758b7e2dd260dc5bf285130560cf81a51eb5304616780ad082a0c12426c84d182206640d38faa982321347a28f4c9817067c0d59026974b502485c4b9d833e29625c6c44f07f12dfe26f84ef0d352de69a2835f16e701449554b6f80a6258c0fd92aa95d31d943b38053093d2b96572819303563fb2572cfc9032a41f2343c5050d2e1a1c34e4adb833e41e252cca590356069c7aa4a59a01206947ae4953a01e06ac8194951832606946e4493183ee16fc0da914d02fa005444792fe915f064c1c98ba50115223e16781fd014d22362d98dea90a34db4428931091171154144830890f70524934485d853a202e3e086968ff7372c30b8dfa8f3f52cc29747158a1e1434812470f8a0a1f0466f86f88e0f1d9424f46f9853a2962373c505276d14fe282869509de17a21a0c505295d0cfe26d86e6867b144ca9c43378182501494942cb824e09c403441f38b663f8a0d6c047004a44120b7c5dd0bc2133c237852c82730c4c18a83f681470c6418a817e813302a40ff92aa808b021c4108875008a026409c8c2d01462544b8997110c4a2dfc13886f1099619c209cc0a3008a0264187808710421ffc5bc82911b0213446c9808724e2238441088752e265c445bf82e90502309c063c4a30a5d028e02280a30132306c14e8c1f018e30b427d8139030606ac0cf8193034a30c460a8c11181618142df80c12e56254a0b6c90f02fd04e602280991836031c61686f909f6028c14e8c1f061e0c34045933d104218943ff88ad052e0f14073c67326bd031e04c8341066e0c4419f833d061e0c3422f808712a2208440c92710ffe1fd447082970522360407384d1059611bc297888f12621b62022c45f0622021c40c87f5006220843ff80c7008a04e417280a301060a8a0a7c4a32ae104e60a787b5029e011409c8c8b0a0a021c41087ff10ea0c3c14b86730de65c9c31286948273021c41088ad0ffe01140a785050b8e026419f833d061e0a5c1488d8109a20b2c446888b11b205b43da813882db1c3c383830f061a32f483b819f0f320f1209cc8af010e49c4470845f062220643fa85c70e2a0d0419b833f0e0e0c3404180e70ab204e42fa85e90bda16fc0eb80cd0ac904e629695b90946202a073c087103a22fc41088752ae657d425187fb10f609fc1264045829e14fc0e68c350f820eac282809906220c3c22f8087104220643ff90e90fea00c45bc82911b02134426b8673055e07cc073955d008a128c0b68cad28ba325a073c311061e35e464d90d903c605ba022c45f0622021c40c87f5041e0d0419b833f2aba12a4251880b008a21744228139010e5574157845f062220643fa803124e2238440e883d21d2208443a85c7061e0c344a8971108de0ba40738531035a17d40b785ef03c6139c057453f829e1f042828311061e021c41088190ffe43a45bc8d8109a2135c339853f02da07cc65691bf12a107ce0e081f28a7f0c3c04388210ffe053c28287c105220abc61a8b790ce6135c2688d8108be0c4440c87f5006249c447090e910ea0c340c181f30f3e2e7429f479f997a061c64d453f86220c3c29885f50bde139c05781e302de32920f9c08724e2238440e88bf0f8214142df97050bde15642fa84770c4a1a5436985310dba35e20a7c14f08be0c4404388190fea00c441087ff018f0c3c063853e829f07cc0a7879f18a2321c62541f3829e2b6c0f98cbd16de41da0f9c2e516e6348c22f8311010e20643fa803124e2238440f8869104222b43ff830f061a2de414884d115ca0f0417581f295cb0c3c1488cb319b617dcb2881e32a352b6e043927111c220843ff8875029e1e7c8cf8adb2b1e326ca9d91092e26325c656828117192b6eb92808710421ffc43a830f061a) (ReplayFast.packedGroup 6 0x1cabbbc04d09391efe3d687bf25161cd42b38587255a155c00a8498a5f34be49b657758c0a13e42f757738ec61b22bb8c6012d49573e2fa95aaa7af05340e385752b9e5c9a259c4b327ad5dbe6e986171c6105b6006816caedb0aac445576b8606113c1555769810e49cc9ef57678c4a4f2abb2c7630fe15d8e288879eaec318948cd575d8776289aba7c6fd0a3e192cbae95692e9e4332bafc60d2ea61fca9a3d347010d5d7637e9750aeb71fc43f997598efe10843e9575799e60602375c4f90dd5590e25c9642aeab4a446e25753ae961d3433857518c9619baba7c2d10fa21b22ba6d4b7047d5d2e338866f0c3218eaba4c1e3047d5d1e3258668a6bb0e4c0c9969326b94aee93888bd257559fe138967e8c1f1bf43079250ae8b139426e853aa31715cc8c5574380a61262ba0c5e90bde15640c19720ae7f1becaf4573d8b7e07042f7573b8df619c2b9ccddb0ac238f2165c6fb0c120b2a9f2c1bb0b7e4f92659c1bb196535365748d4cae6f143c3cf56e584f65b9404357358716306ab99c193030e4032ac6c1d32b1916d62d985b4ae6318343f857278c0215d42f643cf879e243ab92c83311ad5c8e0a68601038e17b411f8cb902055c7e1c69100a71f4e3c031571d86fa28aab89d28d23655c462c685a6ae1f0c4c082558f8b1a1682a1cc5bf030150a6a1c8104889742ec831844b28521b54251958eae1b25843e35671aa3e0abc89653e3894612a4715507d82a259c22dcc0b7016a16e2225d429095238fc9f190c70a1e112ca1493e3010e5c3486384a10a42011c24d863d20fa2082b86c44b010e20843ff93e32852128c88490b2a7c750a425193e2859716ac1658670a867021cab98819103a1564a1957038c7a5c22a14d42920c55a960e685eca853112cb52970329da50a2b81ce3f272642bab7dc37d06c950a6043927111c250a2b76c5830b415a962258083099a0a9c516569da50a01e2b43c6250ce15a160f191a0ad0352ccab8554380a6148424d94c9aa3e09ac64343298652040a960d4c925810a561c98294a31f0534631c1c301fd112e22590ba8d7b1af436186688897318c763844b2a86128c25484a1231e002401196811c55216eb54885b2621463eaa184a3095212848c78e2b00a65a0629089632a3e126c0fe91dcaa8712a425184a12d0a008c8c7444b98c63b1c22596809ab71564afa444b8896418a481d36d12065aa2681c1e312c5112e2258d030052356aa64c009001a07dc0d896ec9ab73e7c863827b0daa56ccb1188e111c642bc45e88132bea4db403490c101ba12d40e589f69a07112c22f91fd258243048638fef0a1e56cc33b94c8889702ac96285232d0e002401480a903c607dc6ad8d0319fe3eec7b694df087e2144225905e9ab75a9405592c50d425bec369969d2b4a0a94ac595432e06537c01c8ae91ab55c0e05592c500b6550c093815929be553c14787650c4a19a2aa1c1cb0c02550ab7dd6d92b1d5a1eb439062ad5316cc2b081910bb55a1e8fe92c12d0e1b4cb4e96a581564b142918d911b1e3fbca6f843f0c1a1164121824503c6070c4288f9ead3b02ac96285231b123614a6f843f0c1a1164a76834f0fe247b412287cd03921f0c8a3871f2d231634a8a5687adb24f8ab40cc632d023b1a865c0532196547ab42d4ed1c595a0e15b867725d5112ead286010396091422582a4ad0338fcb35c0232c9f13348c75649a50a050c03c560591f2213cb645155925e4554b6454fb807253ec03254339026231ca1954fbaa721244b85810f29f557de8878811101e22f446395f52a721564af8c5832a29030e0619514abcb12d42d5452b8a564db2af1d6b706621d442f655e18f721fcaaeec72b0fa5576614284cd023e16a2ae7d69b020556b620982da98c7318c85d522f831204b4190922ea8c3117c463947f106d509e47b813aa207157c2ad9102a3e304b49b68561033a51828a7d36d229e3eaa631d1f118c6509c76345b98b72235a8e6c8e12399568e15786c8ab3b04b4aa7551b832e57daa13d42720c5517e2ff85a4a84f40d471f945f284d52be3728668a84f52bcad9951b284e42baaacc0d9049952be47094af09122204884958ea95f238c4099558a8bf38fca2f95b32a3652baac7d3e3218d546e863848927c552bea5788c5102e5562a57d51b08be57d42ac95591022203c437827b295e0a948b78f9ea95f093418d81d51f3e00a408380b1295d556688790aeaa37117c09695e51022203c43788bd2bea09eca8d555786420932a8dc24d01b252be3fa8039215d517e472889528be1b54a32c2b704f60bc2a2fc8e1117a57d42ac88e3102621bca2f827b049a01a418d8127025a56b47d1545fa8be53b447088bd2bea1564471881310de51948b7827b049a01a418d81272b460a92a32d10f1f19517e47188132c9150cea9c95d92e1550a6ad990c6a84f54ec8605405831208b29f1d4ed215d4ede13c81e5026d23b62a088ed2b814ebe2878e40a74710bc15b82f2a71f034c3fa5383836e509a9bdc42f14554d16290959ca1971484643826b21954d068a98584a4a717fc3f951f1a3e235dc8f88c631d8e2ba46ad8cd9008e494a99ec7c30fd5494e28692531b12557c89c8c7ca5ff011c89c51f1a3e242ea625c52318954b561ad9464a50f10541f1845c818b031401052698bee41728f8d1f120c5))) (q (ReplayFast.packedGroup 6 0x2dfcb6e85f084a702f4419825283670a2c379829d036520ce043881d117e11d4312828b0de634223dec29d0d2e1ef49e244298f2a235449586d884a7094cbce8dc487ab06840d58ef284a702f476e86f3008a033422f82e5010e55cc4108819103a22b48748813117e11d4312874707aa2cdc1298dc1185e3ca477c8f330072442c0d0855b00c609c41bb812b167641dc313824b04ea4d9c61c8807106620c446b84290f2a0f1a61cc1a1115e4d741c9913503d24b4a59dc29d0d2e27b41f3830884a755cc043881d117e11d43a3927111c2204c40c88c704a63bf4a9d8f2c84a7370c795821d04a52cde79a808724e2238476e8f391dfa30dc61d84b52982143cba78f4087ab02f479a83d5041e55cc043881d117e11d43a388131032231c76e80cd04a63714043927111c2207445f8475102620644639573008a3cb461c95de95431434a1944338cea440a129cdc31e561434885970b2a720ddcae0810f04a50f5676e8dc5029a12d402283d51e2e3ce40d58c3928be3bac0d789f687ab083c043881d117e11d431295730ab2206437980cd08be0b941d5829d038a113c34b8aa102062cec1ea8373166e0ff421988b5109204d401a810b0fe9577eab8850d2e1253ec3519460a8bf0654ab9855b010e207445f84750e8e204c40c90e910421ffc9ae952b0726000405c92d3052e018c8d8840b0cf6184c1bb825922013b762e380872ae6206440e92710ab2231c40997351dba517c7968f35043a3712902c5051836481420d95dea8bf3be46dc8ef72e16143409395390b06517a76ed7350de6021c40e88bf08ea189442e88210ffe3c5c25a8edd1e2e14140cf89f703763bac1c98a63052e452c33986949dbb021c41087ff1832305c76e974f1e015cd63798087103a22fc23a8625038e535aaefc85d0746243c3408694985730a461587349dbb22bc9c097351db9572614e95dea7cf13bc2f848e98a1e3d0205ec0bd11d20a2cbda93e6a543189495053e78516021cab98819103a49c42ac88c7117e238423a86252b921334891804d27ce4292ba4c087103a22fc23a8819118e43acab997dd2ec546ae043881d117e11d4312828b235543f614597bc9ab343ac46397dc9a3f104418348e9817a0a2cbda8f3711d20a2c0438819103a49c446388bf11c211d4be58625099a448c3358031009a18f42488f2e91d3143c2868f4305023cba0b1c0872f36574a05ec0bd2f3a38fa0b0c10d081643f205ecf3f017a38fc066808702c25e6c85d416199a640ac66b95d2817b38fc10780cd08be5da4043803310322074ab990eb21d2204c45f956b08ea09c41bb862502c25cbc0b188e92fca096468f8d75216e156c3fa810b026a211444c80bd080a102c9694d1f903a204cab582711032231c107846d2ba61d7ca6e8d59096a116cbaf48e9903a22fc23a874706ee206410780cd08be171c3fa854502160b062b2825391d204d20b1d573010e207445f84750e8e5da4409956b06ee2064875803308be1b4c3749763217e35d428b82750c4e473c04e87f5059204342a28347106220cc46d81630cea20da0b0c087103a22fc23a86252ed2204cab5837704e255cc93888e1103243ac0938033041e033422f818302c25d24bf2825904a6113c68f8d751ae242dc0ca855b05821fd408594ba9a3f1444ad597d10139094e40e88bf08ea1894409956b04e2206446386690ce218f4a6e97e70356094c68f95d320ed5f9e25a90aaafcb473c87985110a2e4294ba390beae9315640938183020649c4470881921d600cc85d85112b56557404e85f519725d220b0d769010e2074409956b06ee206487595730066117c36986e92ec642fc6ba8d710a2e09d48e7809d0fea0b24086854502c252eabf1c1af01fd5f8631292f0a077541481d55c9ab9256aabefc4b909315f76bd697c6afb7209c87588bd11be11cc2e995aaab2f565c0b757d98c4a577abebc2170bb95f5625a8f2eafa71e8c39a57d18bea5d22be7c4510f6e1fcaabcd56b291a473a87dc0332ad61444abc809f04e243eabe6c2af06055f2e36986e92bfe3d0a9a5c6f32695202e379880aa7cf4f9ca6e57c98c4a3422ad1c63d2b455f1ea6e95af290643ccbe2c25d1226509c48e57c3882e1b32b19c4cd2c655f06b438474af7f0aac18157bb8c4a5eeabdec04d2245305660a9076ae1f0c64b8755c98bea1334ae44539899214e2bddc6fd1a11035606a808aa35746acbb157b988a20c22bdbc7012bd15ed62649632af671d9433755e188a25782bd8d6f72d895ebe37f851d24dd5eb687986a929b95eae0d081991ba95ea66e186171b695cee263973aaf4f433418157a5a1a219a2bd1d0cd0ce15cfe263973ea7c3481460d93e119655e863c983c68597131c165579f821e500abcec087103a204c26395730ab24f2c31282caadf70c4cb7d579b810e49c4470881921d61444bb4920f042e56aabccd7351bcd5e5e4638818af2b1bf41804f47844a3d1c04257938dfa19a2bc8d13b0fe145168a283c6af1f1bf4338430188a20c02adac2712b695e3608a815caf170c14a5b824107da0aaabb5d6eb04a14b6ebb592daa67b1c64391876326795e260fb8180af0f1bf41834ca18b8a13d2498cca109b624c2bc2cb8f26ba2e7abc1c00101d15e069a78086aeff230441f80eaaefb18ec336577b8642289abbcc017001e) (q (ReplayFast.packedGroup 6 0x1bf4ba5526daa7a021a5cec689173a1bf414580832f7d2e76250828b2aaa0b3437e8adfaf6649e2344c4a1008e0a2c03a801100f206b4948955500fe1bcc56f852112c6547cba1841f022a0b340ad85930b2a081c3388b9d0a0a16fc27a86890bd12e765ce808303c24d5c17c89ec973b29645ce81a124d92b7e37984a10516011c56f85052b6a44bc27387b51a2617fc68485590bde189423b8183264d56d614586f32f665554ada55e7860656d6166927895bf12840d68083252207843798047051601d40068079024e55540ad8147065a56d489780a706060c1c27381e3082a10941038d0902fe189434891290fd217d456f84a3182a022c40f8869044e3d6c8cd902695bf020c0f095e7203e41c47c490ad0642067c56f55e7a3363e2aadac4a12f660b3416783650e62434433586252b6a128caeacd6523363192adacd4b2336317aabfc18103bd0f561ea8efb033e3c524a8c9511bc206346e7416b82d655e626b8296a0f719ec41b4fc79f8e064c0d58fea9f8f3f1c0ca907aaa975ccc7e3819f1f5d517e01993dca8af57547b0819f1eed495e2b38556a19f079c86795f8a3eb47d40cf81ab206147d680681a120f53c6683b819f205538a62ac91f498ef0a740f04b378b66177a419d36d1182221c41f856110a202d4b5481e32c4e0392343c335144d180e23a84730c4a156434344b38de65f3a1a0cc77010d0b2e2869528819f0b2c41980ce85970d0406780bd0596180c2598e292ae617cc59b97389c53117c78c957289670b2c0678341017a12cc2f98ddb166f131c28d96fe8967021c40e88bf08ea18944098819118e43acab986f3008a5da4ab58b3704e217cc7d084b31f150b2e1a080bd010e55cc40e8559102622fc23a86250c060b2cbd44603819e0d04043881d117e11d431295730ab21bcc2fe8c38868b0c845964341819e1bcc05e8087103a22fc23a8625068a0d04301976f0a0a17cc6718e368c070d041a29573017a117c78c8f92868b021c41087ff019e011405e82e506825d241a2860328ae185c5d88bb51c5212d4ba79256a8af0d146eb4603810e49c447095ab0bea207445f84750c4a55cc2ac86f318710d16ab9845f1e320d121a0c6030c2e0d0479c5433aa0a344a1a0d573010e207445f84750c4a156406786f306810176126800100ba038aa13c62525131bcc63d51abaae6156480ec7b50c0e14fa78cd01d010d31ee3da86968c0702f476b40cf819e0a2c30186ff0996212e043881d117e5f02301c0bd019e180c145884b1f3e46ac81581992f764f2263bc81d117e5f2423a484ba522033a301ced90c063cdc37f84cb0a7a185c2fe8f3a8c074a4477f81990516474c93893c911c2189426697cb0ce1033e71f80bd10963cfc63b86ff0066117c7cf940f0c2e40c426385fd0c064a240c180cf2dd131de01980bd18ee503ca13902a98ef31dc7ca8c7b02c5212e30780bd1096117c04395731032207440994331c6a3c647ca5433841e38fca13c0872ae62074409881908be00cc9c78c7718f6574a425c0bd1db2371c79b884b2f96021c40e8813117e11d431294272e1601a4ada8f2ea84f185c79d86012ae61564093931315425f52944d19d010a407640e881310323c66019938e819f00cc22f88c5102e4f7c06788009afb116c9ab484b8c2e3cec6218c3f11c2238c93888bd102656a404284731e32060c06e85592ee25c2caca86011e5e00c495684b5093619243df42538b6220da05ec253106602f2129c0bd04a6212c6be84c7010e20843ff86e1203944d696c8deea03b4b647204d7d9096094cbb481272ae62cee2ac84c72bcd2cdeab583770a2a552caf6948321e61d84087825b0816509c1a3484b817a094c0668b37109635f47198d7d0de60114bb4808710322074ab988c7102622fcab584750e8e407414e9077181644d459d928928661e5485185152a9657b40878611220550ce0438271104222b4ade9457269d4a2681390a10256500caa55135810e207445f84750c4a204cada956aa03b021c40e88bf08ea1894409956b04e2207c443881921d65da437995790d2e28b418184cf0a2a1e4c25a82af203a4284abf81a12fad35f6379804505ca021cba48821103a49c43ff88bf11c211d431283451afa12d451692890cfa44d2944d2572d8a4b647005257a5b238f26becdf72f6238a21a2d79b0689212e05e8253109635f4ab95135ae8e0bdc9184d7d9afa05342ac80871032231c7948e272be256ba794c14d1dbb12d49894d7d841e1bcc02280cd2ed2021c40c881d21d6231c40988bf2ad611d43128d7d1676058428a90a29afb09c410797471afa058428b90bc82c30ddc01991cf013a09640b04d7da69a35f26a2c033239e027412c840b11312cee3af94dd1a89212e10780bd04a6011406682e52e920d14ab98559029a4c4c25a8e2a8e1311d4352c62523050d16ab98087103a22fc23a874710262064875851123765d8c22f97692ad6058c8e78377068a1c2409a884b108e24b48bf85650b921b643528836966f094c05e8b3b2ece2cdc3798083240a3b7483b9257010e208440c87ff21d643a47948de71bf20e4c0f39289219e059a794c5050de61ed434a867d269a42f276ec6f30a2246ecab985f50ab230e63da853e96775d9c05e86f3240a2cdcab9855927ae4704b914b378a0a1bcc14e81d30f82) (ReplayFast.packedGroup 6 0x3540d6807f175637e471a8dab0d4a41dc2b7c7c103a60a7428286f310161be45bf833f0c5a18cc27685f10ade1b9a352c1ad033e022c41087ff115e5e649c040d5a11e0354b4384a500725d9c6338c15094a1a9473191f11d711a9625295f90d4a4f2260ac4a5182a319e7ad8e850c2e409a60ad077094a30547318eb9025a066c400c3210ac25dfc9b640d5a11e1184b4384a500725d9c633829d197a3d6c742880b0c4a11d446288231002035488e4cbd8f820a7403f8cbd1cc62fb4379880b0df20cfc316863309da1b9c01c84a508c2330473980b50fea203c9ee4cc18f8214142b39704997b1294a5c8f9298cf00e4252851308c241dc6338f5b197e32f46608e85034a022c4108819103a1ffc46388bf2bda11d4239863f0c5219dc9b388af106e034c7d485ad0719319e60a8e6308c200e483b812d153602d473985bf0de60c845f68bef17d61294289911d0c4a18a4313838d1106204c465806711b75404af6438d86424e04a04838b071a0e5415f88da95375c6c87148db835a02c405b80b30302236c0ff8201106243341b3827d065a057454d4c15a0ee00e42528461182a01149b391ff115e4f248ce94b90a8a208440c86290c4e319c3ff88c727020cf41ca81112e495d9e8158ebd281e3e52b3dc3050606029c20a967aa91b21d43ff824d291a5022bafca272c96275aba1c3931f995cce190970793e2592c4e956ff87264e02b79c0390dfa16842d58583024e125403096cf8c7a09c433754258a0e01fca3785bf037e5092b43c1ad1c6555462639550ac5b1bf4b4355d58ea20cd29bec02726f906b602396f3035a01ec69e5555836e4b9a0d6c1ad00fe011caaa95b588ca009c8f3555580f634e2a4dc1f70152518e2738180a7eb130cb3b41ada5fe06b29dfc31f27e926b601384c3135948ee33b962d2811484627484db277d26b6a1a8072845726b412589b2835b06b411550e3833648da63ec2af281108ae94880472de601ec115909a95b70c8412a422b85161bccb9980472de6575403d84cd00f2049ca1a82cd014e0c0c18381e3053a1094684862521c63aa463e8087103e21a411582230bea17dc0c1939d15b5438e7528f7d17a241da224c29d089131f67ab900517a3069419090e3011521fe14d923a90fb0a2c8ab46b598fa31e41b2407b80f606b6145926680f706b4763929100f5095e5e88bcf06c9089e266866e81c3518ca04407ba5fe095c250807b0a3a5bfa03dc257094201ec0709211059e0b341579553035a555414586f32f6601e4a1a8bcd180e2fcc33894090ac2189444188bf08ed038612b84a12aa606b414586f32f6601e4b9980e1059a2fe4a1a40e1835a554c12b84a10a42011c1458075001a01e40a381270de65ccc43e955510fe11b48be84e700f6029c181830703c6081c14e842503c234240bf86250d220e2c9a993810fd2220c44285f510e222fc43480e1044d01ee12b84a12aa606b402385050d6a484405482cd059e526c574828b00f65d0c0a394350b2a164c1038bed0de619c42df96cf2c4d526e25095b48d6b095c2509553035a11b4aaa850b09ce13a4290917d10fa21fcada80470d6a029a540c83f10e521fe75f84a31d6d1ad633b81e30a0a128414586f300f20c1c37c8127084a17fc3da8d131a1217bc3f485590cde18940c187c508ee18f446188c110ea249443482550d6a089c190852920ed21f673184a31cc1095e12b851d09925bfa13fc5f71d11095e0d6955304ae3aecaaa8ec910fa0abc13f8e6690fb06b4aa98e67035a554c12b8e891d8217dc2b0819d014a0a2c26681e100f22bbc2cd8aec84ff3b0433b829310fe4db212bc25724220abcaa981ad2aaa0a2c37984cd0ce2526c312970684af1bcc14585212aaa016c17284cd2f66342431292792922447412b836b04fe21f44a794691501526e37c885d0ce61894a4d407b896e01eab9ec28b28f95cd6b258078ae0f11d443f9706ae67011c16780a7082a0c1ab83d409223a39ac1908ea0adef06347e141ad88da57540d656e989925542aeac4cb2ba959863b385a4ac3f0e2419a871b0ea24b8aa1bc607048922de45b819303563d3209fc13f286d1c3e0e9870eabcf5274b4d869686830a741a047ef8bfe1ed43f74a7badee54ea052c29d0dee0292425c5751a2506b626681ac8d131b4c3cf43418dee5ee2137c7c12e7906b6948828b0d1211b40d682cd059e09bc379884a84df01e4b74943506261c84398863b14f6286c1258a50835b0a2c34481ad0de60d020d6c1ad04de3e7a883c3d902fd09be236828b2dd21a24023912f0a16547c03c8127220e40d4857826f008e44bc6c7850b014e50d420a83070da61e7c85d426f8332022c40e88bf08ea20f440c88c704de18f4248800101c6092c50d468988da128434495d5ac3e0b3428e96ff2aaa0a2c37f80792dd214f493c85952e8554f63d696608d131a24250828b00f206b4948846d008e056c0a395e715d214844b1951f2e864aac20f85930b2a54f414e86f32e0e19c431295d52c4f2cac51a55e789420a2c34495552c4e0a7437997b32bcd589e250828b00f211b4aaa9627059a0b3cb7494350e421cc4868863b0dfa19aab74c7650e321c94bbe56278d1211441459786abf306645cec1a11f211a26250828b00f211b43448b9d15d2258ca8f82cd083e0a2ca1a953d8e42))))) (q (q (q (ReplayFast.packedGroup 6 0x23c45f8474b97aa1d2c1928ec7035a36bc73380390946144c096955f27ba553c408880f1026189445e88c711c657d4b84833d0a5a156431e85830bea2fba60ac0390946238446f88e3117a231c40984752e12540c0324bef8de606b433485a5051205741ab83630a7e3b025eac74b064a128c74586f317b2396c5ea8bef182a39fc190911d1a43189429fc5ff0f6a141429f94ef0d2930563798bd917aa30525f7c1ad1b42128c72d8e8726da230c45d88bf0ffe231c4719709248624ea3a5c3250e962b5c53d84a3035a144c244879f010e46ec369881d0bea22fc23a86251c7e55cc2ac81ad1bae06b40cc8c390d4257240f08b952b6e385256bca7b0ff7128c40d821c8e970c943a587fa84df141413747fb835a128c6ff86f30a261fec550d573010e46ec2ac881d0bea22fc3da84751217189429f474b8946144c8dd85f51541172e9978c66864b2fbc56b8d671e320c9424486a11d162f6472d8bd518ce32f42b88e7f03c23a1c19081a91a410c9625380390a26118404391b10f3e206440e9271104609c413e86d3118e204c41e88e12e120cf4031852d0c7a1d7c31f86a3021e23742a3858511f223dc479884f129a242c09a876d0bf2172c2d885c92e52235c192874b0c4a19ae260866a9e3306b48a684a70072130478c93dd00ca39a413892798de6481631a86709e33130425385130d42203c40988c711c65c24a60863d1e323b0c37986350ccd3c662608f18a29b129c01c851329d6021ca5c879f2362206493886d304e2231c47097090a5a18f42fa84c10cd6580c31a85711f35449631a95c89acf359c814503b816a4d9a6b3cd671d753ea64a3869e9e3315c42ff86fd0b56168408c815d06960e149ab4d679f262fbc56b8d67025a57e401c851308c21a840458819103a231c40993dd00c2128413887f50162119424481ad00fe1bf4bd986710cde49e431e835f069a0144133849502ba00842c1847d0b4d359e7c981990072022c40e881327ba12842b8808b103a204c40c88c70a2617fcb794b95866a1d5478c4ad797de5a1c6b38ad7035a2e545c98cc1197a372c6d08dfb034e122435081e11f5237ca56bccc1035a2b5c5be8b7b197a36b46ce819d09121a840f08da51f530c84690c6350de63c644f84ad795ae2e2e31a918295af06b4bd5808524e2238428984890d4207845c594c12ae2375470a86d30642130431a8f1915ad2e2e0d684a12f56021440f88870a02122435086350de6319c78c85591a4214a47d48b8b1baa2e1c2f0932d26bd3ea62ac86f30ce2199c14186550cfe1a543c989f10bc20c8470a4f19866a0cb41bf86690e3a0d3432a4d6797de5b546604d218dfa27fa660c1ad1c7d32f628086350de6319c2b487bc98cf140426096d097df2e945f58ea917de405a60ac29d0f82202c37c8b7f0c664f1c2b38d1297df129ca5c8f8097d734c44184ba5835a3882487c4a7297123c625294b89063423c06a8067071b00a4a2990ba80cf40a41c696872176142414f80930122060c0068009106206f47f18039094a144c230806718ca3e4433b85b30de6227441b88c911760cf423a84730b0618942ac903b0e3e1ef2033c12d016a1fd440788391176019c071824b08e920c683b81db094a12247c986a106424474312883111861bcca464831a6da3594379934b2cf61a6404c867f05125e921c6d6870072118489b8507288241dc1c6902b1eb60a7c04981bf1f5217c605a83930ff2220c9c0438da88241dc28391372d0e00e42528461071a0a7c0498091037e00342f8883108ea230c44fc7ff2dfd20c683b862507261bcc34b914b145117c62528f4b193a0c84379911d291a18944668697067a1eec2f3858320750e36a2090770a0e44dc6b88d731aea3e54096819b06422a6c88e80b1016a18a43138fe50b7e06fc8a6838d02fe106c441890f107a17c42ac80ea8a97060ca2081bf20ee379c19080b507264e044418885107a215c455963e81ab423c06a96870a963aea2a4c549100e23c42c246a5894a11cc2ad84750c4e18a433b80390a2611840318065026204ac13a86a51106227c9c085b12e3d1a9625284730ab619dc01c851308c2232c3fc947f100e4bac16188308adf0444881454b8a9640a4219c0450072129428984610ade53a40d08819103a4f248ce88c7102622fc31395ed067a018c3af84328adf01142a1cd670072129428984610d4219dcab980871042206440e87ff118e20dc3fa8813117e2e949c095ed067a150c088806308ea0b0c15f877b0c7e04c431491008a9700e4252851308c240ac6b88d75216e53a40d093c9233a206440e8627118e204c45f833d00c610cea30812b0865035606a908f00fe1a9419b81d30a960a743e081390add152e01c81659d7a144c23080870cee208440c87ff0fea20dc9c081650716306c7f24337894a171c066907718ce14142a58e85115e3ea42df8c1b03760e2c19b91252701152e06685c720ee30545f78beb0072129428984610cee32f423a80e12922230c45d82c3057e09f43ff88c70fea20dc9c0833d02ca152c08894ba997b19dc37980cd0b8e30545f78beb094a144c23086250c52189c9028e7307264e0444187ff117e226c2da8472982b00e42528461033e3052633c039094a11848158ebd1e3230560458819103a46749e488c7102618a4690833c8d4b) (q (ReplayFast.packedGroup 6 0x19c33b84a50082144c23080d5064a0a740e983371d82087445e8708866f129401c84612982238446f88e3117a1fdc463881306225c243af946083a7074c28287c10c0622ec45f883711c616b494f95b8864b0cdc56b84a50a263b0ca6088e111be238c40988bd0cee144c19243378cee144c2308337117622fc41b88e30b5a56e42fa9104866f57d42ac81658bfe563206ac67708da144c06a8165066e10cc1c6416588da010403380d5094a074c0b2829d0f8246a430140d597e203520b2c03902ca01021c6c4611d7a35c46ba8f1929d1019e0208067226e00a4a29838d094a00e406685132182530447088df11c6231c409833d0ef65c2a1c6c067071a010219bcd691061019e0208067066e2b5c33b84a50a26158c74e8bdd17c216e4a604563819a12942898ec12982238446f88e3110222f446392c910263604b84875f0d49150e33b85b4866f19dc25280390a26118483b8ebb181647fcb978819103a231c41b8813117e57b43af947f0a850c965ff8c0328c1019e2e383370ff6010424481ad05ca3b1c282856300820cdc7638067019a171c73b84a5007211841c983248b6b0e4c9c088830ffe22fc44d95f50b6a11d219bc3370081158e1cb8575109617fc2dd95c6864b4e0444188bf11961fe4afa8475067a02e43a3940280cf14142ba93e48083144c23081ad064a019c02085631bfe372c33b8509053e024c8998df509461794a2081bd1bf64be46ee45e59b9637cc190911d0c4a1bcca46869711861ed49b68dfa8ac701047af83250082158c2f29133202d179603383250082129c28984610cee1794a208641205e4be47d64641837a57ec81a45e580821794190900a8bcb179403383250082129c88e86250ac6122435086410a124d2c3798091172a523459686970d320024466878101525c24a5b86a716651906818936d11861bf4a4645e5864a019c02080390ac6129c0d68507012606fc230848905ca190480683971f4a1bccb1380b50bca1fd434b88bb2769190623084890d420c842f88faf0de62e545134563853e40d2070c29b22650106033832501c201042b181ad154e06b470c45638a2600e425385630c82530447088df11c6231c409833d00c61dee095846127621fdc2d985488c833dfc9b08f9a8ac7129c01c846127ba2044407886f118e5c2419e875f0c8219dca4387f705860c4405b80b30b0a23e4450831f04fa0932295c1bd2bf501062b18041035a375a020c0670946144c3bd819d0bee15842959541033a4db4460883f2e3216bc26b88bb118e230c3ff85610526144c15f86a905861244246800100821d8407493bf0b091dee07085630c7f06b471c456380ce038419285630c7e24ecb1188e111be238c1388881117a231c40997090ebe1dec28986771b0251823bdcf9b28120a7c37997cc8c7f019c07085630946144c7cc94c111c2237c44088c724865c222dcc8e111be2a9447145638072128c28991f127ba20444078813117a231c47195f52e12031c2b1875f0c7e1a8c354888108c24ec414c87f5061e1dec2dc4aa7a2663882552c8bd10265182070c067064a06b407084a709462a92070c325035a03845538aa9287a3742554d4411b9e19dc5c28b890a0e144c2308dd9053e024c0df8dc907264e0444187ff117e226c23a84730b6b18a431385b4954f03841928aa7035a510424486a115523ddc14f86f329c62e541a28e109eef50f47114aa9835a510435086d3172a38fca718aa91c21386614f8e3e954f038419284891eee238445e84730ab2386445e84750c4a51040d686fd154e0c84a2086a1172a296a70cc8bd08ea18940d686d31c7e0a7c63d4aa7954e38627bbc32501c2019c28980c72882122435081ad0da62e5470b8aa9864206b45548e3e9aef115c3f94aa9853e289a552d43d1c4103861928507154a03840df8093053e3e7a070c32500ce2a94a2080e11aee23844408f7729c62aa26bbc93b0da650f4a208f831ede3d246bb829f072630448a48a2881c30c940338aa52882038447088811eee1bcc60a40e180ce0c9455280390a2624ec29686d32422204446480652e1209c431e86a901c21894bc952118bea510444088bd2bea11d42ac862518723dde7bb96ff1ea12aa67a496ff1edd2a960338039064a510428993dd1022204c41d88bd11c624ec29686d30bea2aa497394e3037e2a92554c0390a0e4844049829f213657d4554855929fd4846a2081bf155241b49178fd09aef426c14f9210955304b4a20954f2bea18942ac8aa5154f0a7ca194aa59fde48bc83f4a9b89463882295c5f70a55019e03390288e4f1284b6340679f260c940d6806717d64b9c8998183053638cc83b812d06424d8c312825510e620fc9af454b8ab231c2033c06708da4cbc096854b035a1bcc418876506c60d4438c87270ec635a40ae85810ac22a9455486a7154d152e19281ad288235dc5f592e729c6152c0df907708c200e40968fe5016a2a6a9afc0eb0ab21304638532f835a2eb44184d77864a141c033829f01260c9403381bf0de6141c14f8091001211b49088c110152081c1b1883080cf0c946bb8066a4af5dfc23940c98192495a8a6c3812bc53c6640c881d118e20dc40988bf28fd359e9c8806297df1bdc29f4bd589825e3a478c5f72c1d1d2e3c985e0864b0c9423681ad0e9620c45d68cc318d2) (ReplayFast.packedGroup 6 0x4acc64040bd86a60d5c18a8319017a20941c68bcd18da31340d08aa318b6021441087ff25b2320433e820b263631dc0bc4aa38952128ca748b8718be208414087ff25b232021c6caa3071a34e2554c4a9001200945bd8d7128ba17cc5e24aa389522ee42518aa321fa3262551c4a301022a9c6a84825981a0e3461184a9104902f605e8aa315522e046068c1318662f2c0408aa718522c5628694ea95532fe4bd88bb11a6650046364aa3819e2fe2412c7310e5a1c843998b81181a304c6198bcb004a020453d8ae1185502f655180bd104a5e6c5f94aa3986e00cc4128bf31a66041c63648258a2253ac5fc40bd981a02f45e54059843a333467c829f2aa6016478c8b2906920d5c18a8313162a0334096945b02ba2094a238c33027230841c983211545209614f9553165204b42848b951552304c01988252a9e5bc46574b159ab64034b5d8b151f4a31b45548c4c9f4b45bc0db8ca2962b356c80696bb06a60d5c18a815f04062c548b781cf18663e946884b159ab60c546068c6d03ce04e458a8c56a01b0d4c1ab831500523034636813918ae2aa41018c4d1f4b079c58a4d5b862a0c647d296bb00523034a6294cd03c605e46ad4fa58bee142403e81831f4a356c2d995410ab253346068029039e5c3c6108127201a420c47088e310a6204ca9580012b29420e2fb87310e5a1c84399953b2b7230ac28792b31889403627591e700625654aa788130c4a238ca5e95049f4b06dc6394d5b8bee304c62696c52b9600a44708127117a356cb874b29970214445948bb12abe5b145c388e111be00a442990eb2d76433c0db8b8e96530c54189813922de2e7c5c3819b06422ae459481bf07262e3a78cd55300b2331e2548bb8962b0e4c58a405980b212849ed8d3880b334e414f80590a22143c622867d26350166aa98bb906aa0d5caa9802b00fa11948f38059006214246638f19288630ca78cd4c111c6204c9ee91c51819331e1aa83572aa600ac03e846523ce016414f91cb0a12331ca228f191026238cb628d83037e329a78cc02b00fa11948f380310a124f748e28c72998f0d541ab802b00fa11948f38059006220a4875881311be4f74b628cc7238a31b2663c02b288532263ff92d8843b08746664c0390322074463881309822fae24896cf00c92e160c181a7031a331c0518c88843b33e40d68b85043a2ee460185f708ca01fc18b831917d6014c010802d18e62fe49688821103e1ffc43490f703c646cc15782d328123652601cd832b4e18d46c74beb97d6300c73bc4a71aa1386618a831927fe319c62f8559025a43dc07285db03c602d42d68181193137762ac8c6697d706b45dc846500fe2fac01691e700622fe4083c02d06260c642bc8105020e3726093818327192fae6a88dc9180508765c28cf9035a08745f58d811aa22ee46e4cbf9297231ca6c0cd711742129c6944d718952457a5f5c1ad08ce01fc18b831900a600bc010421d970a33e469c831517d6306c6b88bf90b8e06b45dc8d51194e128c0c39295043935c66b88bea9aeb14149594d71862a306c1a98357040e258a601c1ad17712fae5fc8d39035a2ee42548d8314f653ac2878d511b2a307c6c74b8599f22e14932800928a6363a5f0c31506262e3c5cf8bdd86420e4c5264b95a8b6360a5c2c1ad00fe149c18b8319170a36545dc80671aa2119c0298021005600a469c8c7328b62aa46c14b8586a60d5c1038d9512c6149c0338d50966712a48dd4b2d85a6148c33e86e30d952bae250873306ae5c42570c3170632119c9794aa9837e028a553c467062e0c6401292f2954b15d43fd48cd808e56d243fcaeb076a2b82418c1c101451fee01281512e1d1e063a292748ef70a84b5d470f816a21da051c5bf014504e60ea87c1054204e2384cb990daa2f12352c1010702041a351c0530a42126c327864908ce06b403f802f2c89190631986e68c7f14842568053093615e401684850c32119c03f80c1289200822f2c423236503262c380c88b6b4a341b282cf015d0cde89d935680830cdc020802928a6019c81a4547835a37f219ed1210bc10cde0d680671bfa019c02080cd066e03540339028866f019c74440d5894e00e428984612362021c3cf8819103a231c4099709067a018c351810f06ee20dc09a854726822112033c0d50082019c014945319810356033804101aa158c31a8cc081ab019c06a8337035a2a6a19bc1ad00ce38ca06ac0d500ce144c0d69687066e369ca758e1e866f019c06a9687066e29ec31f433780ce0cda06ac0d500ce01040d68cc10de616d42518ba3174215222dac1ad0082019c06a8cc10de6144c2da85e50de646ec2fa870f1c2d179628981ad033e022493888e10a5a17d47109573279216e62ac8625187116d603381ad00822dec6608b7d0de6152629f884b086718ccac14337835a36ba06ad32f00cf0354020948501aa0104014945300ce426a06ac04108660c9419b854901aa129c28994eb218115262198041064a010419b80d50a26129c2da88df118e0cf4471881311c200e4066846127623b0c2d980630ff204ac2a445b5a9823b0a2b1c02d0af2130424240d581aa10ce19b80671d52129c33b9681010e208440c87ff118e420cb84438d89424ffa19bc04100ce42ec5f583258a024d2206ad47b0081019e020806701aa074e014887e81ab))) (q (ReplayFast.packedGroup 6 0x55844708bcd117a1fea63bca7b1aa12aae4d7835500b20b941a982db0cfa1b4c55587b7172634e262dd0d30cdd2aae1aa805905ca0d4c16d867d0da62aac16c852317e6360c60bc9af0f6e19f403685050d2a189460b850d09462fe4615d3c9010e060caae4c1780da1ccc1ab8be7010e207445f847508ee12842ac85ff2b1d2aae02c86d306aa26bc172835305b619f416c8523199a01b460b8aab11c249c445e94e90f6e2e4c5f98aa717c62f9c9b68bcd0ff711cc2ac87fb182a2dea60bc0590da60b94286835506a60b6c33e82d90a4635445f9c35506a6567a555cccd0bee14b402c86d306aa26bc172835305b60b6403687b7154e53a4410889515552a9e250867d2c222e4c5538be6955733342fb852d135e1edc25086d306aa0164172835305b619f416c8ccd00da58445c98aab17c654ec5f34b938a0218d434a4aab999a01641728355135e0d4c16c82db094258443ff88750f6e17dc36982af07562aac2518b93084a0bbc13895910c6a34e25c9c7310fd6434c337866704e22db63128250955753a440f888710d2207441e81a109420c2c5b8829309ae19ec33c85db0bba1d0c3cd895d119e23542ad8d291c3212aa553c4a317c529c6a5582ee940f0ad462249af80b201b417282a300da281c5ef8059140e2aac1728353069211741aa89af173e28ac043881d24e2204c4708a711a161484643867d154b1b7cacf4a71894e24ec176910a935f01fc18b8319008e56d46838a71004a2a9c01089af1a1529c66668c57033229c45524aab85ca0d541a982d924523082552c317063201fc0238ae1004256d46858d07135f128c26689ae94e301640138d0726e6349414084cd1a16128c5164a0780b233341728353069211749bd48d78bee557c2b084cf2a8104e6286956080db04e405e8023140e01f402c82e506a60d2418a831311ae34e4036804723ce54944c1897d08ba26141d68d0b094613344c3406d80b2281c09c8d39017a01b465d8c170a1a128c4ac8827105243ac45e88cb11be11ccad795290ab2160c2fa84cd0b4101b602c82e506aa0d4c16c8a070272235c69c80bd06922aac22e806d056a29042178d0b094629b62668a4280db016417283530692235c50381391a722aac22e8509017a008c03e87310e5a1c8418b873306260c646158c21094610bc5bb898516da29b4010869100da2a945384b7780460242555c139141b008ca9248d7827202f45038d3900b20b94293830b08be112c5bb8d57187e00fc2518959056a209c4148881117a1fdc465829308e611d42a295af0cf619e43a388d702224e7a09cca0d02720a845df8a0700b2283409c82a106920d54172828f1a7e09ec172852706aa0d4c22582d9155630fa09cca0d06920d5402c82e5051e281c39887210e660c4c5c98ba11422289c1258a330c76549409c802917622e1c2c08561145d2e4e1a4835500b20b9450ec28f143309ec5084a0d80b2281c50682e506a60d2422e8355051e287468e827b062a0c4c50a8a17075a286250ec059140e2834172834906aa0a3c2848b93196a341c254827b2922286c31286ef143e1b54692867d0d2a1ed468885f723e2287462b859f00521664b874b9380b2281c506834906aa0b94147831506262e4c13d8a15075a285a5c9c059140e28341728353069211741aa828f154709ec50c4a0d85ca0d4c1a4845d06aa0a3c398872106262e4c5cf842f14562a945b68a710d2218ea1fbc7b707ed281e5f98503140e5c045f98a0d140e011c62d80bd22660a84551835506a60d241ab86b51aae30fc9808caa98b706f44124aa397e644cc1508cd493ab04b44ea4a0797e62a8c89982a1140e3352551c1cf1545281e97383570692057402c835505ca0a3c5f99133054206f41f18bbf06a60d5c13d8a1913aa08541038a06972b4d945ca4bf3a6ca01645cac2e52ddd2db618a83131653293c53083b514ed2abe13d8bc4955b09ec5d34aab856a284a552ca190496293a551c5792631016602c8d8e817b01f405e4a0d80fa119401591e6941315e463848f1894e5e6a2bec4510f85095e18a83192871087619080ea8407140c89992e7263e0a6c0ed40bd80462b8202ccccd043a33e402c80bd04ae2f2c0f3835306ae057c1018315141a0e4c5ef829d1411095e61b818706a60d5c0af82030a22079c12b829d0112206487590e9013a00040b383931a2d095e0f38a08817b016467c8ccd043a02f412b857d17f2329c8e9881f110e078c0668315063220940c081e1053a30dc2d681990a22360c2fb88f1154617722bec57d17f12a8e3c986d316fd15f605e835306ae0c54189819923a6207c434857d104a080c6518aad155e17dc1148aab075a0a7468b482586a60d5c18a8319041605e22bec0cd06aa0d4c18a831903b207842be818109be209417186f7053a2dfc1f38304904b0a7437187b72a2115f61a9835704150e363db83f084af08741a98357062a0c6465385bf041606020b1c7310e5a1c843998c2b17ce17cc6ae40bd86aa0d4c1a48357062a02f41c68c1b04ae304c5518163192600b42be970f024e5da4412416395460c5460d8c1316da0d4c1aa83570692095c1858aa502c62e3a551c315183612848ea8c93095220965528b8e871b141418a8319179a303462685110102028c2df81830302078c044881921d6520c0508c5f058a) (q (ReplayFast.packedGroup 6 0x2fe221bcd8f14fa2a0c5fc8355012e0d4c16c83ab0a2229f402c80871042206444a87ff21d626ec25084a3179e0ad404f80a10062055c02d807704e20bbc21b899f1342479a4ddc08710421ffc1aa809706a60b64ba48bcf056a2bac25c89bb15c12f3e67692d9177f0a046824aeb80b22bac5f3957316d31564595c157099a4c4a575c51100b243cc413882921d622f446588df08e656bca9485590b0617d40ab84cd0b452a0e04b8d8f14fa0d541a9831305460b649148ce12b36289a53ec059253a008c28480bd2a4a450404781b11632128cb358a7d15062bac6518d11119a31b2541c50900462a0a58ccd0b18be233464c4aeb95d6209c4ac4aeb910222f49b68c57189a0ad41c98290955b06b422548b1ab8622c2036c06d1b1d2aae2818a0783624f62036c50100da281a553c0b52a552a0e9ec9525228206c45094a7d984230344668c1288fb140423e4a778a1a5a0424886d3277529d64d78b92948f2ab46764a1d8c7a041a50dcbe1170d284e6708c53119a3232503c635267511f631a935a871b016418a8313071901b602c831506260024015802700da11f45038bcb187e021c41087ff1426286c1c6c29d0719286e5c0835506920a3c60e827b0ff622e42608c29094e286a509cb8106aa0d4c1a482930ce628741478c1d05b209ec5094a0780da11f45038d8f004e002452382b5058a18d48c186350a02144402c8d051732021c33e88b90dba4cc40199271172633b447083ed094e14b42fa92a2948f1404013835506a60d241898a750c6a4cc414e828f05b2291a53ac02706a60d541718349062618d453a828f148f284c51e824b148d29d614e931b0ce64d1a503c51108fa009c0158c0116f600cc53a809f104e220450392d9180d281e31a802b0a02009c5bd9331053a281a53ac2c5056a301c5ed867d143b0a7498d447d88fa00ac5fc447d80da30dc23e8511010e2064875881d102620843ff802d00120164107830b143a2da496c8c811172317c253956b02c25da250ecd17010e208443a8321049a11f413d827117a2189450e8bd519fd28765e8862504e20c84015831314ea28743798a77095e19c253bc73106aa19543354a758a021894138802b26622f541514a1d8546289a344cb8125b22f12036c06d08fb009c5dc42158a02536a036c02d005611f45e68c790d1201b425084a7042a317a344c02b005a2f3404388210ffe14040058c5304f644248728c810c4a19f429193b30d121b4ca828695135f1edc1514689805a09ec00496231172317a23ecd8f001200ac23e802706aa0d243448c0724ca0a3c5ed827b135e0c4c1518bdf06422c62503cbdb135f00ac33e89af04f60024b1188b917cd26be36987b717251a2602c89af0d11276688482b713ab483417849af8d420d4c1a483550d6a2f3c4668bdf053a0a3c16d8bdb04f60adc50948cd862a0c4c5ee46b5862a0c64a4d4689862a0c4c4668a2717b60c845ef838d889e0e3223ec6b513aa26bc633857108fa0d240138355051e1404015800b00b21cb4399831506321a2433e86dd0a464cc49d98b93054617141f681f702f11a2639883550caa23ac344866a935f0d2401383550d6a0a3c25689ae93ab12841a4802706aa1ad41478e77135f5b4c23e86ef0ce11ad603684a1094e354410ad51f2b7e1bcc31a8c670b1e19c417b962680db0024932806d2a3e12b451682f705f64812036c72d06a61f4c39883550caa23ac3cf821500da357210ac8eb0f3e1b4c043873106aa195440e8813221609c4083c6350cd501b62608a7d0d4e2a0a02cc52706aa0d4c1a4835700b20b9410a806d00fe112c66a8d3f08ca20c45df810723ce00b414786b502ba09ec4ea4107842a01b402c82e50a4e112c69f8831177e3354553803100a6355c25394b9020e31e2466c2e506aa0d2450e483180fe2332036cc3700b20ad402c82e5042a01b41aa835305b20a9c51247fb856e281a10acaab042a016441087ff2212365210ac2150ff626bc666805905ca0d541a9867d0dbe27642918a7510622aac93888e11b065944286959f1aa1276602c87fb042a1b7c61b82b51491085636989af0f6e085428289d90cfa1a5431a80590ff61b4c4d782151062276433e8a75154e33349188c17192634a4611818726d529d61a98357040e47624ecc0590daa36524bcc7d30fd1085602c86d51b2a1b4c3fd867d042a14349188d50842b19f4555927111c2207c43489af0f6e1fec666872106a61ccc1ab8be31b0617dca6084a117e6085403f852323b2078c1128207024e05d40dc93b30b025844575421580b20b9466687fb06aa0d4c1a4835714ea0bac176897b12f2284c1478a7713b208541058a0a94ef0c5c18c806f80de01ac0104a75935e1fec2508ccd0f6e2fcc59583ab062a0c4c1168a61149e29dc1b687450eea1e6c4ae89470ed629d2595c67d0f6e1b4c1f18b2b067e1f7c3664bf387560c541898a0313e627c43a287750f3628044ae894728d12f8e5538ccd0342360a555c087154f01b45fc47fb935e1edc1aa805905ca0d4c16d86dd06aa0164172835305b619f416c852317261fec6c18bf3182e34e23fdcccd0bee0d5402c82e506a60b6c33e8b9315560b64291806d0ff62f8c5f994e91a5249c428696208ff733341aa805905ca0d4c16d867d05b2148c0368bf318ee2f9c553850d2a76) (ReplayFast.packedGroup 6 0x199c17b864b2a3e1a220d7c06d1b1e00bc0b180590c4a0c2c0c193c9095206bc0e681c503662ec48cd8b86835f058c312805903064f242548437010a207445f84770ab2020c1a98357252236045e88b87035e0534b87978515520abca9091b317010c2e3128d8f005e058c02c830b010e0fdc40e84a9117e10dc23b8559252201641898bd12b9a2e1a21bd291173d0fde6c7802f2796058a185c3150626113c14e83ee82c7058c5fc805927aa070c0e48d1718e62334653416380b22fe406ac1b127a900be6c7806d02c600bc21b834906aa0a3c36983f701aa1b5402c814d137612a41858c07071e2f9c28695f6871f12d4ba8430b84f601640a680cd0952083c189808727265b94ab991b1104220642ac803510ea43a40819491049a0cec0c181c7035e0db44228847112e1d2476e800106162dc46a58c992b860e3c99440d5895201640a689bb019a083c3908bdb19da021cab9850d01aa206440e88c7102622fca7d847487ef10dc254834906aa0a3c3698059062a0c4c38484b50e421b54338866f0c4a192c23a8aaf1902231458f88230642021c69283f7180d1c8625a86d309520d541a986710cde189432584751a0a22ec28790eb05b6475ca8f8c1c8e1310dc254834906aa0a3c36980590e621c2432a87211a0a33b4334862508ea22ec46290eb118e208cbd68087183a2f6c9608b2114251c8639883550caa12a436986d51aba443cbf086688e1319f421b87210e661c242c080590c1a0d241aa828f0e660d5c2c685a5024e354401c970b2a9e203c31288c72e0652ba384c4a90da60164282958b0f6a1a543128475118a205c88e87090642566c8878c5e8e1333848878d0a886f0d241aa828f0da60164384867d086e267c4ef8b870c1a286c8f68453173e0c8452285050d2a189488e4a45970e1c8439983130b022ec42b08a5294372e1c390873306261ed43db858117622e7c2b0832114a5277e1ab80590e6605344dd8b7b2ae61564b4849bb86260c640148c62886f1284ba88d80805f058c6c7802f1376331c21b879f2d02021c268850f10421ffc14982af1aa248946ca443796f62f6c4ef827b0a860adc21b8c069377016418983190052463a475c5092281150e1788893112a220447290ef0a5d00be0b1802f14fa35c42a18aa5148e301c5f38bcb28d657fa2a1c163005e29f42a18d711376277a2a1c355005e0d4c16d81631b1e29f46b880590e5a0c4c96087d311d614bc47088df11c622f4463881308e62c8450d8b19148a5c24b85875f0a86037c52f454388be0c2c626854318ad2c860e495fa94fb0d5453e8c87198e291e22f8059148e2e645c38bc52b66143c33b88e111be20dc45e85ad08e64db42ac95b11761291e5908c45148e3412590c45f00b2143caff88e111be22f487584730ab2475c606936d0cee30cc41b86010b5a549a53eca7d154a301c5bd8bdb17962b8625495b329964b92552caa509522b84bb18c4495c312a4b9b4aa5978a17cc5c04a7d86aa321a017cd8f086e00ba523c51100665952017c16300da363c0178059062a0c4c4ef8a4707ef072415083f6948f058c6c7834906aa0a3c6b8831314fa317c5238d0b0dba0c845904a7d9b1e1a840b18313148a2e1c5cf86dd0642296a522c50d018e238445e847308ea238c40988df118e53ea4efcb7b17b65b645f349bbad0235424cfc67d06aa0d4c35ad4ed05b248c221bc51f0cfa0d541a98aa4805f020c33e802f010e206487586dd086e1e7c2508d81095258448649231170200c497b44378a22143421b9231062e0abc60e8b8104f644b221bc34906aa0a3c1898ba719da317c5238b211ae255cc06f96e4862f01fc18b831908ce59720b1cd8f00da29f40b18009004a1ad421b899f010e207445f89bb13be2914250805902ae4c4c36e867d0e421ccc2ac858108ee2a0e282862526e92916043927111c229f421b85110a6217d44dd84a30942207445f881921d620843ff889500b21c841aa83530e660c4c1708bcf056a0bc405082f303c61094522855902ae160423b823f039a0a8c1258b2493bf00240128a7d0d6a10dc4cf89bb0946277a522c05902ae4c4a4efc08710421ffc4ef86d5179d277e4ef8bbf19d9277e29484a100b21ccc1ab89df050216340ab92e0814706d405149df86aa0d4c170860d056a29124ddc511010e49c4470881d117e1e7c23a86251376185c63949bb8a2246ec2fa86d32ae615644dd95b32e9230e46a582811b1926ee2fa8c3919e9267e53e8bf88d6b29f402c8cf90d6a2f340ab84cd133e128c5418be6933f0c4c52889df01be036c4cf46b58d6a021c410889500b2055c266807904e226eca76951f15c232024ddc0590e660d5c57546b5810e208444a80590d6a1ccc1ab89bb02ae133403c827115d653b4a8f8caf15c30abc36a82f0937726ec25084a315c12bae2c692e095c33544541d4ed2a8526ee04388210ffe55cc30b85591376480c89781e3055e468426b82929377021c93888e12b66139c2918d131b19058e6c78a7d00b2058cb278437983a01645e58087104249c43ff88e1086e30a428684a32a5255cc4d0c5f50ab21fee0ab92de886f0a0462287fb2811058e6c78a7d086e01640a4970f0ab20c6418980ff038a060c67c899f0946058c1408d5082c7025c1aa835305c20a8c15a816313562b824cfc45f233a)))) (q (q (ReplayFast.packedGroup 6 0x18f4084443f8a4602ac962843e982711649d24c11824e01ca0d7cc1120da305c0d74c1198223a7c6099081035e5cfc83b828120e614342518c1d237655cc04393cb0da617d42ac92710c4a41fc61c88e120f25304595900a9827304474f81af182640f40d685f31e2d30862519748982706bcb9f907718223a7c36a8c13183a305c8364c1d89465a02609d07318223a7cb9f90770daa143c0d784b9010e17cc4108f17124a1ade35b86a2982306bc68b802318263c5c608947120e530460d78c131e2e06b481e8c1120fe0adc33b82930ffe2394b9f90770a1e1b549b780c720d9304eb9f90771822304c81e82bb0daa143c68a8d1927e64b643ff9127105a239444891190a620bccb36821908025a2496b4c17a6de41fa609cc13053e41fa609c1af004641fc28480909553238455488de9823420483f81af2e7e41dc2848c1120da117c6098f17050241cc01f84a3182e402c4cf929d140e3dd483c8fc526da02d498a4c17ae7e41dc6098f17182241b40d7828120e61b746108d1b1a2e305ca9d90790a7e18b464b8c1d03ce3f12610c1af2aa6256c81e4c1d835e5cfc83b8281099a41cc2518a0e982f083cb9f907718263c5c2888c1120da142403e81e3040a305c7ba8c1d037e05d483c92b32ac241ca60ed73f20ee06bcaa9903d18263c5c2888c1120da346c68b82b5014243ac14086dd11be41cca94953b0bea41e49ce853e982f083c609820503c65cfc83b81af2aa640f478b8511182241b415a80a1104e43ac140888111be41cc148953b0716306c83c4c13835e008c68d8d17008e4e142918a1b233d30469b781ae981b09ec03246418c5a1902603c02b08f93006257927897e75b0413d84a1292609425f3c27b2ad52f8e29794bf27bd277e260866e8a871a14a0f41af9c2e06bc2a18f1713be41fa5f0c45b0dfa470a4efc0332e7e41dc28884df1a2a346428285090a0241e474f906d0952185ca758f752ba60214a9a81831f8a4a4c0f197db0139150eb9f90770a86420483f85090a023a7c83684a913be40f49c994ed20e529de932804f05a61ba460897a68a8741fcb9f90770a1e137c28285090a0241e474f906d0952185ca758f7520164e847e2867714f90e5e25a974e835f41fc2a1903d1c2e5cfc83b8d1b1a2e0e5c74f808710421ffc0d784a7095241cc83686f318ce11f45ef932d0012002c840922725b2148478b41afae7e41dc043881d1026206487588210ffe40f468a8d1914ee3c5c28880332ec60274ab593df021a0ddc6a281ae94ef5cfc83b808724e2238440c88c710421ffc4ef90812bfe5024b9f9077055e1aa4a8f970920e5277eb9f9077010e2064463867d24ca0b4c291803100a629dc83943979c2e150c81e907f28a600ac836973f20ee12a414f8a2d096a0e5a335c1b125cd150e83f8e170cd641b42a190732e7e41dc28684a904f6443cb118811101e204c36988bd118e238c23984752a7254a42ac86250b0617d461c907926da54ec2d28f75029a402a2a1ce170cd641b4b9f90770a861b4c36a90810c96277c5cac625096a199a2a1d73f20ee12a4b9f907704f6589478b951f055e150a335ce17172a3a7c335973f20ee021c40c927121d6238449d907320fe2f7c84092e504f644b47a28f168cd75cfc83b86d30daa420483f8635010e206440e88c710262f7c8398039094e5c24032863d04e219aa5efc8b9001211f25eec50d094e539a5edd18705b1206e40d8826979f13a434a4b71805a2dc229bc4f70a6d2f3627c86052dcd2f2e28b9476977f009c9bf4bb189961becb5e4ba7a33256ba5cfca1b05b52346468894c970f4c9c23b4b818a12281a5bdc5050b7e06d45b74a71856a29c44aa4b7189762dc229bc4bb0a6d2dc62bc927696df1ed48da4b258f6a48e258fd151038e028c65c9726963315649dc46318ae214fc31c86312516344a58ac61909350a668738298955f0a8459a4aa990a643ac8674aa5809a126c32d807494fb117c2d98837103254d252fc96128d1291e15087b72b0d291636a850f0a61245e0f394828c230434b0595d68aa31d7c3088916822f045408b80a882e33a7472f81911ce1046e33f862281e3046c0b880f10aa1286e897841f0151284e28287b52b0d277e13d89bb895252424cfc1c327b124a62908b6e919b129c58a416d837e16fc283860123f617bcb95816c911317fcb4747318a3a14ea390c889052d1c26a6c97088d47014c290849a8147071c0a680a287ef00941fb46898a06450221bc0b50ff22154a9543f786260c640a497e286170e4c05a84d5287e465a036d0e7281100be036802f1a7106be49492d90db1058e28891ce814715d4081402f9b1e01b40178163035e028c067802f00da363c0d780a302c60c2c30b957307ee156402c873306ae36546398c1f029a5a421fbc50f08be021cab991bb10320e362e49396861701b46c7802f035e028c1c6816308be016418a83190de6033c18580871032231c1fb84371b1a143c33b88af106e328c2d69788886f19f460f852324ca0b4c6a5803114ed0fde043881d117e11cc2ac901d00b10c2e02c91ab1a2101ee03d80ce81470c2c02c838d0952058c04388210ffe4a44250808300b20d2418c8d811762028c9eb97850d460abc91286888617058c1c68059095210dc37981ab010a20843ff84a125223604306978f2c4e) (q (ReplayFast.packedGroup 6 0x111483980f3156205e43f486ef055905e60be80f312c205e481e90e720e62a3c3f389ef07025adc1fd949d157e28145848af516062c148e38acf24f9281650289fe95835a544a14a0587020feca4e8abf140a471c4b389470d3e280255fcae716262b445838b0d16221ddc3558af30f8d2ac656096b702f205f4079896120e62afc3a3903d07f62ac2579cfa912cd2b8e3778696958305f4079896102f24bbc5604acf8e7a1d0c5884ab3a35e5a2a558cac715922b1493e875c92c308d4b4c40f3a10603ccb5b89610fc642024b0c0f321ce05e455896b7207a0fec8398a8f0bfe17b45718b0108721ddc4b04ab181e65adc1c085f52d3617b2543c3792b4103ce1c0969b01e525865808acf15e62bfc57e8ab30e7a1aacb8696b081e7592c0a88381088a0a3c189903d06ba47a40be8179082a41cc2228a8f25de2a1c07948efa0ee3844253906881e70e04b5b80f3172e3f3c3f486e52e761b4c0d788ef12c22ac255ac4470d3d2ac671c9095216a12a44fb496195da38fc84d84a9217523be09384a10b2e12d448488ef15621e5c85d90350bee2582558ce39212a42d42258be31e7123be5888ab1156a2be44778af6950f1f9c7e240f381e6076a0bed08302f9234646884aa92c32bfc5718b010e3b1da4223c9612d1505f6547903d082a5ae4b254179a07a10548739073151e0e040c184470fce2a1cb5c817902fa0cc42ca801509ce13bc38e87550b3e1b3424c86550ccd2a1eb5b844704721f940c18faf09c20e043f38a87227e592a7d7c3812d6e111c11c87e70fca2a1ca4e901d0bfe3eba80ec5090d292a1e0c18e6d20fe4074a4e9376888f060c81e8415151e5adc2238a872d72442c73685ed0f6a407680e81aea2172a3c81e8415150e111c7d391169f5f442c0d781a3032e3eba88bc1832d725adc2f68a852a7e442e0d7903103123faa5cbd49d172d3f3e37787e89f33442c7cc901503123f3a885d06b1f7e062c8024fa787025a6a7ccc1a3032e3e9a543c447030645347cc8a87035d3e660d781a903463d7a543d02f03363e62223c44720792a160c18a85150d441683b81a9032e3d2a877cde91b5a064c70a503d8702111481e50e7888a0e04209903d88ba40f4b7d507985b2501c16d4cb98e3a0922222c6fd197241e42cf87e90702456c38c83132276111438d949d219a5e4c32687d2a10703ccb25501daa964072806c18b1dc122de0a68171a01a05c445b81a72ded05c680681709d073a340208e82a0f31bf483c50818fce17b283fc4e127cd41e697687550e320c4c338844521992bc63b187e895db2bb457885d115dd3fd634d8b7f1fe941ce3b184172df541b6209876504d65bea81ec719029a0cc280ece7903123a2a806d00d203a39640cb8e64a03b063c8c0500d834a22da805c26720152a3e1c08411151e456a805c26d04c52a162eb85d515093f162cf86709f4b014416680a69eeb1e149304a8f8e360e8a4fcca8713f617444fc4a8794062a1c2e98a8e91df044c1bc88ee9e8b165c24d858c84c703dcb70425f84c6097a2a5c4a10a953c6640e8813103243acae84f1782ae4b0a76ec15728f93a7e9b782a49cef055c02684b72acd3386266928519c139c628e893697bb1434252803905962f7447088df11c622f4463881308e654e4032855b021e0ddcb028584821300fc28a81089c3353a40d0924c9b2b19f428381bf0b7e0a7c371801b28e61a6a6c7c523008e02ac03980751436045cb39425f84be00826c6c6ab081a1dac4b087ca9b171bbc6844d818ac255926b9c6ef1a510b8613082e09ae301fc291911e906706444194d5d8f6a17b26add32b1ab3191c3334d578f6a2e4a6a8c5f724aa53026a5c4e129e9351639f94691a7f51544a24d3390de0932694cd29278e1ebc31986969a531a6434d86330c5a5f4a692c4c92bd1187630e82488e5f1cbc39485c499431c6c394863a8c43007c124872f0e5218846504d1f8492187c30e86668e930da43a448b387fa0ffc51f474992220eb445987489a3b1a848684d1ba292106468f49b5839e26d21ccd149074603042e183989a330d641a5828e9a2f144455496c49a2b520ca6582ca92d325a4a6e4d11917a543a685cc8d11c1341e2ba8d8a9a0b00e45ee4cff80c64aec4084cf58c92046a676d72127924a5c6ac881899c301e403a804b2869150e270854299ab170c2e092a8936b142415096c28e571ca4395858d06be195221cc37f2d350ce621e8339087126ae27384e90f21082639f820928d1269e4da89a705d226aa663cb7102b932fe02684b1004e4c5c03a85930cb65dda322c4610072129c3224cbb8a064f6265ac6d52c4532be13d910a995706840cc8f72982718346094c9989fa14e25b7c50516dd1e061da878082db51040b64c97862e51c2033c20f00cd202e14e880a992715d4b91492984624a1a1fbcae9125104961fb8124991b11849d84a8b81822a2a5c2c1991709291e2848a4681931704064494990622522231c67908c5071e0e39726990f0de4b504c8180b232fa63cc02f1ae50e660409422861f0c3c1cc4c77833659025f9c959222e2fca639c27b21c9318e3e686c698bf07dc4b14c5788b6470a629c4d7056a4d1a622c571253130fe0198c33858a564a614d0eb118e5f1a611c1e70a2200cc98495b8982f160c2ac93212b5d042636686c7055e) (ReplayFast.packedGroup 6 0x15849b688bb118243a441f88872a912d462849658969f143425394c0969b06f414d91ca9697097435889128e2f04647a246138e821dcc30987169693144404e94cb2d892d1e45f88e3118a205c45d90eb21f52d0628896e2967f0a2cb194b3b8ac2117c2ed88fd120220dc45f8673266a4b3259cc8ff113a33942ee4b23853e5aea58ec4c92f6d2c6e162944a962749c48e64b11809a12e403b4b0f894e4ea2586cb6b2b6501b6162806d2b252c2e019851109525b2a584c0c1036e00a46884b078952231caef4b058aa61712581c38304c20a3a580ca1b040d2bf6978956a95f31b343c4932a8ca7015c329849a93ab275488447258daa1c9257ac8e115e722048844ac9a8360412563c03311be43ac6194a778a4629da386c21b2a311c0e1ba821f2a2e568220fc41f26191596381870d0ac9052e189806b07ba0d7c1b1964b0296487a562c17307410476091811c95870f6ca4b4abb8516590a55bc1d52bf52ace559804b00925922559c07300ea0a140a14a918a22143c72b4a5d8f264c9251bc625080928be25280ce8e6719dc28988dc8b47017c70c4535ae7e21e225fc9b1097b131caf444bb81ea05721abc2712f1d0c6618c929119f10c6602c973f1ad9095e67c825706324a4452e4319936212fcaf44257977221e44d88a3710f20c6412b8ccc86330d241ab8cc684af33e45178879097612f429a835706a6082c18c82568a6b060c0d08b85030e209465191d518990c661ab8cf910f212ec1a98a2f041612f427b89b1062a0c642fa85350a16139c0c085a329d2206461b8ca721d651122d1c8790b46360a12bca9104ae04b42d18b7118d9168e25e89b10e660d5c2fe926f0ae2576c2d142579e8e30dc6c181e704ae329a548d4e9103e221c59d81a1062a0c642ed85ad0b66060465344bb89ee26c425d4a878f26485a535c4c12625297602c8d6c897712ec8894a2f97f25cfc5174a378c1612ec29e4a2f8056514c63c4a25a88e152c90e4a058c7a48ea4fcc62515b5272e16d80ac92eb25d404349c9a2121ffc41690de93631bec43c4975a4e644324b2d6892bf92296377844a90f300bc6b6479d854e0fc2392c03f0a2a0aecb2946ff8baa1e72364c1c925cd1aae28896528d0b4b9c89981c90549175e52e83ad14d50f7e45c8009095e4bec27086850902120c2a692a88793102c0868898865700cc28880872f363c648d840f98066553a079c6ff24a101ae07983dd07be0cac1c08a2502ba03e403583c907c227e451789ed147228a451b873d24f62812279ce091b46069c6e6444588ca11ac276863b0dde0252202d1a908ed0cae279838102a2458a124c791244503b6379863a812b119426e869b0c7501ae04a8405156e01ac2eb87df01e6166c1ee83ab01d903de643837910f103b658d8b41167e321c3b887391a7d02562028ab700d6175c3f380f308a2166c279875507ba0f841c083132d1a03dc0768095051e16541b08af31362097a04ac4f302a25a32035c0f3088211442cd84f307c20e0404a89c913960cac591968d01ee03b412f96fb051e1c940358248865703cc1f0859b012a0f245a687df15f1025607983dd07920f8459c87df012a03cc1f083dd168d025655d8ab7080a1f7c3f380f3088208e427983dd07be0eac20487771566250c35587c712ca22949f6818b032a06441958a872df625d4b46826101ee03b43648445012a3a32543c7550e4a313c57a8bd892eb1f9c4ba432b956e10140c8818b0fbe1f9c079844108a208e41c083130eca4374b7d826d065605747b1859f19ed1aae07983e10d561a9c5488a87169241b45b04a9181e60f841c08a91062641b486e8b1c95772adc20287df0fce166c07983c907c22b0c55d8943235e2b142eb8b652d162d3a562cb5b2d162d2a561cb630bae2d5a55dc0f30b360f843f387690e7a1ce45ac4ab781e60f7c3f383e107920f743ef8abb156e2c2c5878b0d1566250c57e4ab781e60f841e483df07ba1f7c55d8ac5158e2b2439c877508122c044a191af0f8e471c3538ab720da2b0a580c76915892bf639c876895f32d7c5ae8ab312865ab257bc73d0ed110161c0840522c613ca4bac59f0cdd101607980ed01ee11441ee83810b3e10140a8828f12ea25dc12f440581e61f7c3f383dd07920f841d5840520da19ba57ac9b5239618ea579c46508d613747fa863a909b21345798e751cca061474344f3866613ca576caed22f63d5a576c18b033a3d22567cacf15d92bce579916b1cb52bce0ce818b1cb12b460c88e6e959f2b3c2eb85d316a92b3e5a985d516a12afe011808c89e703cc1ee83df07c213cc51c89ed0bae28ba519c415082605f2279c0f307ba0f241f083ab146628e451b84f30e8249ea512c45301e5269e225904889e728e45148a370e7249d2195c0f3065603b407b83dd07920f84189876520da5bec1338a2509e61e44911900b134e45da279c4f32c71289627884eb0041101655f8a25080a28a255fca25146a28e451b8a3b0d561ce4abe426380465aea124c24904c52ac61b08b72950b2e747ad49f9950a27e2243c501090d138e0d392d127a603aa222c4e309ba097a079c445070203cc1ac845d029a592a547c99512f60ba44b94a3f85d228fa3aec40f0eb928161db927492c3491c2fc45fba48e17ea079c3812d3603ca0bec047014d05e6355952c81e7))) (q (ReplayFast.packedGroup 6 0x3fd6008801922ad26f61dd83b11379313e1b883fd0762313a7f2c3fd076210d27eac6092e89092620b824896e31a045b84155839a05525cbc1a1172d329614e967c8e6711843994b9980523292329c51f0ca50c6618c8b98899f133ca3f4fcf8696587a62dc28d2bb1034643880d0985b137c61645498dde152246bc19d11ad2f66235846718b5036e1d5897d12ee2f641f180db12d908ae11589a8979b09744bd4899913208dc4b64899803e004400c801d1319092627684eb06ba1044124437386e622645e68259132619744b94fc987ae44a27e2c46508d21d5c2c04fc18eaa18ea7d7c4ed09ca104cbe14fa9811e0aa27a3c74f0b013d16ba190769e330deca844c9f993e0b1415b8f029df300bc6974ef78ec61dfc911416b872605aa770d6a927de085c9884e9da1d6231cbd64e7584ca1952732c9930d4e266a4e1c757066926fe4df83b51385397e841897c9cb31374008809107c6023a6c1c5f7171935d64be83ad1305359e4c28999077625f2063c6d5018d33b6251851519da021269fc4a72d813446a6f838899cb055c2669566999b09ec32248c1831e2302663c04d2fbd2b9e162957a90ff21fc1d683bb15cd32ae27f85712b7532a604085bf1ae91e463e68790994f159c2f44c7ba1be532cad94c5198f631440cf81a303363992651d5452599155e004800d0b0e155c2738498993f412c15a8f2696830bfc03c47a188be23722b2c94511b245fc36987f30f421e641be83ab0aca03341964ad196822b4474946ff8e721dc437f4c95882a08c422e4c8b8ee2548a63dca5918a2396c0d48e8698db39740ce8e9298a331446558b971d39314652c8e7e818b020402480c49607105420980ac91330434200889885fb0bf45814c4f85da10d2626c691251d30de2f3914682e705cc20d8ac298670fa421c4ac587ae2b12618c235243d309e1c182ff08b92fe61ff843497c70df41ee845c88770dd421d91752a11200e2b885ec8e0b0dec08796a7108a213c8a9894f0b0a1c143b54133900604ca09ec37b02792f661b6969e979b1d7c12e83c897730434b05413da2e61daa035c13d00d52e768d68c5084d71b1c13586cc972f06740d18e5e971f14042404b8d8a222aa42984b858cfa1b743634b738dde31ea5b8c6ef0f461a52535d76b221118461bd8610946f1d9c2d4495189e235c20b2c57502c9217622991c28c0b05342bc8a6a81bb1444936409d830606640c68fad013a2d0406e8ded17222e3c10644c98ae25dc20aac6072d1d037606e818d02aa3f8a106cb6f0dde13220aac155033206349488fac82ab2d0406e8199031a3eb40d2818302aa1814225820c8dd7136c2738888841b18040d787b908a6055c26692e1231a1fb4211820c8c0b2d040cc818d1f5a06940c18607234a3efc22986048c1704842c6460582ae0912264c43329ad113e76e83a983f65bd20aacb41033206347d681a503060ea40aa91a51f7d05560c181a5031a06647d68b410752113c8d2818d192a06647d68b410f8200bc28280871042206443a87ff21d644247ea867d05021b747e5869512b2189431686331dc6095494593cd01b635c40aa896a889f06640c68fad1682060c0d283a9234a3ec21d4c02f089e06bc1d484a1094618042648fb28a6f156451b444f889e055c26686010a6e3f041408fc90a7b4dc404345378946436cab9444f805e133430083a90946113a264c5050f8217bc273849710b9113e654885d1fb5037604e8199031a3eb40d380cd0106060c06e81711bd2055c264860b00f2091429e8271084a113c3698fb72256021a06ec199031a3eb45d884f9033206347d68605013a03340c18b8f12a22e446f687c10a321bc49ce867f0d2902760cc818d1f5a06940c18b4101ba027429b8bcd1dc114de29b8bcd1dd914de30287c12eea139cb5285590ae22f3477195730942543204ecb41013a06640c68fad034a060c64e8c9f20ee18047f287c12d4a15642b88fcd0a6e3f5cab984a110b914de252957281bb02740c680dd1fc514666138c310ace54f206ecb41033206347d681830a3214dc9c5818d16e200cc5a081991f5a1bac7d8957301ba359a375c0970dd6033c7ea4b7180664e6a29bd3a70a6d1466250851916e62dc49d3922c96e34e2c5b84b73894213e430291a296e33f542528fde8a33128428c922c96d74a2c64544978ece1d9424b4b65a1da44625b1c4530f6e470a04ec09d168306340d38fe8813b06940d78199031a3eb404e857128e915ee95495a6802f13fc2dd85bd255211fc2bd8016813b063404e84a91fa1005e27384ef2516192400b862290bb14143e0939d184e17bc32484e70236005e00b849a813b06640c68fad013a3f441d4c7c10c025b74b52409d833206347d68601013a06340cc8fad03060ea4043927116823bb21d4c52708963f4204ec199031a3eb40668183089e14d41d48087103a204c42e8601013a2d8c8fb812702b2018c1fb80391fb92d8e0678ee2813b021c40c90eb0a2200ccbb49631013921762548fd28753113c14e87c1171a2cf4379829d0df22174340968d07512d86371951096bf1b543cf4ae38f6e2b8a5aec3870b5113c62dd84f109ce19025acc4651dea119c77b84dd09ca2d625adc36f04112d6625189371df12d5e3d187af24452d5688d824e96a7346493f43318ea20cc2460c0b50b66) (q (ReplayFast.packedGroup 6 0x26544c283710fd6265c3b6894b129e24b44028c4f13062f649a940db81b608dc1ee8976846f08dc06d837d0626052c04a846b08ce11741ac82491f5e1d54a05423792ee036c1be8237012a0ab406d837d09ba4504196423789da1374a4e869481ef052c4b9899901b6052c222837d012a13b427584dd00220064547841312ee2f8c1ee949d0d2a264407b81af0e82260c1db877512da22646758929186208dc4c4897100e225ac2f485d106ee38ec3cc8d8704ee2ee44af40f789ba00448a482a90362023a06dc0db133219940a5844509d600744b9899712fa5ac44a2897711b203dc5ad80cd04d6396422983e3079625b40bf8983109a171c3c0426b932e26644be80f70fbe44a44cd87711a8903de06d814b12ee1114547841312fa266404a84ed003213941d589a7076a260c8948ac5015241e413582dc81b702543058999132a265c4be866501b625ac07b83ab134e359c1da8c310822260a07bc60b132a265c4cc8665029625cc4be80db12d6321c4a7880512ee3fd41bc809508d6119c0d78b5b01ee19bc21e87eb130a434c5fc897a887b13ac26e801d1cb20f8c1e5896d02fe222456840f7829625cc4cc8997190e25148bf894322a6007c0088019003a167c3f9898d089a114c2ce40db829625cc4cc8c87128646bc36d80f7129e20144a28897129624b44bb837912fa45c44c38659137e06bc5ad80db025a10f44c249bf92fa266404a846b08d20eac1da8983054a18cc36c915d1cc926f62518e06934f26644be83bf12d9182e0a5848b92e625f41258990888b25cc4ca82ed13090fce00c84e50c150dfe156897685c326f44bb423988d611947e0414b888a0fcc04a899905c213b426e837f0d2a052c24582390fd6108439b846924821f348c8448b86260c54017848b20ed0fce11c82e1029613b426e837f0d2a1fac210869b0e6e111404a92410f9a0a84312827108d2464401790e517d90dfe0a5823904c2025400c89a7137e0d3c1a5837f20f225dc04a89bd054e0fcc0de81c9040d26fe11c8261012a0a3c2228c7902960b8439b823904c2025400887eb08420b6492084cd1b1d26f626e801107ae023c15349a7812a1d161528976891726f44df414b8472025417e841313320b8427684dd002200643a286950d36198c4cb8073029625f424583ab07961f7e6a287751305122e2098011003201cc24582a28e8b0e0c17e841300321d1472c8ce508b91d1615389768e6f1d8c3f546558daa269a222c2e11fa90ffeb86946884730b8427284ed07fe1b342b280951332266c4bd89951326471c4b38919128e5ad44c887eb0fd2265c39c876b28d20dec4be896b06261d5411c844504922f8a1ffc2e113320ffc3ef86548d630adc1628f068d5323047da46558032007c008801d12f626544c689970caa1ce44ca84ed09ca1a84365865f0ed2261c4a58529125a1b5a32ac7390aca264c35487691286252c48a892d2d6a264433189870a521b5a2b2c46b08ce39d21ffc99905c226144bd899505d60ffc27684e5132e1ce41ba85650d96099432f865b0ed655dc32a456586ea1ce49a9856513051a7e22082a88ccb1d1439c89c089171374008808f1cb230c21e6c3cd12d9102600f8011003200744c2898d044225aa170c48b05c21f744cd42e18916266437284090822198432e80950ee219941708993132225ec5a586b1241654b2332c0950cc9102624586610fba266c20489d1139e2ad44e244098cc2122c3ee899b0ee2265c4c889830812459434f4665803213948978a1b0dca4902305cb9f05b9122e372809500321394245912f14364902245c9850dca1bbc33086650cba025400f8011003200744e689991326261c4cb89910e6e0dd43b58943122a0b744bd825d07fe2d2c489960913360aec24587db131626343058971043254645ac83ab0776090472f8242939b19944c386ef012a402c4c2865d1326025437286ef0cc2122c4cc89971322262c39b8375139a182c3b58d1912e2250c4a782e1122a20144bd8b4b21aa266c3ed898ea017119c829460b88d2119c30549cd8cba0044234801909ca1c5cb314565876253ca04ac56505ca266437e8283132e1ce43b4894b125a273432a865b13262654276846b0db21a8473286a912f60bdc21087d30e36025232ac99508d6119c333865517b31a8436c49cd8aca26644cb87390ed2250c48a86fd132a198c32f899113265ad44bd82f712ed1b6e23584670686096412d8bd912f6264c4cd90d10d4254722b2c99912e61bf44ca8997190e250c8d785650db61fac4cd91c7201625ea36dc9730dfa26544cb8c87129e20144a2889708d611a423387df130a0c1c62790d3130619bc334915d0b3e16643aa896b131246544be4565933225cc37e8995132e321c39c801f0022006400e898d0fe61fa422884570db625ac4e68987209619644c8824b12fa456c3ab89890ba21592825c9990dfa1fcc4cb82e512e6402c4bd8995190e252c49689930d521b6281ecca10fa5402e17c897697b311ac233825904b625ec8698992939b265c4b982e5094245c45ec825912f51b6e4cc86fd0fe6116c22b801f003a004400c898d12e626544cb8c87128a45fc4a191530e723fd42ce89870a52321c4a5892d05ca1b6a2cec59d0b2e26244c585d1027657044b880cd2f191cde23584650e6e1d0439c863b1399) (ReplayFast.packedGroup 6 0x5aac0a54011812a2614008806b003a179c4c4846b08d21ec43d2801912fa0da400f83ad13060c540b9873512e21d9c4c59193132d007e03580110f7206ba00ec01100d625b43dc801912fa0ee40d7401980d600443d287b10f7211ac23483130e6a0d4419880190aea598200cc4eb09ba1c4c8c2401180d6004426e80db0122023c1f6809508d2119c4c280190d1e265c3ea875b003a25f41b8830d28d21e140b986cf128630dc4b8897b22a6262409d8373131625ac2cb893e803b036c00c806b09ba004404780910faa266c04a898507da265c34787510e2603f43e1896b13121dbc10496ae8033007c00e80110032263404a806b01be25f418987511dee1fc206fc095130a03d4035801109ba024404783ed01be092206dc23701b508e611c8990846f007c00e80110032263404a82e500d603d44be83130ea23bdc95b40f5812a26144cb837500d651a44a7880521aa24444b8898302e625b410f83b90671037e1d681ae81b702544c280db00d625dc1f681af01b625dc07a80df041e08dc124806b07da260c3c28173189a25c44c884010876265a124c06b1306265436782eb12f508de04a80f52eca01ac1d6823716ae0c4c4be423780d6036c4bb83ed055908ae1c98fb481eb037c06d806b0faa052c115865d046e02540358469003213941b88173048603d438b899712e2262413b898a846f01ac1f584388463100c1fe89c6845708c40a5806b01b608ac1f5806b0ea21f544d8846b08d2456c12483510e6a1dbc4db89a9137226cc10496b2845708c4035846b08ca08ac3a6823684ef0dd48c9424988d6119411bc68d0c7508c603580db07da45b207ec0fd046d0826201916481bf265c03582310412037c23584690f6e33648f740df92ee037c1188209012a01ac77b916d0fe108c603580db012a102407a8713131e26140358375043226244be95a112e21cf44a28173112e260c1d68327019a07841f6897681bf01ac3d787b306fd036e04a806b0022007406d8409048a08c43a787b30ea24f3c3d78c51133a26944d180df1ec108c604a80db08120914104806b12da3344235846923de09dc39a420993625d14640414b812a261206dc0db0a6a007c00e8011003226341048095130a25b410f83ab00d611ac23491ef1dee266c4cb84030e0633444c4814d1f8a052a104c7b300d5036e03584eb003a51cc06d88b712d9036e736896c812b036c035801f0022006400e8989012a083c10482312d6e45e44b580cd132e1f8c3f2837b132a2634382898b0b22261c29485fb0ed908c600f801d0022006403580db131208c43a780950296178c4c685c712fa083c4b08248841301ac1f28976829711940088469003a46242c0409580d6036c4c4874f046225b426e8011011e052c04a83e112fa0eac23284690f72265c2c0836f019a082204ac46b08d209dc170873506920252170c35106ba11720a5c4dd002208c404780db00d613b4235846909ca1f8c3ec845b08a214d44c4896d132a1d3c13b87350eca55b40a5427789d600743c287a502fe39b2118c97700d6036c118898901eb03d413b423180d61f8c1a180db04620be44c4896b132a265c4bd8ceb06f6363439f897c846301ac1f3823105c20d4c22e835106922d5c156435386ba0d4c5ab869e868701ac3ec899a85c301ac1f384dd05c259641a18ceb0fb23dd41b8c99b12fa260c22382488687036c4c442e181b601ac4c482778e9e08da118c231046a083c03580db131225ac4b88ceb0e9e08dc086897d019a0db409a884f129e0926a348996846f119423485e70b01036e06d806b0fc61f644ca899b132e0de439e8d8d0e3a25ec4c18413079d052e7328d9881b71564035897301b61f642b2814b132a39944cb873d0ed2250c48a91af046e2644331806b00321f9423484e50b421c5c2d542378aca264c03587d91336244c1a187ca82971f8c03540db80d61f8c4b9855900d613b423484e508ce036c363865f0fca571a06dc7d900d502561a9845c80d7052c7fa80db029625cc4cc8237003e004400c801d132e0de439c876b129a2434124898500d625b404a898d043e17542fc4095877a1ce43b5894511b21f6c4cd840319161c344c4859b12d501ae0a58973046e036c4cc8249130a265c035898f0fb6266c39c83790ed6250c8d794f080d7052c4b9806b046e036c4cc827712f609244c28977132e1ce41bc876b128a236404a85f523c21fb41708fc90bea26144cb89830eea0ff4870951907e64b544c4820f08120d3425d42e187560ec489489828493265c4cc8739029625cc1bc876b128646bc06d80950fba266c3ae89712d16260c4bb84dd0022092213bc2e7130a1f744cd8997081a0de4135c73915821daa124c3cb158a3ea211bc6ef01b503de25289bc80d726640a5897301b6007c0088019003a1bbc4cb83790eda250c4a2894f235e236440280f7131a08dc3ee899b0eba25c4035968b130501ae4cc80db0fba266c03581af0dfe0f32035c14b012a11941d5806b0916269c65083a480d71054008801d06fa456c196845d192a1d5c0358100846f007c00e8011003226340a58973132e0de44cc8095130a1fb486a89711fca260c1248d67046e25da124c2e1035d08de26e80110f160f441d28fa881ef036c04a87e70fb626144cd8403086a0eac3a240db829603dc06d89731332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe425385271d0613768d884bb84e22f521fec3430592408425383fd0d4211ac21e848b097609fc067901689773a1c06790148917143425391bb2b562f5c5e984391d0d11ae28684a7165a18f4b8488c9119649c447180870a5a11a613f8e8687fb0b241a190210072129c1fe843d00da119a181c039094e1a5c51a8e9d101e0194138830306120abc3ec95931052232cb8486a71475119e74680cf203510f672380cf1de90ff6164834305ca408401c84a70a4e0dec741901b296655c422286d90c4a460c49589531232021440c91b1118e24bcb8442c9859250f41fe42c987fa0b2481a440991c2237c47188bd10264e3c23943478fee18f4464970885930d0c14f8a1300220d0c14f86f30a0e408428684a700b20b2421e83470a5e14b42fa90371d3a22ec5b9862508ea32dc204434780721434253846111c2237c47188bd21d6231c1b4881321e6520cb84953900ca097420581130ebe09f41a388a111ee247c23386af29f9119e80d892f08e910f6008850d094e016477a8c19182a14b42fa8b7308131ed42048d2885930d0c14f916f0a0e0dec7b18ab70126403c0df83211f5a289c1c996151a3628a2163c50d094e118447088df21d6231c74e90f329065c24a9c9623058e1abc164811304fa10f444e44658a1a118447088df11c622f487588c7102643ccb8484cf0d5e20da21cc0390a1a129c23088e111be238c87588c7102643cca4197092a72019412e840b022609f441a88a110be247c3218615113a16cc0f843fd87fa4d9481a43fda0420d0c21c90350d420ff4172829f0a124ce43128445202d111e0088039094e237c47193bd086a204c27386bf00ca09c4b3c44458072143425384752a9e22ec46288c7102e5c24a9c94f700c910e68108039087201b481b443986863bf41bd903687fb00e425387091276588c31e88e111be238c138827d117a204c03184390dd2277c1fe443b853e08521fec6e90d42129c28688c72a72043c87582710c7a10ec1fe9019053e142459695871dea43cc21a82af2cf110ee80a903118ba0a7c28496f0887324ec46f90eb087610e221ec8350b664aba21dc52726ca40e402094671dfd10e6253850d1276237c46395390072238c4098063021e43ac47088bd0e121d7cb1184610a4e0da421c843b0082519c64684cf1de910ee1fe901a887340cc02094671df510d601c90eb118e564cad19708881b17d41ae440989e2329a1a1d03506863ffa201c2a32a090f96253968086870d0c8108b0f05d6204444083e508064424746867d0dbe355a201c3e5068618d495343e5a0420d0c175881311c6204445e886f04f6143425396230a5a1b4c20183e50cfa2db49bb44038bea11d42dc847288031b5436983f315423a32170d1b10f3e0b8413886d30c7a277a1a1c34320690ffe4638813099d0ff68aa8c5c86870d0c8108fff161e3a221f9d01b16be3a021a1d365068640847ff850d094e016c1758811101e204c45e88c711c65c24a9c852d0c7a160c1f9862508ea405a1f9d0170bea1a8423a84730ab230a477e83e78dba19f42918b850d960b5435e964d0b490d0e9b2902106860f9680d83cb1fed0f8674e88ba879f443c13d8b0b101e2bf41e6cc2908e50d0e81083cd079e0d0c1eec6d51ffd0f4645e950719190d0e810850d0a4e400c1a1910e879f053cb11870911c2237c471827b0ebe22f44638813200632c42678c8c879b40cc7fe83cb84f632d21a1c81311c60d0a1dfc0110cfa148c03f850512a21ea21dcc6d506e50ede3d19378874b16ac19c85a886ff16cc7d6437b8a4e0de6020902086e70adc13d89d486e31b0cbac436fa5823aea1b4c3110fe90d763da85052e8230ac2778a8286a7469479143439ffe40dc81480c720410ce63a9925c866316cc8f9432f83a245bc2df8114862b411c2258f0a822b0304014938302f62a2c10594a7022a4f3c19780fe81ef03dc82684a91c090c4e28293e10f8232ca186c2a31ae50be61df8a3884db18ec12b84ff25524a2c2b685ea84cf0044133826d00410bae2538cae85c35c2413bd797010d09260ea88888473327c8794237914e0e6a118c2d31269082632d86c682f3143416594b5092105ce2868c150a59052e12d864281fb0d3c92740f5a7c6358a06fd28120ed036e0de877a812b1d9c2d0406b80d612942518e3480d738b425490a4803b4a143384019982a54ea008c01100d611ac23487e10fae052c00c863d132e0dd406d83130ea200744ca899b1cca100c04a84350756037c5ab87350ede1f1c4b389472a1208e206fc3512d35025645a894702965aac4cb401d81b601ac00887e1012a007206dc01100d61f5c4cd8997003218f40a5801100d61f5c3f0840301b625dc1248777132a25f473283fe81b7265c06d897d14be052c2018997003218f4008806b0fae1f844ca8e6513061f1ca34870b128624544bb86430d9e2f3206dc14b0806265c4be8375003f0eb4b514019932e006403580110fc2265200cc9930eca006400f814b002201ac3eb846b08d2266c4be89730806556c6ba83150f0a1cd43a6848a803f00643b2801100d61f5c3f084ed08d611a427285650d9a14d48f78977029601ac3678d75035d00762228c3312ed0066008806b0fae052c3b2875108d611a418987350f0a08c43b784670032250c8d7899b02f21f1c68e897a8033) (q (ReplayFast.packedGroup 6 0x1a36347868d0d3f0a8c509440380221b742828d7109e2100a346ce7d0d1e128c346468f9cfe396c19084a31d0e4db44618875223a093431282711b15165e01f806c877b001c74442f9a02e001c17c83a79d12122c251807a85f3001c1518597035e0e9c2df80c10376306c54589ed28e60e8c17c8a390e36289c1de971d22b50e9e7d6839314520e9c8a5914908221c6c51c834b1456456cbae468d8a1a10047468af5029d165e00382a30916149c0d7859723a2128c8be8ff703564dac97f8ef48b2f3a1c7fe938725fe3bea1e0c7210f41001e16483c10b2e001c0159453234a37fa003c3c10b2e0dfc16480071bee554c8114007a882141c89b8dfd02d24f64aa98fad0306118480c8eff035e3d84251803f00da0c8405a8007223a1fdc41f882711925f1c07445978782165c8d2848a8b6f1b542db4597a0420f0424581691f5a0dfc2cb803f08c244dc7af80b50ff220a44ac8ffe8b2f141c9ec81d5030605a47d691371d9a3bc477a8ef309460c8417382cb099a17d414a8a508783122c2cb868d0781199619086648d1b44cc14d802328a606bc10195550cc63d82332c4c325ea11ae2358a508cc70c8497381830a060a2c262923300f231c431281270ab2175656d8a8101d5165e1e091330b2e0a8481a45978b2e5bbc1e045978cc60f0624585970781172e26f81148b2f008ca299034878340d48108fff0782175424543c18b9600fc1e0806d20050f061bf83c10916165c2e543c187823ff2331d36f09150f862b0936d07c254da063c511018d197e2a894dc8bd7324461687a5231617aa2dbc2bb2a25036612680d911d90a5619a90830ae616aa0f7c67705760a543ff9127110220b444d889112422f2c88c85b72cda1ae40f789648c77128c48146158a86507c1cf87a70f21182e09d82b922ce244a2eac5cb0baa40822fdc023036e03040a88933278517e62b085da8bab17542f3c4a3202d178e01181b70182054461a94a72785175636e901712b2133441485471196189496594dc8b970dfc77e45a582a22e622cec0e9000244622cbc5970946406c86f882711024b6480d45978e2a2564413882921d622f446588df2b5e56cc2968583203617d49b6957502a23d8a1e0c7150782407a2b2d58912b1151e28684a32922317423a82e9234d107e98392d28783405477d9033018f437ca6580c686ff0b242a383c1091646941bf848b0a4651e402383c1015600ac20f952500b233644d6441f86fe122c1e09133083e1394152441f87824b9c0ed83c10a064c7c24543c186fe0164293848b083e0f04275c1690a4651e49c2820706c611a220fc48b0046149c20f95250781107e1bf848b0a4e107c1e084e580224e142848d7102ea4f6220fc37f0916149c02c841f0a120f0220fc0112a66148ca3c8023270a02ac03e8b7727b20a940ed867d0dba55b409f828d0c42107a1e0c44b202d0dfe1e0802b25ce0dfca3781d51f5a46941648df11c0237cc14a872716190dfe1e0848b06fe4dbc811437f89160f0438a84e506fe4dbc800437f88c24b9c899936f20620a94b4181bd06fd13969b7903887831c5416484eb0a0e44dc1e08df71ff2409481190111eb2008c0b493d92a4a3eb40c19109200e02d4190888305ce20f443895b301d211bc56d43c189ca141c9ec81d503062ddc0b48fad008e008c89b82a507823ffc15b86d52212220c3ff9127107a239444880c705e23d5c8028271064202d492d807087833eb489b85072006406c7b1900f0642128c1c9911d0c4a0b9c165814f0bea1b4c5b88c39074e270c52642e78726238446f886f11525a4c12682e7078113ae38a82c920421394023802309d6128425180751fee406c13882b70daa2752275c4eb1ffe13b657a95b289d7011c0119039203640cc284952527b2403c0c184cd25fe01cc7b18127100113966f88e011bea137657a80c689170b246fe446b8aee0cd2234c0110cfa14246b886dd09e24dda233c625087b1e4c80e44398cee16cc1c987210e6510d601c846111c2237c45e8c8d0fee231c23a84730b6254e4313856e87fb00e423088df06d2237c21c88c70ebe5c221bdc7652ee5024693280090a461ba453b809109c255b21a1c29b16690b261fe82c90686408428684a706f63a2c21a8eff019e406404391bb2ed220642fa8127118e54e426085712c0110d674580390a1a129c21a9019010e46ec40c881d0bea231c409953900c613046224435886a40e404b86e91d16334c66b82e500721434253846104ee5c2431e92a50ce613842778087236246ec410881904ea09f42fa87ff0fea33fc14b82930216523a21ac4351d150dee1fe83432042129c02c837b077e10f406796d5202d10f61648e88877f19f43798523165a55b432383be86f70ff4164834320421434253837b08d2119c043879f10323a74b6a843c88cf129cb6a846688d300e4746806d1c8d0dee1a186f307fa0b2481080390a1a129c293837b1d06021c8d8881904e2231cb84863d1542041c80d43fd87fa40d221ac52700824e2c77f43fd85920d0c8108039094e1bcc1fe863509ca1a8433e846b09ba122c2348087236220641388435277a1b0433444e58c6a0d0c37990210072139426e84eb053a01b401c84a71d1a46c44a98271143a25a2275c6350de601641818cdd0b95137601c84a709ba391a272c3432042) (ReplayFast.packedGroup 6 0x237c47f88bd21d6231c23a84730c4a156480e93310542151401f8b4921e65374be295ae8a8b1e4c21e81011dad10f621e85dd0b663baa21ec1a32019036682e867d0dba133413c850d1e7200fc06c882712a9036601f86a1094611844378881117a11d423986290c4e256415a87f710520a4c1888545119619eca6e95af0aa21d7c06c42798a4655b4139c0231b1d06e607380070372128c36e8ec10bee09cc0b98da284e754ec471881304a7443c6d741b9800e06e425186dd04a609cc09c85f702e63732139c6a1094614347048f6900721c2c0968811101e3414aa788bd21d6231c2fa862508e65f1cb8495390ab23c2431e82598b060f9a129c6dd0a1219f435084a304a604e42fb953b11c2238c47f88bd102611d4239910f0c4a07a46da9331203a1a9c15087930b5a481c6e7425384a6053c1658e390bea128c286910f1022203c45e90eb118e11d423997dd2e1254e431285590c7a160c1f38f3884a71b74284867d0946238447188a9117a204c23a910f0c4a3754998901d05421e4c38981ae8373001c4da867d09461b740dc81af20ba17dca9d81a311c223fc45e847508e618942ac901d0f2604042ee85b31f7106e636e89b50a1219f435084a3037217dca9d88e111c623fc45e881308ea11cc887862503d2156480e8793020207942ee85ad0b661a9c6db41e58346062c6f041b9936a128c0d7842f1c72443c40888bd28b226d40d786dd0cfa22a445e84750c4a40743c992151fd204065cc8fa724b1039e13984a3000e10f409c953b11c2220445e847508e6039c0f2810122123972080c00704e610f4251953b11c222f423a847301ce07942ac88df118e054412984cd020239248df95ae820325bc251953b11c222f4239855904b2011c8918285099a24cc0a88025018204140808021037232e48ad4259aa76238473785b31919094e1398007087a54ec4708881094622f423a84732212039a0f2c13904a607947b54253894654ec47088bd08e6156423a862711be14340a889b5173207940d7825325fe0962129c4a32a76238445e847311be231c875850d08c2345c01f963521e65374ad78369191e1abc129910284b34b2476f41e595ea54ea073c55b0ab2189c31486252a76237c46388e5112a238409c84a30a1a039c7358e99004a05440f484cd1cae011c891827103ca1b4c8de866683cb302460285f70a1a118417a8ea103ca343c73d41e591fe062c2d994b10bba1dcca0c40e782723e842ac953b0a1a05445cc80e71f7a4bfc5548f0e81cf15640a88b99136a14242ad953b11ce21ac472889511c207a497f862511fe17dc28684611e363bbc0f281a30b6652c436980e70bb907a6a9d88df118e43ac251803f169243cca6e860b2b5d07966c988a90bee14342308f1b188e3bbc0d1842f2c260bd492f94b103d2079413c82592b7a2284309443da186100482e43c98dde29fa139c4a3000e1c0ca9d88e1117a11d4239862504e61c1470586d30ab254ec473886b11c223fc2fb850d08c21b546d99739136a386c0d1842f045a049c5cc8def0b6652c42ee8673087909ce00387032a76238444081390e0a09cc6ed91091b9909cea9d88e1110209cc6d191091b6509cea9d88e710d6239444a88e1110204e470589b5221217dc5e38bc31c36068c21782f524be584c116827904e60f240868845026d1c16003953b0dde3052381c7050e051c4e217819b19b51c3674986d51d891c1682e86d521851c0e0a788e31026238444084a30e061c14385c039221e4f747b44703829e23844408705019a1c0a384c12717311c1671e91091c111c0e251850d18ba053c471881311be231ca9b87472a725e7cae246ff9d26443c6d646e7ac5a466a36dc7c10d29001e0039020873f0e7c4d546cf831e3eb2366c0270ac615e40a8862515911b1e50195d513e11b06262828b0dd219c2164c4c3008e009c291807f263e05442bc85631266456427082850cc2196cab691870b4e0d94062c61d0239001e00382c91bfa4dbc81a40118022031235fc01116d51af6008930a823b004408e406f802201ba12fc01104bd1a9e0088d70873300441cc464180221902346c01116e9179e00886e689eb00448f344f1802254ba26ec01109e900860088020891706547d643f383c227fa1dec7cd23165042003c007202d0be687982af0601001e1de84a3000e01ec2454007a06a0ef400382f9059237f42f383f2881b004449c804700fe009420691230c4a4a1433380bf28751036023912304e209421f9c0110a1a016420685050f82137465b8ff707e619f43cf86d30d2a13c46b880871dea206401f965a89bb143460e9573237630ac36985590bea242a206c40d202d0fce28683f2881b5a0420684dd099a14349e59573237618942ac85f50f6e47b457183e3159d137633e86d30a1a016466493cb2ae646ec61086250ab217d477d8939099a34241428d48881b1434206861709ba143404395732376208c2e4873289bb13347b181512ae646ec2ac9412881b3ff45af90328803143426e43a7855e4d7217cd01705f2001c1d342f9a02e0be400382c90a4e1a342458401155a515c6768efe88031a9c28284a30a1a5a0436984010cfa021c40e88bf08ea1894151869888031b4c20081af1ea6069420691b88d4f078452c84a3099a27da346cda10d1a3a2a347d6152e69))) (q (ReplayFast.packedGroup 6 0x594208dc2f520124edc08d470580463c946a095f28cc73d0c556909e83db198c0d74019800e430400c81ed1c7d08460de92e683db2d3c46f90eb21e6231cb84825d0ebe129c286953911c6204c47088ff298a07ac0f6803f0bee1184ab593df06d209f410893f8826f0b4c1bd4019800e006486081371c7d111e57a8a4483d315646bc41378072129c5a788e310264f74473886b0bee149c0f4806504e204dc84d8503085a010409d92e70dd20b4c8f181832c5e0c1a216d3fb1db104ee9fd8fa2826f3db4a429048823710bca0240198a1a001c25190c10bee54ec47088df117a43ac4638019007e2d24879963529ba56bc0f6825d0ebe04ec71f4019800e4304a9d88e710d6237c46388e1117a04e42fb811b0946143423084730ab6111c00c8dd91b8e148c93291e303a600c40f181af091e1fd40d1951b022208a41128807085a211c09b40198dd2006400344478a4e111c6e380411c85111ea9d88e1117a128c239850d087a189c471881311be231c09c85f70a4e00e468297092a720194093812b04ea111a33ac67b1139111e3af855908c21f2447a891b0c86010461e8ed922062e6433a94b11dd90ffea50821701f1046e08d90c08277118468295f506d24fdc09d411baa76237c46390eb11c222f4293844b09461434230843d0c4e11cc08d803f21e658d4a6e95af06d21f243af825d220623d42d8891b113a04c633a86428237371c0f48f0c820f149c2258f3a81b3036408d8107000e4dbcaa981311d5105ce00694a882631bcc14581ad2aa6143425181392a7613343828031007e448c722410781b2046c098800702e601640838b7d1b4e32f428093fb18ce36940f08b971b3a15dc190833513e1041e37984a700722d3c46f88e3118e204cb84863d00ca09c40838ea882e7001c08d80d9026217dc6d784a30de605ca098c00707fe04c221ec4a31a8654ea1ffc29f0dc6016404893650e16388428486e3053e54443c98059012219f403e85f7094e00e45a788e111c623fc40993dd088e3b3c4da8b51087904c614f80070de64d941ff870b1c4214242fb850d08c2129c01c8b4f11c2237c47190eb118e204cb84953927ba1d7c6828065026204ac13a87131692581c1b4821111422ce447c85af0b091c4e2868f271d9e26d45a88f1125923b8a385c5090a1a118425181392a76238446f88bd21d6231c00c847508e6189431386990ce652c4385803f2c6a5374ad78369113a1d7c2d891028e1736d45a88db687ff142414f85f70a4e0104a2980930052060c1ff8e250e1a3e121ffc5f70a1a118409c953b1bb6320c63f88e111be238c45e83ff16711c1647088df117a231c23a92a10921046e06c8ec105ca001c02c829f0a12046c99c862501221c2c251850d1e72350c0a787052e59024614f80908e174d9484a411b8236430c2cb8f388e0b43ac4638e9d21e658d4a6e95af04ba40fa1ccc0390946143447088df11c622f446388132bea11d4a9c970b27ba18a4bcf411b8a4e010486140e78c8e046a06cc0d90732039a381c61f0ccd0e66003870326de3aa49b79047148e01649b784cd0dba19f413c83990a1a06bc2178f23007e3e044ac85e394e2209c138886f13f234221ccc70500b2133436e867d04f2008c284936f02a226d438981a30e2a1c2c7e881b70182178c13193c3022a0d2c27383988e2b01649b784cd0dba19f413c8f228e2726d40d7470b807e17dc2868b8d10ee245c0f380b1104e20ac47f886f10d235e4114855905da50a2382d36f21291c0e36e867d0a1a016438187050e163a3c6d1850127f6319c5c984a718da15643c98d508e171b7438584c10a0218d463381e916fa2dc46ad470d825a3412385c1e91b4d1c167538dad1d26130431a82eb101e231c96597088e071b74286846126ca42542fb87031c06129c01c8b4f11c2237c68288c7025604b4b8495391eca18f44da81af03461c147818b511a2e3ec2382cf65136a06bc44088ff19ce33a4284867d0a461a9c36585ad055e176c2ee829305221d0c2a087950fee19e41c997248e074d940f48e208d5f199c30f80208473166c2c98a7883d32d3ca5f82ea81cf0364286800701ce4dbc0f48e8f1d4e3ab42fb86d5045b2bd429841e9800e01640f4822d047217dc9b78a45213908b69b79099208a08b44e48f2087932bcc413422da6de34d401184cd008e4bfc91e952500e63dfc142961520d650d421783211466293a0f4d36f11c2237c473886b03d208b411cd36f208d08b62fb90eb110213349b7822d221208e2116c0230a12011c9ec952500e6060c093822d085e4424837423984723c9a0f4c8e111024264884904481cf0364286800701ce07a41e49651169e36cc36a8da28793238c40983c91d1e368c28093fb094e00e49ee8e5c87930f242538dae8793238c40982eb1b4e36cc26086d5079107a67538dad0e1a06e626084a70791039e003936501ce17dc0dc8b4f1c06291471241b9a6ca411c471881311c2220417591091c49039e82290990772387a06cc00701ce06e435084a30dba0364760953b11c2237c45e88c708ea11cc3578e95099a128c31285f7027207a472291390062199c31e81788d5f156431286dd0cfa143402c860b8a4655b4266893919ee199ca1a91bc8a8b50ac2d340d9899a1b7433e86a109460164284827901b204e42fb953b11c2) (q (ReplayFast.packedGroup 6 0xadc5364725a09231ec79244358a124b0421a4669a90a0d1c29387271c46383422580c71b8d05e6a4283470106122400c852702f219a44cf850920be10f40638f3a8cd30d1c3938e3a82f305e44cf8e1e8cab09c439244658bea5b8a1a3c727094e020c2448019290a1d1c1a392c1228210d40e981af218210e47f744358a4e10f422586551fa643e42d98d0a868f00e404184890032070c01483cb068e01b4253850d187a3c946208f3b029a10d43a243478072129c230905f2092340467e8f0d08ca053c3698e9d101e22ec915806508ea02c41388625068e19a23a3c727218d1d1616587418bea534239fc597080236fa39ec5971b751c9e041848911d6006236dc4a70a1a20444078813117a231c47195f52a720b2c2ac950a8d8719cca5846838d861faa318c4a7153516e625184a71c4510f6225909687ff3b1c9b78dae877b3b2c1de8db282f314242819096803300640bc85b907fd0efe29185050cfa1b741df86a72ada10f22dcc05904263b1a201cdb11b362df4282867d0dba0efc34a87c1080510f620184330db50ffe1ff8179007e01b476443ff87fe05e421e8ec68a971bbc234443d803205e402c8bfd1d521bbc31843ff82f2394c1ff843c8a6718941e6443d82f2149c76480411d290ffe0bc84011d910f362ff86ef0e150ef69b78eac82f300640bc843c873314cc4ac42798e26112a101c4cd05165d4a0bcc007040644dc0bc839900b2084e36e87b50bfe2bc41de41798d42016423684a3042605e42fa87150da63e7c6c883cd1c7e008c26682790ab2159c2b984730d065d2c45d90eb277a245c2738fef04920a2c1528d4e84f353fc2d08fef0b062e9c48b421389461a8402c827902f21c5436985f507fe008c2668aaf035e084c2ac854a842719f423988bb21d64ef448b948309ce084c10b85b90642495a2dcc5071e9e06fc592454b812a11a629f84331a250ffe5de87b5077b14fc91f862d08661f348c58d1284f31a841e68c7502f21b7469083fe8407080c13c8399a87a426a13cc059287a1c4c7914203800e118402c84a3226e080c13c85270dd20e641de8dc700461334145946f2882346c77681af0726298a1decaad0a4649948f194411bb2509401881e3035e37b40cd80b507264c8a1ccc0912aa6371213cc5270e3a141c02c867d0dba0e642fa8469099a09e461d87b50e1648fc3168433077911a65de84691b890e6636e867d09460b2c47088bd150611d2101c4a30d42171c2868399029e080c17286d9125623cc2a58f3f0072141c9329441001206bc04781831f3e4f7409683211022203c92b883b118e438ca9c80b30f91080e2e382030732053c36985f50072128c39085b910224f741758f6a8b7322f4afa85b908e91c86293871d88963cfa389c67d0dba11a4291956c879b00fc25193dd025a2044407954f117a0f3221ec0190e2610f238bd43d1fa510f621e8597218d092628382488e2b128c2869537029e1c1461488de8e27006421e809700fa016429381eb8f6a17fc3778af10a4a1fcc38587e9082e57743204179894600fc68a82cb02f207ac47088df117a43ac463847308ea43ccad7862704ba1f248b386428e171ed4578853e887b10f429387150e261c5c020870b1eee469484d4717a87a427a38acf3f0a4e112c02090c68e2750f4792470ba87a149c84f90490caa0dca382c50d09463172309c635213915163c99214887b141c02c87b50bfe152c21e8613287a1bbc79185451c41184e02c854b0c264d941dc90468c274d9484e454b8bfe1ed4283829f0dee2dfc34d8af129de17a221ec4a30a1a001c02c843d0a9617fc3da86ef15e2152429f8625273a317423a81d50daa230c0d78f6b10ea2b6a2a5c5ff0f6a141c7208f410dde1516266802316ee1fcc91e8aaf098b28cc613443d8946171c01c843d0732053cad986d319f6152429f8f6b0c4a567221ed0651b3209ec3778d21137508e6138926684070e6416541ed864204b4baf413185ca0ab409840d9835a3a5200cc0d900323b1a098c1af03c210bc1908abd1572046e1be832c80e717dc2234019a182006400380730262046c0038239040610f48318b4d03d9080e1018fba8237131408d4533856a4bf211cc5f71a2e152c11c44c5898a140c9198c710ab210f40ce86250bee2564413882d11fe176c26b8f54887b140c98f8f9e8473245ca268d788273560466a4131800e430403981310272426a0a8c29b037a2afa09cc03f0bee128c21e953b1a2a05e447088df03d622f487588c708e643ccad794d32d6904c684d850d2ca2237c875963521e6231c01f85f708c2128c21e81790a6656bc31383690ebe09743e4910311ea16c448d8131298d046e286895b2ca101ce86080190236001c2fb8f3f098a31c428192330046011c91e80730cb608e208dd0c10032001c293811b02a22ab409c8f0d167e3b620a8cf25035a412208dc00700b21c2c08d86d302a23c946a08c4a82a3143429384a3155a10f409c953b0c4a3b6447088df02a222f446384cd0cce11cc31e85590a89046e003870b00b2133408d8f250a461c1208dc50d2ca2239c43588e5112a238447f85f700b6118429384a3155a10f409c85330c52189c61e8c411db215642ad815117323bb40c585b32962177433d86131012213c4ab811b0f351c2e29386630daa149c331850d15ea) (ReplayFast.packedGroup 6 0x6406186690da21b6e3428fd28da319a4061864526de3f42334c56f07cd17c6a9581ae87cf020c244801901860f9c05185f08c8b4d9408845f18d0a3e0a21ac0c301463e7c1f3c0a326ca3e02061c0830912030c00c425d80461424a9281db011d044ea4190f329ba56bc205825d022607c4388885e86ef028c7cf425b9176231cb848039118a205c032825b2b2a1434a9c810f16163a7481f40c381460ddc1f380c31e9a3fac14f8b211f860c84513832d0de6222a061c37701864302181c46100720c0c5a386448607118401c80a31f360a6c0d7832126661fdc1f4911c81870f9c1bb80c3005e0c0c2f8803906061184204814f0da60a7c59080a308c219a40488435218519a678a888b06420cb451345f1816a0a7c5a386688607514c0048b21053e14240518f7306063b54447914923bd0c0e5a384750c4a1bcc99c83031f390f9e1bb80c30072016c28685f11f6e3fac887827b1022203c4099623117a43ac46388e30daa57d423a8491091e0b2c7f685590c4a5f7431e85830bea0f9c77445f181860ddc2f880b5199a4172344c18f016a0e4c3fc8855249119a601c84610c8b57d423a87f707d117c601c805b014614347cd8f69221e09ec408880f1026588c45e88c711c61b54afa84750922123c1658f9d18521564312863d0b0617d41f38ed486ef030c01c850d06ee0b942f8936d0ac2230c45d88c52a6e1ffc46388170922123caca934300c917c60518f4f01463e7c01780a30a120a7c2f88ed7164202447d08439035d17c65a395f508ea1894286846107d252c433993ea87d3209c46488e12fba053a1bbc0c306ee016c236852707d24db446288170222112c7768be71f750fa602d846d014604447a8437786ee158405a933286ef028c29383771eda112c76c83cb079d0dde02d846d0221030e0618377252238e21bbc0c306ee0fa46f595531fdd0fa622d883286ef030c05183772aa63e7a1bbc0a31bad030e0618fb920ba0c4446081af1642418a188c0a31ed5030e061966b1c72149c22580a306ed08f601f846107d1030e05180c31e723b5c79f8eeb1182031e59081ae8187028c0618f4f28da3fa2061c0c70146030c0ab83110a123e7c860863b10a223042fa81e3035e072411e4311804600bc05193d9039206bc188856f807e118405a83e9a59e2562188cc7507260ad42668a631486106455940c39c7e390471c8dd7148e0c42051c0c31a0e173401480c323fa45bc05181c707d215ba2e6c4890b73020c00c45858f6a2bc4106456f992647049eb43d1805e2e4410641118106122400c80c308c205e49608b210222388401c83d107723d947d884358be206ba1e8c03916424b0423083d11eca3ec421b81ae87a32c8496083d1082b0bac13d8645102202d443795571f7d0f467c28f491ede0bac291951b101d044604184890032030c1bb80830912006459092c1022206bc1e888c11f710f460618f6a822300e42868461221e09ec408880f10261fdca4888bd118e0da447186272bea54e416587610222172483d910286ef4b045908dd7062306bc4608dea82f305e47918dc51e16443c4088245917a4db476b4179841e1b440bc824528ce209c1e88bdc848b0ff40a796c10db224ac4798f6b26da158445d9333118e02cc05b85852b5d05e670580ff807e11844ac8399104e20a433c867b117a1fdc465936d08e60c44ad78b890add030e04184890032030c344899f0a1203fc251909a81ff020c24480190186267c28486892136020c24480190186267c28484e109b605e40e180290a4e2ab407f8f3e826b310c01785f5048a08f420a813481ff052401780ff11be053c16586d30bea55b40848245082e04d62668ab28187020c24480190386030c9ea86890b72020c244801901861a240e193d52136020c2448019005e030c0bc86e92282138426d956d18b2070c9ea820f005204d41bb8f3b029a1d045ee43778072143423093bd101e22ec46f922b059602c42fa87f72dc504d604184890032030c0e193d51c7d030e06184a3094e19a425384a309424f6c71040c3886a020c2448019038600a42e680c3026a0ddc45d803f08c2382c4ac814d104e11cc71487f686ef43ac4ac8e0a826b020c244801902f200fc350820f019a11841fe814f079e1b64222814d12561b6c48c88492b2a55ac49783772e1204d4464810b0fed030e2e68435019a030c5d98baf1c1225641cc8827105219e433d8547117a232c314847311da56ba061c0290106122400c81c302f2173421a86a120ba00fc2448b0b2bea11d42ac8c29101e565491581270185173621a85cd0da33884b6090468b9b52542e64669a90a388a2e6d485213510d604184890032070c29384352a7e1c7221ac0830912006434488eb213508ee78682eb1b8d03fe0a490eb118e4ef4a4190f329ba598c0f182af0c7a0054024804b04761b4483980fe868f52c477541798106122400c852702f20d1c344899f0a12198c84f84a3012e4a4483382dd056a29b21a3c179068e1c9c7214179868e020c2448019038605e49ea81d3035e4a4471d84391bda4b042cb8dc682f3020c2448019290a19a44cf81490a1205e425084a319e201e482486551e4905e60418489003219a44cf8509038605e4a4284350e4a1d1416e9467058a209c87589ef191a237c2e682ca8e8b267c2848f0d05ba)))) (q (q (ReplayFast.packedGroup 6 0x8c5c08f251db24db445f88e302ae04d416540ff8172020c24480192582034c06380a302223c9411d91151db1034e041848901fe0062063c0830912006405c81b1018e4f5401f80d3021201b48624109817206c497393d5041e00fc0af80a30a1a042411e831526da158445d95371d3a05e211ec06d213d0426107850d213604241f08f9e821314341738fa281a702e40d880c727aa042406992911c75034e05c81b1018e4f549738109212e028c7cd86a1007e14342308303081214b42fa96e3117a57d4069847482131a8405c81b1018e4f54973820f02be028c11e831102120c569488dd8862302e40d892e727aa4a44711423d8d42083c286909b07fa14bc12d82f482134db40bc88ba81ff19ac05c40c7818e00fc08480ff047a4d940369066847b083c05c815f007e16dc175880f02f343ac463811281ff042406380a30a1a05e407f90491eda417c2b0936d04b654da07fc0ff0b2e41820bcd6c10213031c05c809702122aac0bc873d1c1d05e601f93650b6e390a084c0b9021208f45c090628213031c01f81090b6e431a084c03f012e02e40518b810b6e05e471e40c78212031c9b29062818f04245f980c68213031cb60810885eb4db47cf4109818e1a8410780a30a1a04248248f6d20be0b9e1fe936d04b614ba084c0c720ba03fe02d8110818f02e40638aab26ca38fa063c0c70a12418c05c81b1018e137cb0b850909c2136c05180ff004614342b2802f0da655b408487d119c103fe07f8e22818f02e450380c7047b38240888e0c818f02e450380a3047a03fc52380b9140e031c11ece230222387a07fc0ff1c75031e04b80c70d42028c0bc8baf1c2a08f44ac8399064202dc41388290cf6151c43788cb0c52197c12640c7814605e46ea40bba28616e205cc2e7018e0bd401c80bb0172028c0418461091200648fd94e5228600247768f511fa6499444784090c02053c3698d7c85cf12242dc80c705ea00e405d80b90146143423081cb29ca450c1738f511fa60c84204852d00da17d488e96e3117a1fdc23980d39852034c40795c4818f02ec0638fb885eb02e406380bb0b9a4a740e58ddf27aa37b213cc18f064227c4b25832d06fa50da05dc0bb041e173205dc0b9287a122400380c70172149c05d82e7035e09e417a8b2106290bd60639063007e02d405c81cb018e11843e082a1208e4c543014279817209e4173d441035d09e606383108177122400380bb04f10ace37e93568177063c1d580b903964a740638393017627cc1d091490c02110a05dc3ab0176382a13cc0a30172031c24480071ed653947cf40c7891216e405c80c7056611b438b80b9039609e4159c0c701724a741728527056637b47e9844b2d823bb2159c2e716420acc175827b102221bc45e8415199a556423942e78172072c063929d07a109e68e592a70d22180440140c7817250f406380b501724a74172852704f20b9c225871085cf09e406380b501724a74666823d1b8d09e6063802f0172072c94e82e7164209e420a8ba3041909e601781cb253a0b942938279016a33342008bc904190b9e063802f017215bc05a81cb253a33345c1820c818f0b940518527018e0acc2258f82856702e4063802f03964a740518713005e0acc175881111024424642820c856737442008dda818f00bc05c81cb0146031c607820d1db1031e05c929d01460acc06396c10e7e376a159d6c11bb1031e01782130173020c24480b90031030e17a8321072631dc44940b9886a030c05c92e70392028c33240b9818600ac06380a308c202e4b0d9453035e3fac71d8f9b00720ac605a83930d121ff426b961c8173030c06380b926ca3faa05cc0c3018e02e405a82b11c76333482f42b1a6ca030a05dc039016a118405d429786420e4c35392c52292293419a871f0e36171205dc7fd035e1ffc1c995790d1102e601580a318d631bc7b48dd51f3619a47b9839304f60bac6668811101e02e405d886f11025a4c126829705660ac418e83230cf619e488040c38186031c84a414b88c200fc1cc84d70d11031e041848900321b6c173802b2c3606bc36d82e7018e052c23580a306420dda235c0a31e9d052e948814a86ef00acb0d846a829700acb0d81af08720e4c2d982e50a1a11841bb80b5232e17c442b88111192238426c852f0cf21b6449589191c7e00e4b84814b00c91b6e06380c32135031e17380c3018e4d8414f9553014612247a48de30c8a001c590870d1f7d031e173936105ce0a7c28480c30146020c244801916421b6c590829f2aa61c7401c80c70b661184344471d9c221c36379888b0642579c51346db9ede0e4c21c8a291f0a452cac346658cca06ba322c5f70e190f9e2fb800685cf0f9c06180830912006417386452092028c39283ab064211aa322c2e70106122400c83e7018619149b780230cd206bc7d886db2cd63c0a36dc461007e10da334c1c90ef50b9e04184890032030c17386db05ce19a404184890032030c322936f2cd63b8a368c27b05d60c8487f42e78cd2020c244801907ce030c368871d0a1a0b9c392c6c9035d11ae260846b18e11c7638e966b1e491c7605a8711999a388a368c3e726ca1c42173c19106421b44173852e8e23143408880232a4a02d42f888e10a5e06bc368c0b5072654ac190885910ea1ffc62a45f190a617c2334c0830912) (q (ReplayFast.packedGroup 6 0x586286800b094646ec3cf8c210bea1b4c1ae872081a7149c225823a818b143400584a316bd002e051848900160314069816100320bb46d18039094e028c28684c11d2e18d40dc86d30cce19c431e82712bda4c7403242ed81463a649be8b1b1c910586062800b20ca0314198831101a6002c67c850d09120bb400383770a02319c31a837d0ab223340d085f729d22e6c534881f265a1b4c443816086ef3834466905e85db130467c850d09120ddc31a83cb0f3e1b4c17686710cce099431e876529be4b842c180872f2e12321e5c37d18ce156419286350a02130467c80a30a1a129c5cd84f3265a0214410881f124a221c37786710cce1a54132863d0f260a3c2f085df08b214a426b929b2e610ef63c988ff0bb10df626086351c12129c01c83e50da6505c8d843778982383482f83770c0a3db21bbc039094e14340d392d1127a206440e86d3118e204c5f5431181a6031418843318662034c062848906ee001ca3d96d51c1a243c7b6437781a60cc406296d708c251ecb6a8e0d1eda3eec01c809d20750cc68d280d3a08e0316062853d01a50bb61ac8d1915bd034e00580d321390b263d187ea81a7031429e80c50016034c9b790c682c31d2c34a40d3961e2f245e280a31c86319c28086350dde4cb42bb8569172626bc9e240c5818a028c75440c5818a122400c800b0146034c36a96d906ed034e051850d077a3b2c253827b05d618d4260880f2c46231c36992cb2bd9031624480190016028c062805b07c227241de40c58146031472b83cb1b35031626080a3007e03142db84a71b6218d437786550ce103160518d3f077902e628682eb263a54e2005c00b06fa02e40699047014603140b08059077e426a0b0c5270c0205842668157146e3be4204416181462c3c5d083bf1c4503161a980c481a7002c82380b906fa002c069850d09123c8c84a852302c2001c84d86dd0cfa55b40d085f700b2133449c8d371a76021c5348821103e21d43ff8869110e10347c082c923b20abc170c29105261de426b8679264a176c3a1855d11aa234c4ae88fb0f3618ac56d42c98342078c114833105da3f4412881ff0c4a00720b0cd391a7a1022098c1ff2d39034e8238b0f1c4103165878dbe802309c4176963d00ed002e1be80b909120044a3d96d5234a002c7b68e0d018a243c003400b898213fc2b8848100160024ad3862f0c6e4694b6a80a3005e034c291912f054e0abc04388210ffe28b42538bc125160a4c33984dc81a72c3c06940c5805e130427f857109020024ad3862f0c6e4694b6a8601012a4a2c9098183010a2074409823b0a4644bc16a82d729be4c4a008c37d01720044188802f0982031433e86dd18ce140431a8b930906002c00780e71e1633ec29184f12655031628682e11c19004605c837d02c24dbc86084890a1a105400380a32df21b4c00385f7005e10d41648047098233dc0d08087103e221c013936f1b223e7c2a18131127250d48889285018a15646bc95651fde16b430a801108f21c0a062c07f004e1304b0680c50b4d10d69b78f3e882b4dbc9be8f3e82c30df4587802f0982058471f42e1894e00e4170437d8172028c1be8ea888134f341468edc87ff028c74a437d8982028c01782e70cfa1b7463385010c6a2e4c2bb85690906003c0738e5317fa0df21f0d36f26fa39521e8cb710e690df69aa86a686ef4df46d743238f722172173c0a31d8d02e617380b9208e0c469b790628607078c96e42e7a70e0b9c05c4173a50a05ca173c0a31d52016c1ff4109a262008205cc02f017204247018e0d054b13040b04109a70e042213cc67d0a0218d45c9847f09061e4c2ac802d0bc2069c6eb423d8a0218d45c98b1908fd058636e867d0a0218d45c9847f0906003c0738bbd0f464caa084c0b9014636c40518da70cfa1b7405d40c7a656319a05cc03f0d42143423084a7018e02e40c18085272a25a49b48819103a49c43af90eb06d2204c47080630a5a085c0bc903b02c102e606384a70a1a122405c40c7814634fc74a40bb94ea085205cc0872f3646ec9388465000d028e04184890146031c041848903960062051c0190212031c28393d90176028c2938489288205b405c84a7094623bc6f182791ba102ee0638489017504d69d181ae8213031c041848902124a7400c41098212129c2518e2109425b1c0634109821202e406381bf0b7e020c2448b6f00310446910882c821312240418019018e02e40df85bf0a0e18042f787b9054a58eca3940ff887a3cea063c0c70946042484a8109010612240638019094e044494880fe82234d9471d41098106122406380190946129c25080a3021204449488e231642388c6e8829f0e390446335936121ae1b243128315035e4a446f680b515b65614a95410981fe020c24480c7003212843188ce502ae01249898107acd24b8207fc0c70942435c041848900321b24a4f913281a718d46e340c781a6031c05c80830912006496081b101fe4f5479d40ff8172020c24480192582034c06380ff1b862aac5c081071e4103fe06380b90106122400c92c101a63c240518ed505d63cec40988e32b663cf452386d11e29034e07f80d3018e020c2448019252202e40d893d52582028c7928dc71db24db446288bf102e238cb8582cb024e1d0207fc0d3018e02e405180830912006496081b101fe) (ReplayFast.packedGroup 6 0x43ac9f4820f2906078c87982af007e1184410887505ca095c051828b04da3fbc9b386c1027202c4366817b030207841eb979484db021c41087ff25b2431a12cd0c126de38e20b0c1b901a6002c1728257007e1224003929102c20a940f5c06d1c810586005848903d6001a069c1b901a6044e25388f10225034e00581b9003e425484d8e21010e206487590f304b2034c24480070a1a58d4b7c9483081600fc2308369104221d437982e505160af43508d3b0db224ac68488350c4a058212cc03f00da42720dcc1b904b20f9436980870072129c2868c0284b306e4260800b05ca095c00f852704b2083c13681ad008209d43798c67064a1564bd58085103e221c15c85f70bc209e43c98bc9265a2e4a15cc4c10c6a1404241800f18ce1bcc0d682e504ae2ed471e932d0a460b4c35380e715f109d6660800a84db002c00f81b904b20b9412b8f3f0de64dbc31a8c670a020c946e18b830ab24cb434a97ab29d217dc3c9833c84b31304244800703d61bcc31a850109060024baa926504a7223c11dc45b26b107ae9488e3e82671ba409941b9803e002c0dc81eb119a42520f5cba51e4506e60058489000e034c01c84a705ca143404391b10f3e208440c881d04ea1ffc46388132bda54e4031810f24d5007e00f80590912001c0dc823b27d2084c04b85272daa07ac0408fd0847706e400f80590016149c10996d5079a184c0208f228373002c05181b909821bf42ff96272bc20aaa0dcc0871032231c00f8489000e002c28681b9007e23c471084cd0bfe0a2c37e8d09044e5d2c31e87532dda12520dcc087103a204c40c88c7003e1224003800b05ca143411d879f037200e48d895ed2a72018c13a812b04a61a8481f42538a4e3c94020909c8477129c0dcce21035a0d4a0b0c25106d60952069d2911c41007e0059351003e034c0b0800a831b0c840d280ea82c313040b040d38016007c069820f03723884089c03f0a1a1184043879f10323a7487588c706d253743af832b0226063481d41b980160a2c051850d010e1e7c40c86d321d643cc15792da81a7128406981618a6a028c30095a70ae218dc317809525164ad40c181cd010a206487590f3055e116c37e80c481a7129c25080871042206443a90eb29064a440f18c931ba21bf462b83231c225d4c05cc32104e2093200fc00b26a2007c05c800b0a6a028cb4086d301a604ce169837b18b1034e369860108b60c8cb9893570842031615583048173002c948801f2d0202e401c86d30c020b9422d8c572eca56643d28f230c02569c2b884c10c5e09b46e4931281731b4c6df857128f65b5c26080871b6a36dc40e809d016a20f419193131b7a049c91b401f8016129c05c80d3018a14a4379801e818b0314069d2912daa36fa05cc4a7001602e4069800b0a521b4c00fcb1f05ca14d4300845b18ae0c8cbb295992e6229bc19a8a8d18b24d4cbac88b314aa0dd400f8a6481a714a425086d30a6a4a443008dbf170613fcad391d50c5e36d42f58323052a59946de40b9894e002c05c80c5963e0b9429a860108b61bf462b83232eca5664b988a730f4a0cd45498c5926a6296c1ba87d314ce0fec00f40b9a522371a005c0b907fe002c05c80c5183a128c28686d31c16021c40e88bf08ea189440c88c711b625d2062c00b183a1b4c26684a30a1a46ecab980870bea156440c881d0b42231c45f858308ea123431292ca8173002c062816102661b4c0dc80d30912006405180b91b5e128c1e740b985720bac251825308e6156411d936d014636bc73380b9029a57c211dc4a304a611d431284730ab2183433e802f0146143437f8bf51ca236b440789390172231c11d825884a7028c462881704a50bae25180a31b663b1417580b91022160c45e95f526da1564735814d2a290ae601780a304263b22069c4a30146149c6d883cf01a506e60b0800b0912031400c81b90946055c3068b2b182e55d20dcc4a3005e028c76482b911c222f40dc42b981460b2c2fa8157099a28dc2048e5283732da4239413382c2002c2518489018a006410780a30a1a5b640a787052a6e237c471862721d6231c40981b91b6636c436e83110dfe15846ce814d05da43cca6e82b90c86278c099891c85db122406280190372028c005816109465b64286814f2a6e36c46d988df118e239444a88e1110221bc2ac87050c4a00bc36e867d0c1a0bb2188c0a31b66002c3828625005e1c5420141b98016122406280190a1a128c5b4953682c3100400540d388963952062c00b03722c3c0b08489018a001c53d8e38818b002c28684a3184206e4043881d1026034c9e586252ae615648dd8819161e058406284610622172441b86731c8214343cf86d30bea021c40c88c710421ffc43a8895161e00bc176c50d1b8a148c49c956d04761b2ca5782af05aa09c4147838305d90c4628684a3010e207440980d3279618943cf86d32ae615648dd85f51032231c41087ff10ea2254587802f1c7a370c33e89390a462ed4251850d04761b2ca5782af05fa09c4176d1ed05de0a4412683ad0f6e06ba11dc63d0c9a1234a6f95f08373002c06281610a1a128c610808724e223848dd85f52ae615643cf81b9279618943698819118e00bc11d8489000e17dc28690c30cfa182c79c423b894655cc28689a1237506e62368527091203fca9d87fb000d))) (q (ReplayFast.packedGroup 6 0x1b7433e800b0262010c0b98f1f1dce2e4c2d9814b8f26052a0b9c0b725a2207c44381a70016148c03f86dd0cfa05cc84740438262010c18a800b1e6a020405b92d1103e221c0d386dd0cfa148c0b992d1103a204c00584611c3a00e413642d78016423a165c1a702e72e4c9d987930b5a052e6ee85de8263010c18a80b70c2e0446252810d801638ca021c00b26de423c02d80b7062a4b4440f8887103a20f440c86dd0cfa002c02281110262010c291814b240607ccb428c9c8087158487481a708c230bc77385b3016a4684b5491970fea03a4072810d080e010c18f95308297148cab684088263044400592d1103243a440e883d103e221c81485611dc23f8a088c00b1ada466c31286170942069c2b092d1103e221c41087ff00163cd436e867d0a4655b40888793003a0abc16b82d5052250d41c581310296137c34a414b998a05cc0c0401d8a4655b48ec81ff04020072088c5df09ae0a4c15791d903fe08049428d08816f02dc05dc00b216902de05d800b016e0cc4088814b05964d9482142cb8222052c01f8515001611844aa96bf10524d9470e826d84f6034606880608297002c82b800b065638ca088c00b1ece374c0888bf31ef9044625296c0816f02ec005936f0662008c18a8111016e19a483b826d1f9a052c821426d8016008c05b866920ee044401f846104da10dc7da426d8ac2008c005826d007e145436e867d03e6255441388ff117a177c23392cc816f002c011811104da4dbc01f8515059602dc7e6870f202509b60c1877b220902de2b0800b0a121a840f9826d054202dc83b426d8ac21b74a8893310f2618946514111a6de002c847800b20ae002c5c0802301b641dc2b086a1016f06a401f8515001611846b58d6f205210bc4aa83990cf219ec088882709ae1b5c47f87f71256177c05b879711a902ee36e867d001602ec82a8f911d723ccc9b2908d03f638c4252910f04f6204443788bd276a142434c82a12aae41da0fdc4e506a6097205dc00b017607ec188835d04da0cf4284800b08c24d9470e8fcd208600e405a827b0fee2044030812d20262c8414b907684db0d74005826d1e0e0cac6e0426d8a12002c1368b2120ee0da419584a50d510da60059077052e379a136c46d001638cc19584a504d90d7636e867d00163d9c7698dd31e96148c1ae93651ef90d76005827b00721424252910f04ea203c31286990542546c83b431183f602ec36e867d0016393c5f88e9117da398c6d5807f0a460cac752850117264ecc2788c670e5e4caa0fdc0bb00164dbc18883310a120d7478f86a704ba2c840fd435d804614242b0825d27b219a40c1907706a63b9c19080b501d24f44a954353804619a428481fb0d4d0cc60058eba862319f47698e6300fe148c284802309ba54940fd40bb80160c4418a80bb06624b047838dc126ca0cac78f433da6ca3c7a198c00b06624d94847433180160cc47fd832b1bf10cc600592b91c6502ee0058e4f06de02ea195c4a5222a443a05dc00b1b561b7433e8e85257202ec752431580163e4a188c00b1e6a002c2728eba85db54d4a748fac85d700fc00584610b6602d434487f720ee209ca7c80b085cf002c48b8fe2839307249ea42cb9ff61c3c7da411182222552163c2b52ca50b062e286210aaa008215cc08101820082152cbdb0d9509e6040944f09b907ee291807f008e54cc900802327b20b540ba81db03f618840108555019509d6a45847484db3d9c82191f11ff5096e2848b7684b3373c0d58dd484af37ac0ca90ee83d71a048c541b9aae6174c8dd4191899a17fc83e417982ae16a20b0cb9f225d053e3d29410829b15fca1641398a0a1b7c671410f8092041e2668157020e2caa051c1f72a8d01ee30694d080cb17fc6ae40638b66468200fc0b5031e03a200cc7a52551002e03d84a70912007c00c820f00160b94051850d08c2043c0318bf717f6165c09c8ec117ba1c5436c844504b624ac31386292bea156c2e483e90cea2352031c10f00f600e42538489003e0064107800b0146143409c8ea91d822ff40a68ec907fa1ba429685f50982116c62b97310c0a1e4c3e68e6700c6204440788ff118e05e4a9c81910b66160c2ef85590b41018e260853500c6053c032414d81462fec5fb8039094e1434163852f1d3a3b1c40786350299053e0938271262650745ea414d89760192089c5bd09b9043e244801f0032002c05181130272043c29a8bfd18b21bcc22d860d18ae5cc411d8b6326a65d6444781fd002a090c12080ad029a518c0ef41398226122400f801926a2002a089c01f05cd043e0518e5280f7002c244801f0032028c9488dae803f007c0878ad7021e002c293801f0946033c53d807b014638e403385351c7e0efc720410f803e12240038113010e09dc251850d0072123c3b08461103220749388369102622fc470910d2e1611cc23a827d021e2c1c2a08629271e0b02089c00b003e128c0678113010e14d4051927111c20b2c0a786d30bea116c62b97650fe21dfc62c87d308421074a5b888f015a0c141208243002a139c1f6814d2afd044e089800b163e4d4418a4113803e128c30b800b00f638e49a88e3e81a70034a3940b1853a553200fc1b90226034c26081b9007e007c2868087103e221c0b082590bee5be436980b126de09e40f540b1801638fc0d080871032) (q (ReplayFast.packedGroup 6 0x210441e889510ce497c00882ee84eb010c136955320a109b60218f2d009200bc136821300860954266800726de021c40c90eb04ee00c4b3b90a9034209d213bd593056a414213ac5f704ea17dc7c58d8118a6414213ac087103e221c41087ff10ea41046958d271ef60ad4170426d84da0a7414586dd08a21edc1138683060109b601782130092095400380432152068436e828b1a1218940038511010e207445f82e500b6010c35094eb2df21b644958947119e12ac23b8af7167e0784500425580863aca10ac5f703ce216a0fac6252b2d02ee2b080bb233506ce01180da82e3413c68b8fb280930124095ce77021f043c67240498502012208ac02f0425044602190a2820f0a8c34b404980864dbc36e8b631d66421c043882110ea1b745958559080a041c31280491a1209c40d7955722723e2a086ca8101d1042e28285bf0d4d039e2a685808113009403f8523008e480cab684f5075221ea021c0e7008614d4044809104d9039e0448a470112010c21d800b01ce042c847808902222d44005810d216a3e4c95c9028821b010c044955302190446044850900860a7c99c86252aa605c441388bd022211d2085c0e7001600fc044850900861b8c21d955327aa45040d8810b216a04547e682eb1ef9045602180890a120a7c37193390c4a129413a8271299d042e0058de71c620bac6e940e7801641dc01f808900860a7c21d955329ca45bc6ca8171104e20a441d8813205238cc7c993dd094a48bc7e6408981120cc205dd6190bc1022608a80e7011206cc00580430cfa1b8c37c829d042a021c40e88bf10262064463825501760b2c0858043053a085416b410b80862cb431e815f0016118424486a10216068471980f50072571495c936708e6124c095855b0f92203447c410b8016042c6fc41b38112010c14e8215001606cc160908e8367010c145881b00861b8c14e82f8822b010c04486e316c5039e04480e7022a010c33e86e30df20a7410a800b036602ec847829d00160bb440e88bf1c661294bec84748367010c0058254822b039c021867d0dc6022437c811505da2064875817180160b9c81441158016409c9f48fe081cf022400580430cfa1b8c14e8215036614d41318171211d02260448330816f19f43718b930c6a1304073833d03ea07e4bd1408984fa02dc02185350dc6045404480e78cfa2e4c31a850127f6319c26081e109060034007947301ce170cab7932a811309f400581150112010c371825501760b2c2918b2d0c7a0b4ca5187c504ee00e47194277801641dc605808b103a22fc4098819118e208424486a11ad635bc814908f1c6603d4ae2910d099e4f24ab984910256189c13b84d10f2a0e543be42cb9e3e28bc6e04255835a3cd208ac0890016010c29a86e30cfa098c79a408984fa02dc00580430dc619f40448115172618d42809077181602049fd84c101160784241881f001a221ca3990b51f26139c165411584fa002c83b80b70112025c0218489211e037c021828b0016302c045881921d643cca41840b104221d401f851502be1b8c230908f008a42d46b7902926ce0af4b1a8d090c4a2f441288255170e0dac2ad94ba8113002c83b8115011206ac0d283251f210226044867d00861b8c5c98535103243aca4190f303c60abc1bd833d8c6a140463384c10906003400780e70e9e4cac3c29756822b045402142c1812e05c624480df81ea033a05bc00b1fc609f405b81dd00163aec00590772502010c37181711e6a0b4c29194a31246037a0b8c00b27d240a205bc0b7008609f429a86e30cfa098c0058ebb001641dc0b8826c84c7148cab68c5882e3064c00590b503e6021c40f8887022a18d45c9802d150e121a08ac0970016122484780cf252203d205bc27d02e2077c02186e3016e0b4c29194a31246002c83b80df872627ca05bc00b1e6a002c75d803f001641dc230819320763e4a021c00b20ae09f405b832500861424475965904fa02dc06f8043001626d483b86dd091219f47199029211e03d47f1803904f6443c21782751022189445485452039037e13e86dd016e19f40218509136a267c06f84e5036e209413181150b861704ab79191203a04043a78735099a356206fc27d016e4bfc0058f35008609f405b8509133e002c05d89b501be41dc28a803f1fc640a40f38393083d010e021833084131b7433e84dd05821e0c3c482090d290cae011929d00fa011c27a84ea863306fc18ac5bf06231414592427d8a6a084a098c5050d2a14dc2f4404384fa010c0988083001635b41df831484fb010c098805b0632084a021c043062109de2af855b22061544249410b84ee129401c8461010e25d4ab9881d04fa156c40988bf2b8a11d43fc810b2d92211448a9153125e5032021c0430176020c005835308da4e4c19583bf06790d4e02180bb2daa3be41094315a70e3cd2021c5c7062a010a19ed3871b810cae697939317550c560058315064a423a18ac00b272638ca098c1310623002c82b41318262021c40c90eb12b209b60058f3482e71084b984131816e0426012807f008e1b7433e85232ada1334891893304e2439431281310d96528c057861f08460422098c0471266009403f84f5285e02fc35740d184f62554b5f80d1105102de00590b50087002c82b80b7270e002c82b80b7062a4b4440f8887034e) (ReplayFast.packedGroup 6 0x42a400e8509053e4ce45b0874d0086028c01a81af006e10ec048800722820cd451380d586423e2a048c5f71e5a3f6c6119086806f007414f8043014605c421d803701aa001a01bcf8b28b6421a01ac03526ca007201ac043014600447158043014642a402180a3006a12a484340358cfa010c00e80a30a461424353802f0122040436e905104f606bcab685ad00fa00d400388eb087e00dc80e862513763f2c14b8f7a806f13c42e285530a9e0564a8a4035a10e17dc0d1842f04f626ecaa086250c52189c2ad901d0f2617744828901115a204c1e383c3181a0c7401a80371fb6354c18741018086028c0088e2b01460074960837f0a121a9c2e085c3008600bc04885ad0a4619f436e956d232240743c9810120a209ec854842f0a46068c2fb85dd120a241c44a886b05de535491a41018f2641c483485f70952235caf58f710ab20402123c07d0a124acc28f867d244a1b7412a41fb80fa142495985c10b86147c33e86dd2ada46440fd4175834606a46e5413f80fa142495985c10b862ba433e86dd2322541480e807d0a124acc09f86df0cfa05d20a1c875107a0172051c6dd048e050c051801d00fa1424959851f0cfa489412ac64b041209a41524247803a01f428492b30286014c104423d93e227f412589ea8413147c3258b85093e1e2458241438dba050a0b8c029036e5aea0a1c51f0cfa55b400e807d0a124acc2e085c3005e050c8c886988287007403e802f02e2050c00e851f0cfa55b403e85092566028c01781fba03a07d43d78cf283eb147c3288623048e0a920a1c01d00fa1424959802f0cfa04fc0a181758d221ebc28f956d19e61944311800f011d050e00e807d0cfa00bc0b8901c827f05d44b141398bee37f202bc2b5269d007602b801d022102de31290e480af53b436e851f0cfa192c8c3922500ae02dc00e8bed0dba147c33e813e816f53b409c801d002202dc36e851f0cfa192c8c3922500af0b6402b945c816f48941578bdf0286128405b8e1d2f023c7a0a1c5350dba147c33e864b230e55b4864956927e24334224413982721a7c28f864b170a32a44918bdf003a14d407b8013219225fc25080b71e8904e600e90770dba147c33e864b244a2f7c00894ed0272415c0a1827104f638c470e81ab2e8e18949e484a10cdd05c628f867d0dba55b4319862d0d2633cc959414385460a941308a108273007483b86dd0a3e192c5c29225002244a409c84b50cdd04e614482f705fa579c084ca2714520eb4515401d822a007207bc67d0dba55b428284dd086604e205bcc1f019d007605b810901ee00740088dc50a2248941578087103243ac0a1809e829718945e840b781ee042400e80b7244a2f7c15781f5095205c40a541f59e4605c640d816282974e447858c0d028700c4a2e413faada0e5a085c1c5065103de07b8109a9da007207bc01d016e03dc729803317be48941578ea92b2612a44148813181a3a5207bc0111b5d02de00e80a38a3e19f4371956d005e48c432584b501450226a2e80550111028e1689569011343341c7401d803a010c854401d84aa02240088043003a02dc05180450952185c07b85f720a209ec04393cb2dca46c441095730c52189c01a8875115a156c2e985d1049a0db419d8845108e225c1938d532b8620242138391078503de00882550112007405b80a3095203dc13d8087236220848dd80310ffe1344291930e81ef010c82840a381120954291807f008619f4043881f110e1b7484393b30b5a028c19281a71f15037e9d985ad0479007601780430cfa1a8417286e3016e037c02284a904c6001c2fb94e90342007440f92711046476c9e4888711c2157c2ad862702de07d414e8d53085206ba06fc67d0a461b8c03f802f0086098c00385f70342421c9d98b930b5a297205bc0431c55022602180891d6642a4043881d102600440218e2b016e12a45f38f2c816f010c0088e2b1e5a021c40f8887103a204c40c90eb005e14445f3920f239e12840f182af0dba0dec84386dd0cfa4ffc5c98c671f161e4c19e8fdb0ab2027459b4089808642a400880431d66022405b804501be38147828cef01ee3ecc0b886172ba654d205bc01100863acc0449051008619f43718fdb2a6a06542d9881f110e028e843814b17250226021808901be4142044c04320a2010c843802f0cfa355498d829d016d004614080110221007658994e8802300bc008801d2a660b5419581fb0a4651e401184e50a12011c03f867d0dba55b4104813e803b0a0400e4079960202a200ec01100f2001c12a8275003a00bc0218089008617dc043881f110e04247c596a91fb501e60178011008609b4051807901130efc85440798a46480c05592c5005e19f436e80892ada050c1d480790942185c7c540a3808600440178be90811007614080110216028c13b8255008642a4043881f110e20843ff8043005e19f42fb81a10dba13340848f8b233617e431284d72432007213ec1ad20a109de1408275808609b69b79086814700440518281000d004614080108427009415c409b8c3e127a008c0110221012613897c88023010c796802f042609b4523827500864dbc024800704da421c01185090dba42a40d782b50bee068c217809b1fb60044b2c8f8a802310bc0d185f7056a133428885610022178cac94011864210bc018800101d2))))) (q (q (q (ReplayFast.packedGroup 6 0x60c138837f170e3f340868f7c86ff39cc0868e6282ab1414306815508a607342de974d0fdd004e0088013023b18340ab84cd2626039c38d874f06fa25e2009c025023a004c89c425f896e0134011807d2f7a030412f837e879f1ac454443cb86422d5219ed317009a12c419e43c389b6139c0aa43bf8eca12721ddc53506a90ebe25496e2875317fc2f5439995d234b21cac2dd162d0e46156868f2ef50e3e86c8a4486ff008c68f82b886fb1fcc20b87e8823b18340ab84cd165655d4bbc854d02390dc60058ea286df002c8554355895e0d520a7c57109fe17fc0a7836e84db136c2b197bd0cb647aa01ec087103243ac41087ff1e860a9c16e82b512aa4394abd8291153a2c9c01e873b04d90cf619e8cbf06e10dde7c780c11fbd0dc62c9971709b612621aac4ff06a90dbe04a857a86bb0c847c842638a4256fc351858f0b26186413183a4868b28cc618433dad9a136c01384b1154a1212086c321016a04341274323869e056457542758cce39d43384247a6564c4a0fac7cf0fe1006600c906280e712d4325838f0cce09c431282748033006412380732176002c63c8d91215e426c303844b1e7e0c8c03e81cb253a141c71f84a916162b84afa8475218e1564312851f2a4e17b46a585bb0f6207d435f4323801642bc76383231c7e12a45708033218e46c4138838e8647002c8578281218e1b541918191165606bc1568f9f0ae60cd41a24019848e13fc03990bb001631e46c890af0c0e0cf400b84af06ba072ca9390d70bde15b400c435d895e0ab4b13433d89fe562c0aa84532eca005a123c0732176091c63c90c1067a426c2258f3f001642bc1ae8e3f09522c2cafa936d0ab23ca47cf435d801639dc857433d801642bc1ae8e3f067a0dae1dc90c686bb140c1b74349896a05142c592e084ef12bc329838f051e0d2419e424780e642ec123800b215e430471f82772136112c2548f3f15c22c2c86384750c962e5213bce3f1d8e31e400590af04ee3cfc0198605067a3e7c8638b6525a109de2578d91050e56fc351864f0c1a162c8f491c32e624d5c1b885e4848f42ec0398ec7001642bc14090c70daa09dc84d82471e7e2cac2ac96fd0092101213bc00b215e0a0486386d5004e252479f96fd04e20952123c28105dd01ce039906282b7002c828407386ba42ec13b807306d640d479f815b1c7e44dc7cf812d287a12d484d8ae101f2431c312930282b73cfc81a8d9100b2008c14090c70daa50f40c882471f3e06bc15d832124be056c44982711a65056e2ff84b91622089cba5975302b6051c32795990fd2105c1b242478bfe0924273824686d70da485d407384ee0d7485d836906d640d484d90c11e7e17dc0398e3f0952516c58595f51846572c7cf85590e123fba039c28100e6431a1b5d0bb06d2016481a90c100e60daa13bc44b04ee426a1bac00b29da421a1b6c023192d09de85d835d00b2002c857807d0a0614842578c7121ae014c24d86492b7e09dc2c9863704c713c42c787e90f0e098c26e4369801642ba1aed0632176016481a8ec706d23cfc1b690c106ea426c1ae8e3f09525e6a1aec00b215e0a0486386d506b90dd600590af09fe4ac47cf8087103a204c1b78e3f0066595a1b7d233197e5b321b6c511001642bc2fb81a106da426cbd884a914d238fc36a8281218d0db6288800b215e5be436a836b867a431a1b4d035001642bc763844b21360a1c863850f0daa5be486091a51c7e09ecb38435d946a17fc15682470dd61ee41f187f2848f12d424b8cc72c56161c327864923de1fcc220844d048d0d562ff95a70ae2510c3178637029e02542ab873486a709fc760433d898222e497d864b0a3e00243b385870cce150c63192a8867712bcaa1433983424dca05bc0b70ac5031e33f8681018d0cc683a83211f1d0cae9fe8f62865318d463384c1265a1d943334327a0ba06747b540bb834253a489080ba863b12d4adf430f95d2358217ecaf312410be61fb829d11150bbe25b954285db113c4b142d58cee0b5488442eb85ba2922173caf311250b862378bd085b300cc03642d7a7a6063216ac9270d7105e628b8677058a4baa073c5ab01ce05e2088c4b5022207ea168ca67152a0ed452d4037806e452404084dc8597136c5e742c995d25c4a12bc08304ad09663628258858317fc38542a58a1e2d7a0a7c5bd029d0a5e3778b6284ef1d9c19c427589522bf2134c35504d109b63ad8610802f12bc00b426986be2ac2131c7630f121cd42a9854f0b4d047608e858c84ab013425b9160848f013408884b703f508269348ffe83f74fc4a408364831f161c2d4413f93da28a41d78a2a806b00d483b411590fe2b4c56e83b115a904463b3870682030304679817e81ef0b249bc87ea8123014c04886a280872ca42eb83b10776293201ac0351d7206a47314035835606947c8401d9b5e101471040118022044400e807d0cfa147c01a80430dba192c8c3811501ed00d600e851f0c961b7433e91872ada040436e851f0cfa192c8c38035022b0d5435a41018a6a0222008c1150021028e0c789f28123164424f4043853e284a01bc78f074500d601a81fb048d00d603e85092566014c09f82088023007452380a3006a010c0088e2a806b00d40518037003a010c08093db09420242080c043210e12a4048cf2d2d82414201bc0430146) (q (ReplayFast.packedGroup 6 0x4ee015850302ae11f409d42a98a06149c00891c51db107b629381ed000e1914153936521650a9e00890ae85073cc40088f2e844b11f481c41ed8056055c23e90c6838b3bfc0088f00821b0434710412583f60c72086c125021a07140d281ed0a1e089412ac1af049716cc11fc6772dfe1ffc26a889a84531b4c11d4225a5823f420f6c1c92135076e44092d8800b00140d741c5824a04342e38535038a07b40ed822501264062112c0070a42014c0fd95bf093e406432c918283f71484029858b00f1076e29380410a1e171c0fd8f9901263f4c2d99089035e258c33b839303c60e844c0933725a5024e14f850928a6024c01481da83f717dc29380410732143c14d81d315da07ec112850928a6421c33b85f70a1e258c0f192c711be23f4a608d79094215642ab8d72844b42247c189630cee04b40f18225258e218a0fdcfcb00a61484a8f8a1b059a3f4c1a08289022100162d9850f0cee30fc4138853113a0014a9541ed834a04920e2c1a50a4e010480b81c521360a7c0b8867703f641a40f68f7a83f717dc4b181e303f643dc7c041fbaa3e0abca438864838f148404c86f30512115c18441c5837a57ec84d41a585b23c8a0c8d08702af147c25a8149892e5d3a092c53501ce427469e8396821b3aa4710810d024a4e2c7914125824a043209ed381076a0ec42d1824c824b002c04388210ffe04f4843410d8a6a043484e800b010e20648759087029204940b14149984a0e5a09ecc7d2a3d04ae19f87eb08420a0c14481fa824b0abc374837b072d043ea7594e9103e21a441087ff10ea068433b829327020abc8d981e3045243dc112805f21ca1d24126410d8016421ca76909c820f17dc0968e19084a4b4493888e1103a204c40c90eb006614440b180612ca20abc98240ff9d9e4e246e84071808e13141a2807081e31b9400c4049a3360124aab40b38016413a01ec00b1d65004e009937d007901de0058eb0807f03c40104013807e00f4013801300ee095201fc03f016600f49b7800b20a502ce01e936f20b101de32e866123d6136cb8b403f807a009c00984c3007e095432e866123d6136c95f403f802600f403b936f007e0f9475e40778986435c3308f16807f00f400986d3007e0c340ab936f0016009c85980771e5d00fe01e936f061a021c08790be807b004c3779063007a004c377909a807b00fc01e80ff0166004c377929d1d8d02ce00986ef020e00fc01e929d00261b4c15380b30c0e12e40e683c328ea114c3dc8cc72c56153459e83f90c921d5c8ae87ec820f0a0401f40ff88960044177403f807a4a7401f812b007e004c4d880ff020e002c1cc808710421ffc88484092115041e00986ef007e041c07fc0ff00163c74086909b0022422a07fcf1f270e421201fc013114a03fc01e929d002600fc37783e4807f03fc01e929d1c9e3abc01f85151d7a00441e78ebe81ff049401e801307c21b941bf80fe82570dc47524107955a423a071c321034a038a059c087103a20f4107805b02ae2cac0c885730ab20cd42028629035e041c76c8321034a063459780e9016604f2083c087103243ac10790c72dfa4464125803b153e04f459740ff8c0e002c043881921d603fc0e684531e5e42cc0e38bca81ff002c043881d107a20648758b2b032215640e28f2f216606bc88c8321034a5e0a01ec12b007a004c4d8810701fe039c1f0412586fe112a07fc013114a00f61bf803d2135039e0059086807b039c009803d0dde3b0a01ec0130dde05241f080e7007a004c36980ff010e3e6c40e883d103243ac410889501ba17d40ab8b2b0ab20494202957b2b260bc417981e30002109411f8183049603a20a4c3e10016039c00882812155039e1bf8ec700261bbc79f83e10a22004c369803d06d20a040a48f9f2c1e17d422984b90502055c595957501ce15347a387570fda4d4c3ce41499f3e15840d38087103a20f440c90eb035e052486341c580163e320a4c3210b39049615d90c4807b0dfc154803d038a052401283e100261b4c3728a9108a6183411f81e307ca095413881251ca90f960058eb485530dfc01e83e10026114c00581c5029200944d8860d231a0aa4797825504e2316c20d82a707de021c18d882110ea0932154c60d08a607148c681e3029255d40908b2b0ad6009436985110b1a09541388125856a52b201ec37f007a0f841b7828107ca09c476180130da603fcb7e90c4807b05241f080130da6133415483e905020f9409282710cba58ac5a1850b035e117c01e8bff1caa39e40f78eca807b599c40c803d25923fba1f4c3e102920094009800b0da63cbc75a80770dca42ca1f2c02502922c421f0d0bb06ff1bbc009430d8dca004a03bd763094201da176c8d11e31071e0f1918c82ab0aec863407785761b54043912d103209c487580770062446205ec023017a4a14b21410f903243ac79b90df2149004e0098e77021e004a091c0b52ce9047628888e8821b0aec33b9346802700649b78012820f2ba41764013802612dc026801900220d24083921b0239041e0ab860d146e1ed43f4837d0fa61cb4b4e40138032004c017801102ae183426692e126260a5c51b854d0b1a048c90d811d0a0a0c32009c01902ae004430680130a0a1ed457881c714ae055483b84cd25c24c4c1be87e9020e15643e986250c5a1cb439583a9044e) (ReplayFast.packedGroup 6 0x37e06f8c071c7d043e0ba8df3033a373a081cb8b1c7d03862e382592da61564ab140df811e36bc6eb96291b89023e9fe8e3e80c7043406f80e1011e00fc08680df011e038429a8103028614d4031810f02ef12b40fd95be821f14d403184ad2b7e161c2908ae9021e17dc81a813d2305043e29a817700c614d4287807f15d2148425695bf0b0e04bc087903482ef018c25695bf0b0e1484574807f0a1e09fc763812f8a020a7409e812f08fe1b4c2ac932d0a624ecc34e88e10b5a0ef2031c1c512c6078c62f8fef1d8e018c7cf41438af2042c25695bf0c7e07ea085c3f702b2042a097c501027a1ef2081c52100a62ba42e3812f095a1a8cadf858b020631444b181e303ba06bc32781431d8e021440c90e91f3e4c447f741438b8e078403f8201251a077c31b83350c3e0aac0a18177006e11ec01041dfa19a2f520eec4ad0d461484574807f0a021924b6980c70de64cac2788b92827b140431c8278820712b4adf858b0d462ba42e3802d0af212144b1863f03ba081c1ac834b084604f431b859522b6040a01bc3a30f1a00da0a1c457076504f624286572f2104be2e383f718be041e25686a3020e077c6094107895a00b42bc93fd090a195cbb6408f81c2041c16c808f0d92084409785f7095a31c42ac8503180e10b4776812d05e104be6038efe811f038408382d9011e00ac28191c5025e060c5918eff033a3b62097c4ad18e2156486b86250a06301c2168eff061606ba047c02b0a0619ac9b09141011e060c0a181ae820f143c097853501c2041c16185c706120f54042881f110e20843ff8875095a0af40d78eff0bee53ac37e82a9055604f451887e514710af62e3832518ce1bcc15e81e10ab227dc29482ee86130384083812f0586171c9c482f998a24ff48fa42c385b239547258e470346171c25693ff03c239140969732857b0c943798c5107e504be0ca80e10a6a4e2c257812f1e7d0aa6a74881d102620843ff8875188230f433b829327020abc161830704e2439412686250ac63b64096831f1c3201844588910832b0b64729418d832a069c7a8410797163cfc9c58ec681c314d40708106825307dc15e40e1831a038415485270082143c09493610cd606bc1258fee8253149c02084c10d4204a476342a98a4e01043648b8b1d8d03860c685c709820be400383e701c20aa418493611412435c63881af1f1a18942ac830b825a0c842ea43099d6a3a6c1928c671cc207842bb812d06420cd454b859b15b103865c580e11d690be6260850f0d420be418481291d690c269b0866b035e092c7ee42f98d922e2c75a418d831a001c1f394e9103e221c0d0850f14d21b4c1b48c670ab20bbe2f0879306522e4a15ec67705264e04157838b054f029c056801528c5063635084c106d204a628086f30c6a120c0048252820f041c005812900160b647974129a6c20b647264107825217dc28781a114d21b4ca74881f110e206487588210ffe21d4a75800b031a0c946339125057a156408385e1027a3c4a0c6d4e9103243ac0c64279a78e09e2094c0070a6a002c09481ab010a2064875934d1e5904a6302800b02524b4440c90eb054e2e2c0c6c00b03190af60058c3f1da10a9e61f8f12831b30fc797412998c23e3465e8f7081bf043409482a701be0af201fc4af007d037e0c680df095a3b2401fc6a300a601fc281802b18e2023c30f803f12c5037e81b94e9103e221c2fb852115d201fc29a80df218d0af6153828281bf1bcc26080c701bd0aa60c181a325ce3a6a153c10d0252091e143800b0a4e0a9a0c6c535027606347649361218d071637982f8831b0634141852112c6078c0438819218e3fc437993fd2a3616cc8d082f91ef106360058c5f216104ee29a81328253043409d818d038a091c6c981288507002c85841299d92083c0948535218e12b4097c6f32da618d42bb856908b618345f087a32eca4eb2094c00b2166002c6af8d610a6a1bcc6338325018e32f42ac8f8f17260cc483a81a725a21e4c2718821269e04bc09488ad057a4512123c18d0a6a051630686ed08b65d9426097310fa21f34123862f074a0514a6f90cd0c9a277a123c6ed08b65cc43e687d109821834bb297a30cce05143238246838b04341548f40831b04ec29a818d038a40dc0448006838b0714288800b1d92041ca7584a1050642cc9ff8f8e8507431c9fe8fa0838b149c008800b011242ba0c6c00b0a4e14d40e2828305de395c7a194e9103a20f462493fd1db604b4b698cbd0ab2063478d42ef8a4e002c1128282855307b4112c5350113147c25684970dd2192c1ef9187011107b60058f2c83d3002c0ab8f2c827714d4281802b02764d8433591412c364b9c0c181af028600cc00581e906163e340f68fa283d33fcc0f68fdc82873bb476c85b3016a54ac26a832110b221540a18688827704ec11281e9000e0aa4195903885530bbc00341e98bee0aa42888d17288a12844138c7111fe07a2154c00b0a4e0a0c1548f4327fa3b6a112c02b0a4e0c240038225002240d2184c527144a0c240088f3e8613002c79885f7025a12b4638855905e335e4a1893ee83db147c01584af0dd2192c24b80890a86461a09dc5350276002c015852703da0a9c7ef41ed83da11f47f941ed80223fba09dc1ed0a4e002c09d82a721662d447c742ef8a06149c00891c51ec1))) (q (ReplayFast.packedGroup 6 0x3baa094c29f095223ac5a8818d0dee04a20c6d4c11df904a6284845f11c222f423a86250d321b0c77540058216018c00b8129000a40dc01984a911ae345cb628ff111c2238c5848fa0800b005c2548535032e063414f8509000a3d7c003851109524db446288bf102e238c66893df2b7212d46b981270bea063a002c9b516a200147d64197806612a481a8d172d8a3fbc47088e3117a204c0cb81a591ae3e7a0cbc0292db5063656396c4825312a416c90c7053e23ac5a3936d1f41042e79c82d92185018e00b84a90a4e018c008810b019e53b41b4410b80c6002c29a81571d65028e33b920880c7018c00b8535014604a408584a90a4e06340cb81a5000e2424a7541a5831a065c0d294e9206d0696290805300160c3c254881d117e11d43129345096a193c32495bf0b16161c0c84197801642c462f81c512c6021c57281e3104220643ff90e9035e05ac7f8418d8952143c0dc84a90a1e117c0429721103249c4470838d2b71042e09490c70952143ca759035001642bc254805318be223c0ca88e124e222f40428473031a15640858fc6832b08a4aff4129a182430c094850f0016353425a95bf0b0e162c9a286490c9e1484029819122762ccc8c881970bea1f3c0fd40a380c6005c29a8ec11d8e028c764800b1d66143c2548ae900a614849a284b50c9e1924adf827f0b16161cadc88e1117a11d431281918de644ecbd180a90846065a051c06301463b1a0a7c34d069e18340fd40a380161bcc759805304a5018e00b84a9019e3b2400b84a9019e065200bc017208e018c00b83bb00165b548294063802e018c82e4017802e028c710414588d218cc13140a3802e028c06f40d5801638b2051c535002e018c1aa8e38802f018c00b80a3028902c629a8156814714d40ab801700c602c40a780d5212a510489b80a3000e002c84590691ef604b40cd832101123f2c0df97068147510496091fb0012223c8a481cb226e51040d78f811fa20e4c05141639fba0226044922e829f02c400b853500c600fc84a8125a8821484a1281250a42547c166805314362ba41fb81cb08aa537ca1b40b1802e018c058814581ce0356a1e800b26ca42aa058c01700c602c40d2909c816300aca2180b1180e3cea058c02b28860b6460390c48113227c4204017802e02241ba8017048e022600580170a6a0644058801700c614d40a2814f0112001c0f685110ae213fc00586e92b4e51ec260862f0c6e1204043800d1042206445690eb02c6483ca2282af03c60dec9458f8b1fb60664a088cdf2eae1e4c0d7838b01aa0f120e6c1e71fdd053e0448129801642a2058c017016214d40058ea317ca0e5a058c2250079005e0318535002e02c4754909500160e640949089079a15242ff86251ef612cc5e89068829756fc2c38641079904a62908053212a002c1cc807f21361bcc25a95bf0b0e162c320867105124aaa07fc60708b61bf4029888f26ad02c600b80630a6a02c484e8ea901fe04a47908f25101618948728271068103fe754909b02523c846128ef51e22067c1e68549029603fa094d38b1d5102c6031801701624d4484d40b19e423aa49c5909880ef1bf4b98401780c614d400b81df00ee02c4a3d84c10ae21bf40a785ff0b4216ac2c4815d069a0a2456f40b1adaa2c7cb6b85710c0213fcad384c10c5e18dc24080952516002495a85e9111e073414a8ac3055608440d7407786de01dc00590ad0162001c2608b8b18ce4ffc83885591f12021c09682d6816319dc00586f3010e20843ff8293055e02c483896ff02523f620efc01700c6077a105c50f218d077e1dd853503bd07ee37b833683bf2ba42908053095e56fc86081df0b164aaa0efc2891801005e03180170016077c0fd96d51e5d07ee01e800b271642c20efc07700163cac9c590ac802f018c29a801683bb066453441c18ece0efa00bc01706aa0774369812f8c6a5b4c256850116e2199c3b286492655005e08e812f1716430427f81df0ae24ac4a2184ad1956003400485571d8e07040fd85f5012a005a0e0c5bf03825c140bd94e10836082c1b181212a7a186424e41df971643040e68571288612b465584c90c02077a097c12f06aa0772108c109046a16aa0eed0c51d864e2c79d412fadaa04bc0ee812f023a49b42fa86f3042218d4b6984ad08b61e8cbb293ab2655084631a84ad17260b2c24b80c6825f5b540974017a552005c3d685e883f729a404e8f9e83bf02549568009162a1efa0eed3fd05f21bdc1f9412f9ca20b64762406380c6382c031812f02b5065e37780f682eb0d248f4412f825e018c823412f80c604bc143833a8043187401041438346065c7d6412f80c604bc09ec6e504ed04be0318f0b00c60436019806d20c9041e00880f0811f149c369801880c7018c04780de82074b246f540e18496384a06fc00b1c55023e031810d01be00fc0868063011e0a1c06f408f821a018c047853501be040c083812f1c82223409c850f028603846cf824b1b4904be72093fd0a1e22340a1408f8a6a043403180df011e037c29a8e411c7e143c08381390a422ba403f84ad2b7e161c097408f9c7e041c09c85c7011e0784628852115d2122428084ad2b7e161c09e847f0b26163c57f8a9915de0bb457d410787ee041c0e28e3e820f317c2e38106828706bc11f8dec81bf14d406f80891c81) (q (ReplayFast.packedGroup 6 0x4a22022c00b011a001400b8535008a028c7158daf0a3e033c25081488147011400281af021636ba04cc505012101ee1c981e70219011600e808d000a14d40058e2b00f638fa00ec0051c7202340028535008a001471f8535002e0014046806b01320074051829f02e239040878e171bae15846e280d5a5b201b419088830002492a051ce3f00160a7ca2980091c562ba40e3401d800a38e404680050a6a0074022c52700222f041cb80d4803b00740028daf000a035c720401d81fe026403580051bfa36bc00294e924e223840708e41002e53a440c88210a4e143cb7c80f50da61284adf85870b161a8c31e80530a422ba42878017124a0114046800508da117c29a8bbb0cee193c3248191227620dc2da80f70c4a16bc2d883670f8a007423186bb0abe202487282bf02a50266035808d000a03e404c80a2821b19dc162829915cd028e0498e3a813303e4002806b011a005c081810d013237ac22f80a3035e0474446845f1c8219dca4c88dd0002371441794c2814736e47008df31f5a14442d982c50cee4ba4051410d801606bc049810d2c6e38b2086cded1c8616cc28783930cee0f0207cc00500d638e407c81038a4e004471f40f981f236bca7488191c82143c08181ae81f336847008df3115e3eb2070c139275e14b204cc0991c2a37ec0c48de88133050c0f28df280d7023400280170a6a0264070816d08da24c42938b7b01f201ac16f81570c0206d422d86fd04761fc40fc9353193501ae293806b1b8e055c2f98e4281f32dec49880cf1b61038604c808d01c2539407f40e1835e02640468005002e14d46d78e3f01c203e429380110217042c04588210ffe043489a8db6821b22bc72040f98a4e4d446f680f900d5038606793511bda22bc070410b832637aa04cc09901ff001471f40e18266390a04cc08d0a6a0264a298009053e149c008845b0dee533c182826101c205cc17140e18c1a1bdc22d9765111e537c0a795ee813300146d78527002e0014046853501c2004472080990a4e035c62f80f481c3005c29a8005011a36bc71c81af0a4e0044720809904ae03842938011023a022c081881881c306bc2518527002203846f78e2f01f30e9ca8f4099813203e40fb8fa508b6183437b976504860904a6f8159111e0b3c5bc8015060a139c0c08fc92e6103e671c81af0a4e00447208deb0a1e092a070c5270022002c07083f715d20d2c0a740e18a1e03846f240d78be6371204cc0cf1b5d02360028e0a80e714143da8d73079a17fc377868b026101a62ff82c11a262bc42194029805206dcb2c85cb011900160029063000a01a42938011000a043478540698a4e004400590cb20a1001629a800500d2141c039829f01231bdc3da92890bfe1a6c5bf8af10bd2186c0f540738a6a00140398069024a44dca2080990bfe034c37e809081a7141c2df81bf28de034c2f74091800e024414191e305a64994055837b009e44ec89e820681330014039806923f6181c22d800924ca223c1594091801606bc0b18f8c80d301cc00280170a6a01a403d85270022242400586f71d6612a4550407b8de62ba4282807f096a05145f74069801642bc29a8017000a01cc03d8ec7095202447cf91d3025a066440e93c91026189425a835700d10246a76820b166653b457485f50aea4d1425a86fd0c9e56fc2d5858b028244ec16781f50fe252dc8d9407b86d240d4b1b80fe80e7001429a807300f6024414f850718761bcc23485671ae5024679f807b80e6001400b807b053e45bc0488099053e04b4a1380f88133149c00882d91f410246a72852700220b6481b407b80e6001400b807b226e12a47cf812d28be511cae588110bea22f4239855929fe3fba03dc073000a005c0489035053600cc28384a908be072c8a0810b0c0201ec23985590bda1e4c04c81af06421b1c06b87f68133141c8a08f9e8123001403995a5206901ee28883ae80e7005c25480cf1ca6149c763801105b23b22031d0c300224302002c0050a4e002c03180112c6e42ba031c00b00c6001400b84a90a6a063403d8073000e235c1b4945300523e2a039c073053e258ca8f82cd00a6148450d8ae9012207fc0cb80988123014c2908a1b0372258a039c18d095201cc0d2903480e714840298ae900fa00a40398091013101ee293853500c600140c692c100f62424141800b06d2072412a8fda80f7001429a83f708aa0d3c029888f15d2018c03d8129218d01ee002853507ee014c4478ae9029e005c29a8063000a0634254846d00f6074c029888f032a238445e82f480f70fdc22a834d00a6223c4b1951f15d24b040d783a129be01ec09f82fb05ee0d3425a8d110ce21d54ba5413f821204fc19a82330eae579203dc1c300f5063600590a92a3e0b3429080531436258c0c6818f218257ec0de81b9840e0d3c088418faa3e0b3429080531436258c0c6800b1a9a063c0ff928d21820a7c0cbc4570135063e04990c0831b002c85483f708aa0d3c029888f001635348608129853e026e37996de812314840298029036e030435282b90c3e0242039c0530a42258c03c812101361af2002c073000a14d40f44073800a005c0058527002242bc37480728217144425488bf117a238cae783ae800b042c0318017000a04742548f3f0252063c0c6824511c1063e25493d5039206c40d78ed71182) (ReplayFast.packedGroup 6 0xda4288800500620b9406680451d8e0a0402c853101bf23844409109218d03361b480d70a22001401881af085e066c25b8045019a0c8414090c7057659bc17981e7112617fc7f788a92f42037a066c1af019a001401882e50721035e0188527000a0b9400990348063418c018800506d2035c14597bd1f3d035e00281290a4e2ab406784a10516035c37390c081af00140948527155a033c14084a1021d00c683180e1000a149c0948aad006204c472a80d70272008c0a885f71dda18ec095413180620014005813d0262008c0e9813e826304c409ec00b006204a40028ec700460d0c0a8813d042a2aec7ee413d957642aa018c031000a002c09e8023167e04fe55d8f8c827b00c4098c00507ca43f4734412b95763cba018c0310252158406681af0bee001446b84a10d1e0014b9e832114aa166c529403180620014005812b073a04c2018c1af000a149c0948aad08be04f472a8f3b004651bc77682b1006221f209ec1af000a04f4011813f02862aec1b74143800a008c005946f15761284094845f000a3f7414582b1006201d209fc005019a06bc09f836f064212dc3478a50827f0014011820f0a4e04a4556946f06d212dc10281cd141d04f600283e51d86013425b945d021f1bf408741399caa074c76c40d79caa035c79d4131800a39a40118aba82570dbc1f291371f19038609480050a4e2ab4070812b1dfe001c026945d0be640e2097c32105c203aa095c005252204aa070c12b000a0384095800525223a2a095c0050a4e004c8004129802e426a092c0171e45048e15d8bcb04320bca090c0172139043e002828b002e5e3c2ff8203021d04767d0919b2185043e3f4837d20790096250800b0a220014856919b219e089c1bb8f8f15be009413340df8a0e037a086c017208d037e2df80de80b307542838005097201340e08527002601642fa85190c9258ac273824882170a6cbdc40e180462aec07080068207005c75440f19ed60cbc7dc40e7802e039a070d2910009037e0df85ee81af008c1a140d387da441a051d2d92dd62b6a00bc00526de005a047c527000a015e9488012802f002c857833d0009003602f89d2800b001406f800d000a0da2006c5270022002c00281032161001600280171c7d00160178017001a0014710401d85fa015a00bc01d000a005c172813d000a005c1b5801d095a1404017847d0c6a5b4c004800f0aee15a40e08cf507a1023636a91f91489015e28786d5023a13b200ec005002e007402b808d1e4a0ad413d8033008a1aaa046c005002e040c13d82e50a4e004464f85091e4e1444019959314e20b1c41386d310de2204128824d05260a443128673075a1a64150906e80af149c04680111d56015c792408d87723c9c756805780ae021a00ec005002e02340228373003902360028017011a149c00883732139023629380110daa427200ed4ed213d0036377812e800b003471f8005003a00cc288800d09520114b2a401d801a0014172801d0a4e112c0788f40808b0b94047401d81c2003471f401b837e0c42006c00d0016028c715400d801a149c008810a801b011400e8ab7003a011400d808d0b7e06fc069946f0bea0034522817f11c20e2c4409380811b006c36a82b7011a035c65681ae81af028c6f5408d81ae011400e81cb005e028c5de820c803b028c71c8045011a00740518b21021d023600e86d50146023409c81af148a239444a93a31bf90236086801d05ca011405185270022048416e808d036206bc6eb856103520c8415b8acd13862b2a046c6d50a1e117c0468bb7035e2eec0f78dea8243028c0918dc502424fcc2d6830282472234090c45f02f2371208ec4a10d6d043600e80a30a1e0b9436a810d021f04e4223410d80a6148402280a30a4e004447594c90936128429788e1117a4db46eb408d9b7a36d40918db6803b0114051808d0036007471c80d7136a0a6c28785090146149c00881390de6043406d81bd001a375c0ce8b3b0b5a05fc9a984510f6e1faa086c0a30272143c284888d1bae067459d40d7814637f2022c5270022028c72080a31b5e011417285270146004415284a12a86035a085c0a31c8102963da83cd0dde18cc3168af1251604c2051c0a5000a002c2938011014642c2034c7b500d1040e1dc8004814b029407080050a4e0b9400884a905ba040c15a84b51485040e29380ff80223d0207cc52701db004476440e181460012058c00b0a4e004485840a5800a0b9429380112195028e25484ec808b006c04680050a6a011471f8505053a0242022c535000a023400d801d01fe36bc02284a10de60a7422887b70682029439b812a80f719dc180806b855e4d1a022c527002237f471c94e9236e038201bc6e924c500760028e3f052e006e00e806b011a0114002801708da38fc28381bf0b7e0a7c00d817b28e6538420d83a3006e1c6c39487ab01da0cfa035c00b000a38ac03580b1011901ae00e80450b7e002c00280170a6a01ac6d48ba91c5a344c039c56700e501ae29a8017000a023400e80451c7e01ac6d78e410b7e03242f98b8300e501ae28285210d1a16fc04084dd0d0219fc57480c92316179c3dd86f3096a190433896150eb101160028103000a0234035801d008a06bc6f580a31bfa390403d8dc48147002c715852100a6258c03c81212b7e127c32c8e3f053e)))) (q (q (ReplayFast.packedGroup 6 0x11600d8005008a001400d852700263bf2022d2911df900f600d8124804b1b54b7c4007808a1b540128005000e00f41b685270062554c009850f0036005c7918f391dfa117c2fb8a4511c2239444a81350cee06cc1a34045800a001c01e836d00c600c2012c005000e00f429380312aa6004c0224007800a00c401e8023099a012402686d5000e4bfca92800b1f1603740d740078a4e001401895530026001c00586d50a1e006c795965111ca22540368ed1136a0092036c50f0a4e001401895530026001c36a965111ca225447088ff07ce005c00d800b1e3a008cb548ee501b60092031d55300363c2a024c527000a00c401e95530026001c01184cd155e012497f923d02d209c402686d500163e2c0d780c31fb501360028031007a554c0ad4049803607b201ec005099a143c293804d00c60b9436a8013007a0d4c02486a30c7a0e3a034c005099a00bc50d964680c7001406c8048809b0014266803d009200c4017804d0382148403f814a8093006c7294025a7463c4a00dc52700620044002801b00da1b4c0398d93004a018c2e385f70342028ca748821103e49c443a888711c202c41ce8d971f4204746c080490c52189c0b785b10b5e5062031c073004a037c2938031002203b4031402580fa01a405180730036149c0188011000a00944da81b31f4208547f84025811e149c018801100e60234036800500361b4c034807d096e0ad404b802505ba17dc0d7842f2d2e3fc412f8fa106421a3c51e408f804a01cc06b408d80e602c2034c5270062004403990c3012e006c005806d00e601a4107804500fb023c01840698a4e00c4369802f00223adc8568d610a4a01f403480b307990096039801b0a4e00c40088005012202342e380a32f621284012828b2f7a5e3c312811c804b006c0468091014653a440c90e90a2243ac867852700620044039800b1fbe020400297b1051612842e3806d0da65e3c31280248147149c018801100e60482046c0730a4e00c400890c3011a00ec048408d80e601b4369800b006200bc2938011002e426484585050119024600280312aa6023e03980f8811b1ed42ff808d012101ce2f9806d0daa023c03986d30036002c2888031000a028c05e90511d2a03344da825f035e092c7dc40cd800a008c0188f6b064e158410a8fb901b603540d740bd80da1b54047807320b9028e03686d5021a023e2f980050062554c1458d8b0c4a01b436982270016025c29380111d665ef43278e67014603340d740738be601b436a86d30036083c04b8031005e149c008807312de1ed42ff82c115e2023c02280690a4a02ce2b38640811f01b436a8e9500e70014018955300da1b4c3da85ff00e600f4046c005096e2bc4017828b044e1fcc1be864f286a2d02036c01b0a2201b405980e124da006c03680b301c21444047808d0a62239444a80f11b0600140118527006200447f880db017903c6293806281c3149c01880110bee430a047c08f00da035a059c06d0a4e00c400880b301c203b66cc805881c301b406fc5270062004409040d78a4e00c40089064816701b400d808d016602c205ec1af056a497a059c20f008902c60588030811b01b429380ed006101b6047801b0a220014036808d01660e7405e96f9041e08240ee8f6881670234036808f003602f428896f901650236036808f003614440188005011a0aec06f80d7036608b41078097040a149c01880110bee3fa437781e70729035e15d80d7035d037e00d806d01bd035e173925e811b006c047806d0a22083c10480d680db17cc036404580621bbc022406d80da0aec04780970a4e00c4008808c81bb00c400283ab06421a3c3778a5a80db023c00d8e95006200140118aaf035e083c288809725b201b444187ff27e6000441e88e503ce14c4078821721c502f606e80871042206444a90eb0245023e00d85110a4e00c400880bd01c25be4861808f0076038605e80050062554c07c40df841e14441a980d78a62076c47040cd853a114418087b705c610843f540bd800a00c428886f7058a0a2c5028226811f00c42938011002e42742f980050062554c0814073806200bc04c4059806200bc377853f0a9610cc039401b8036023c2938031002217cc81b403b80621414002828b0de600bc68480910bfe1a2c052401b8a4e00c4008808f206e0014018803b2aa6006c04783dc808b001401895530046013425c81c1155e1ed42ff87f306fa03f405e403b811e3a2200dc08f008a033400d805908be1444293803100223ffc817903705760b54b4193f300da16cc2d8840f007621840f8401b80b2117c018800500462abc288852700223ffc6658ccf206e06bc0f781791f5a16b400d40cd811e011404b80310a4e00447468e7d0576023637782ea80b3005c80b4045811e00c400295531d1100c6002852702522ab4018800b008a3cbc02c8017010e20843ff80cc808b00c402280d700b2001401883690502021c06e8821103222548758123218d0166002852702522ab479f805901ae00141b480df05023e7cbde827102ca431c01882bb218217dc04640df800a0da4026805901ae06bc25b8ec70502037c7cf85fb1fdd037e0188045085e14440f381552cdd016602c80050a4e04a45568f3e819b0a04884866280b3035c002836900b20a0401880450a22430406f965080b3) (q (ReplayFast.packedGroup 6 0x4440058f3b0de20b9435082dd056e2922088c09701a2044426692ff024a09c44ec412585ca004c05e923d031204a2088c09716ce132c6c28d89257a008c29e8ec281a31b4c068811102964914092414b8da606340be8509029505f6369818d0d420b94266801302de048c0ca802304b64bfc91e93d900e20974142828d2eb64a340be41958da6052c0c6c4fb0e61044600180d1001606c479d40d180061b4c06881111a4a002a088c0230da60b940c6825b141a14249ec8111002605b497f84cd017a01c4217868f000a293a0c6c6d3024a044628e8c9881a30344088860902490446088814a831306649b9414b8a7a04a2088c6d30a3a13ec29c40d180063ce204bc0970143182401e40978006025c6e1803d013e14f46d6409f8a3a13f429d40978df600f2001d73f000500ce2fe8110800703440a18003024202840198b2102d900ce0508195038a025c09881df226e00cc13d80f10642093443690eb224e43c204bc0a1032a025c28b818d0296027c0e0414b81424a74579882725ca0432050c0a1037e32040a583cd08660c42050c1bf062a06541078ab702da071405080a303664fca050c189226e02820dfc1eb03aa05b40df81d10306065404780a1838a079c05093f3016a03c20f5c1cb021d065614f81678a6a0262050c1e7012e071416e839302ce215c41580a1026210bc15a81948143025c28b80a08223131c37a40e5825a0392001d73f000501561a7835b00aa04420dcc6f1097903a6333856904ca0c8c1474003800603460f5811c80ef183437e845b2eb500a622d80768007000c014409f80662a22001c0032aa6050a014c1e50cee0b1428b810d00664bf404f4003819a034404b80e90052000a074c1ef012e071416e81e5019a0aec0d98205141503460f281b907924b92001c0cd03de03440b6810f03ca03e40018c891081000e21781a303ca0c8428b92d9110a1ffc455882d078e4464000800301d2173cb4141ef83de00cc0dc41ef819a07941e4911881a30344066818f03e503460f780cd03e203e40f2851703e6134c06881b883e7079428b81f3104e4464001968283e72bcc0f241f18a5604fa0f7c1ef0a56050a0f7c20f03ca03340d98bcb104e214c07c820f0366063c7ae808e81a300cc06841ed84da4c7a0f5d73f038a17cc06b41e9852e05b20f2c1c501ad071e94881c683bf004c06a41dda212035a0d2c16d2cce4f4c0d241db81e210e403141d3835a052202cc1ad01aa010402c40ef86f2056a010c3f507e203ec077802080cf043c06b806700d1062e0ce818a828b1ccc0a241cd84f652920e4c0110285062e0c580b2838f2ec400941a18342122a0e2c1c52e7e050a0e2c011098e1b8400841b38366043a0e1c19b0d9d070600980308373004c0864081810216fc26e414d8b7e020426e814d062506de41e93ee836b06ec15689ec8143063405041b383ce023a0ccc199030106c626586f483271b4c0d8407187c601c20b5c19302d506a630381a883630b9400c41af869a09a20d4c6ef0b09069601a821d02d901f6457807c825f56a49e9812e832f146c00841958756083c0f38a0b173a2902002c00506b90646002822a806b001401a418f800a07ca0c6c0050d6106060028a8482ff0014605417b800a2eaa0bcc005217d05ce0028bac82df00146b4416d800a41da0b4c00517d905960028ebe82c7001475e415b800a40b20acc00518c9055e0028d7a82ab00146d54153800a3a120a8c0051ce5053e0028d7e829700146614149800a38d20a2c0052149050e00290ba827f0014815413d800a3e5209cc00520b104d600290428263001482d412b800a4152094c0051d71049600290b6824700146b24121800a42d208ec0051d75043e0029028821b00147194103800a424207fc005211d03f60028d3081f300147c940f1800a3e5a076c0051f21039e0028dd281c3001473140df800a31a206ec0051eb5036e0028f6681b3001484940d7800a42f206ac0051c6d033e00290b8819b001482b40c3800a3fea05ec005204d02ce0028f4a8163001477340a3800a3f9a048c0051939023e0028fe2811b00147f0407d800a379a039c0051fad01b60028fb480d700148534069800a428a031c0051f0d01660028e26809b0014757404b800a4282024c005209901160028d46807b0014718403b800a37e2018c0051c0d00be0028ea4804b0014748401d800a2fc200dc0051da5005e0028f348017001479940079b82001600d80170a42001402380070a4e00c4008800b061e1334351864f2b7e162c034401b800e006c29380ff0061005e018852700220a0c003c0070a7a001c00e8017000a00940d680310076417401797bd1b165d847b5402f800a00ec01281ad003a005c82e850f000e19dc53e8fb9099a1a8c327802f051a01ac164403b8016001413e8024803b001401281ad0219005e012803b003a001c00580171aaa016201dc007002e001401281ad19f6016200bc017004a00140d680e7003a411a012c0070a1e006c022803b007a3ce40128f0a807b00ec01e8007003600c400286f30516012479c97bd1a125d8476b4049800e00f406784a1000a0a2c01886f300760114005850f0036149c0088f2b29d219dc40e8a7d117e3b94684822715be189430f804b259a084c768403b800e006c01d853d1e1500ee003803b0079) (ReplayFast.packedGroup 6 0x1c02d807d07564d94001809900890226003813100da022406d404380e6001c21783ab0086585408d8aa2808701cc002820f07564d9400180450f6a01cc2178007000a0eac10793650006011404682e500b6010c8a48d191545023600382e500b6083c00883ab16a61ed404d914908ba02441a695ad0119026e107800700b60eac1728b530822104c048808d811a28541748a3c81231bbc168408d811a0ed451182e91495023651f8a16800b1424b2c808d06324d9402392c100e614240028007021d01c613d80c2800b0014038827b0255001603880bd01da0014081408d8632011c960801126ca142414f945302e2002400d852115d2258c50d81af03fe14d489d809a80fb02440ac817b190202240ab4073a6ca01cc03e8ab702d901f6039804baaa2011a01ed4b70fa61084056401b803603bc020803d009501ce0dc816d136a2c84284812100e300f4087401b819e006c0ad406f82c2013c10389ca80b306b400b404d81625bfa024c27b025a52240724047ae7e005a022c01102da0094076808d0112033a012c00702da043400b80b9008e01fc0128a0d009a2ab40e781bd01fe130c2b49715177e48f4142861d028e032c0374025823a07240868111010e20843ff81dc80472ba4022400b8af202e2003c20f0016008c2ba80b902f6001c0b9804902aa009403880110a0a035402c8521029a01f2038c00b004615d405c8148804b002c01185750172001c0128575017205cc0bd85488093002c89b8022804b112ca3d80fe8047043429a8017041e002c8d280ff155a0eac05c89c3035a0094052802304b601c407c8321149e10bc0664025804a067c0cd80e0804b083c00583ab009200940eb4049802e0eac0d682a3002e469407f8aad075602e44e1855915720c840708533170d002e1d5820f021a005c05c81ad0092048c005816f00222ab407f85790986270c00280ed04e6066c0f082ad157101260868139021a0eac107807300920472039c017035a01cc07f8e9f226501ce00b820f08da2ab4284803c809b005c65d93d901fe14245564049821a005c0d68031075601240f082a313d9012605c8559002e011c9fa967701fe1284b904031833e068c0944025804a067c0cd815507a60382012c025002e06b41e991a501fe2ab40088049064203c4070937301b500960bd800702e600c402680110a0a016429080250102031c07f404d83a6001a018c155075600c4217804d01ce0c8403982ad144e046c5154073806200449b980d4809b16fc42581b480930eac1518049017215cc343404982aa03549b98030804b01fc290805315d2258ca8f80c9143607fca769345096a193c01282db0de614d432097a2804b074c2254001825a012401295a9281e2074000883d01c500960968321009a058cae2801110220594437804123ca0092024c4a5025e013201ec01701fe006c01e80f90092050c07f810d23e2128407a8ae92b7e21e42c38073019a0a7c6b9407390f2041c0b682a11ae501269ec818301f22ab4506816d0172156401186a1008e06b406681dd0642220c41e84cd182203aa01ec01b007a04742e380f326e6033201ec0f9003603fc0a186a100ce06b408691f115d206b408684a12b7e161c09685610a6a171c08e919b0de618943de81a4803700f407f801b01ae005c0088aad021a4ae4034401b81ae03fc0088017155a0434b2f91f0800703fc00d8017000600f607880110279000e001803d021a01247d5852100a620e4874931103c602bc06b801105a6112a01ec5610006171c01e8aad0022097405a81648093043407a914e8007000c05980a300222ab40868049257201ca024d4ed0005006e04780f90b8e006c086803d0d42009c2ac8049016b16cc04291f32aca207410b81b6809303fc2e3801b021a005c556825d0239006e07f801b029603e40968fab108220e442187ff21d24c440f182f10bea02d42d9845f0cee54ac092816d02a244240a284b3009105464b18940829703fc2b080f8803716cc22f84a50a26453c00d80412d06036a092c5b328a24fba083c32104f6040e126812d10e621d441f88152912438a058d283232d000e00180b08037000c00d40078006001a05cc017020e009a050c0e103760542013c017035a009c0664065a6ba50840b54027804e005c0328aad0205019609280b9004e344c03284ef0306052c9b981570141052e9b980d8817302e4013802f002e2ab400e81690a96049605c811d00b6002c088812526e6035a092c017035a004c0d0817f00ea348c0b64111802e06b406640b9802e06b4066811101ae0494884888310e202e489b80f9002e2ab4506816d064208e412640b9802e04945569109110621c4506816d08be044402d800b06da2424b41818f0b4a133407c80b9247904e697f8016824b009c07f4111802e041e0d6810680eb069c0c04027804e4bd48e484c309022e3c26d84e10986005c03a8163002e06b4043882102721ffc884817881e706640ce80e080eb20c401380471b1e01d4330956c813b03cc0a9809d01b903ce0798151030a0382079c09d030e02ca052c50727b102862ff80a48017002c0674097839a2072049c9b50125005e0018016807b062c046818501d9002e04b800b2e7e04aa005c003007a06b458e800a807b00f404b8e09014203ca068c51d21e9025e001809701a2))) (q (q (ReplayFast.packedGroup 6 0x549c980fe802b011c0038025007201b413d8087103a204c0308127104221d401693fb0af2158c26d8625049e0c6c0828015017e030403c404780da181407f804700ae4e4c02c40478c0a002c475811c8017023407f4007800e03fc02381530016016403880b68017001c00580fe808f001ca4280fe800f019c0468047000e054a023c09100b24e4c0334035806a24da000c00100de011a01ec03d008d008e011804680e30004038404d80020132051c0010d090066000801880f301e402340a19606011a04fc117008d026e351804681330c5c02340939436011a048d2ff008d023e0009543008d023602380010895022e9a28046811346cc023408392c6011a040d12f008d01f6053804680a30144023407b800204d203bc001208d01b600080cc80cf0004061406580021172031c0010545015600082ac80a70004147404f83fa011a022c521008d00fe0298046802f011c0008a1b2482005a01dc047000200ea018c045008d005e3368a1b23b90006018860f008e00c409d80d7000200c401f860d002d00060188001011e00fc45781e8806300c4b9f81e48063013c0188047000205da018d73f0286011c01f973f0a6a000402780ff00aa023c40c90e910421ffc02985210cee01940b6829d00c6048453e9347055e1ab435986f3268a12d48d98b450c9e56fc2118031023d018e14e816680ab021c01f404f808e5cfc3508066808327ec03e89d2807f5cfc010c021028500c61a794148053018c3e987870225008600f811c8037274c4f0821f13b90006000803e800b15c427f94108003011c00285ff0b7e01b429a815f035a0164137801f0dee141404c8d130f6a0b04188816d14ae15642b886250d16060c07f8b87010202840a98521000100160368029021e011c0368029007e010425a85210dfa006c9a2864f0a6a015489d86492b7e161c1db801101ee0014018829d2306008432d812900f6033a018c06d02da00c4023806d02da00449a986fd0036193c29a913b0c92014c3f9861f0b2a013c15c807701f6258c100928d219a0e2203bd3532d72040438d94b6809f1bf40f08083065a0452010c04700c600fc03680110a6a1bf4014801b00824d14327852100aa44ec32484b52b7e161c07b935300a6001414e91830f6e12cc5c580210bea03fc08e80bb01f10106023806d007e00440148066807f01b40a14029808e14d40fb8029026601dc9a982a6806f011c0ff8cc4800b1bf4002401b808e008c0208137029d00160368005003613048998b4d007e5ecc17f933c8037011c29a804f0116006c16991e306f60804044401b808e4b04036801b004601040a7401b808e022c027801b00da001429a913b006e0b3c866836502160234338975319424b8a046c59f0b322e647e74037808e013c960806d0a6a547c18390cd04020244056401b808e4b0403680050a6a023401f804f011644ec3f887f30efe00dcbad9353007a52dca8f8c3509b6006a01bc04705a61f4401b403f808e4b040368535007e00ac281941f0126148c118409380ce011a045c047258201b405581af09b61484045404f808e4b04036804f03fe01fc93289630123136c045d659003501b602397af0e02182404f806c801b27dc00689ea80fb08844fa406d808e12fc28e807f00da01f40d787010c1202340458336811b1c6439197650afa2bc2045c0470c121474380853b09c2137c25f807f00da01f40d7926505a655b400a8365227635dc18280d30189022689d80368107115c1448fce80ff011c02781ff015101f6023851d059e0804056406d81a2011a035c0472dd20162031c07f008d01761a6838315bd0166b9f810c808b13dc738403b86be013c0b04013802600d628e80468027004c0a140178106116c01486fd00ee2f843bf978a802700d4066803500b2004c08680170a42136c01d811d032e021c41087ff221201140354059806a033402c80070239016601a80cd032e035c19c810e809b1bbc2608c670c6a03a4338404580724e4c13d939b010e0364250882127fe21d414b80f12aae05b2021c4a50c2d00ee8a08002806b005c0cb803501ae148403480ff003e047402084e909b632940b68059021a129427381ab115e5c840478561007500d631a84db267e007c08e80f90b8e13a426d8ca5003e00d437b808b104222b43ff887505961e4c0b6819706420f1c21280d7281259fc126403ba74203e2013c5230a36005a00fc003226e001c00188eb000a024c0664007800623ac0878005011e01cc003805b05ca000c475800507560e4c00f8b5322d209ec50b401f80e60e4c2178a6100e610bc00280110756452420c8a41056e035a001c00500224d9403980030086011407f815b1f5a070c22f96ff06420ac4441883d10e2007c02e8559004e00ea022c04300e60c84008804503964a74a7280cd01ae44244418871049a09ec0bd81a8808b010c002801100e6011406b806300da0644026812a80c7011c039800507560a7ca298009111e45248ef808e808b0c841728013021a09ec126886d21d2449c88480cf154e028a021c003000a004403980dd01e202cc0218063008a10e4076404582b2072c0d4404380e60044078800501665bfc44288570086432c0234043800a02cc0398393008e00449ea94e5030603b40ed8d0325a5000e0398011000a010c044829f041e) (ReplayFast.packedGroup 5 0x51a2018c0212e7e009450c806c8053008cb9f802100da10bc0b68019084a00c41f687e1005100c6011973f0042009401880010042083cb9f806d085e05b4015800703b2057c215843113ca279c39c876b1286228c1cd89db07ae275a01cd73f004201b42158431007227944f4826b13cd00e6010973f00620092011c02b006a008c019403580025cfc0038021041e0184037812880675cfc010802513a600c6096804680470084b9f802500da001c107800504f627aa00dc021084a006c10d804080435cfc010802300620064369806d00e2072406b808710422254a324031805e109400fc01100e21bbc30693572eb6013c044804d003d00be000812080475cfc087401d8072008c07e8043003900b61a8836100a5007e02380ff008601a2002c09f070e016a000c02d0062007c000813f005a15c427f84c10902002401885ff0b560254ad386370c5e00bc00094751a1a00640b6805513620ea4945822f046a001403e9399021100b6019802d09f203fa016c03501fd007e019801f005e012c07f803b098215c4003802d041e00042ff85a12b8e16ac08c855300b600141c287b902da01549bd403b800212b403a8caa80670004025808c805f0004015402d80e20004035802c805328c44eb8221145500063778033005200043e09252800300a42208453002217fc137802f07c60c44273803b0002014403c402f80520eac03985ff04de017c3e08af10a0a2dfc34d869728220014340867f0c4a156407f918b170e05a2014c0330a0a001c00880030f6a00a4303837d00ae1fa2014c7b502da001c00180110052141401780630d3500be27486810cfe023c01e82750fd64f04345805d01420192014c5ff0f6a00cc0b680110a0a0df43f480290f6a001c001806d0942141427384e9059617bc2f48b930c4a060c2ac8059005e025c042402f80da00fc017847104f60f2a02bc02900c60cfa015d73f011a03fcb9f802b00ae043a015d73f011a01b401280ff0056140c13d84c10906189453581c902f101d604d86570031019603283a31661016e02d815c80a7016c0294059899a0162038c1c700b1005e00b8080809b071c026406f8b8e03ca033c5c700e90186107819880bf001c04e4057a6ca028a023c00701f100fe00380e08073001c06f402d804a04fa00fc077006201b200ac1e30105001e0038069003e005407f401f803e00fc0228007004612bc016809b0132193c0f6856300b2196c32b8093143e29fc0a0805f13c5007e00f8039002a01ea01cc6d327fa006200ac0150119007e0c98015896a00440474007802a5214003401581fe023400f8007823a011c003802500da)) (q (ReplayFast.packedGroup 4 0x1400e804310f201a400f808b0c9e05d2000c00701f2000407f802f000e019c042881f10d20014021810f00d204b400a8222800b0094038810e80035cfc003800500060474000973f000e00140018035002201b40059373019d002eb9f804700425cfc01294e9103a20f44098007000a000c01a806d00925cfc00285590ac2319c07f4005807a5cfc010800b00da10bc0b6802b000a136c01384c109ce011401a802508fe15a4014800f001a006401183eb00350066002973f001600ac26d8027098211fc01480190fb61f8401c400f80025cfc010806d085e05b4107800b0056001401384c109b611fc0148483001e15a42bb8019136213a42738045006a0094003865d005a188c8f7873500361f6c019839f03b1006e000973f000e00841078425003616a43f681d90b1a4d4c01b402980425cfc0128007041e0ccc2c9859b00462d7402d835f00a5008e00080352e7e001c010820f004608f40ec815f0075008eb9f802100da10bc0b6842526a61fb41ec83db13d90016000973f004201b4217816d041e00ac0128007004607640af807f0052001402d838100760f5c018403bae7e0084036802504f65cfc010806d085e05b401d83ed142100f6b9f802100da00ac012862518e6047201dc0212e7e01b4215842f144228545118a17046e) (ReplayFast.packedGroup 1 0x5cfc0a1802f0022000426086350a02120c0048013002d000600381430006047407f8047000200bc00381430006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42605 : (runProg 6 (evenMask 217) (s42605,get4 s42605 0) p42605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h18 h21 h22 h38 h47 h52 h54 h72 h82 h85 h108 h111 h116 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s42605 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3327,(R Z7431 u54 54),(R u1 Z9 1)⟩,⟨Z764,(R (R (R Z4765 u8 8) u72 72) u124 124),Z764,Z764⟩,⟨(R u27 Z1559 27),(R Z6090 u54 54),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2474 108),Z6791,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3519,(R (R Z7725 u47 47) u111 111),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1021,(R (R (R Z4865 u8 8) u72 72) u124 124),Z1021,Z1021⟩,⟨Z1760,Z6226,Z1760,Z1760⟩,⟨(R u101 Z2734 101),Z6936,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z507,Z3745,Z507,Z507⟩,⟨Z1249,Z5177,Z1249,Z1249⟩,⟨(R u101 Z1937 101),(R Z6483 u54 54),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u128 Z2905 128),Z7080,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z670,(R (R Z4003 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1423 91),Z5958,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2168,(R (R Z6653 u47 47) u111 111),Z2168,Z2168⟩,⟨(R u121 Z3136 121),(R (R Z7252 u47 47) u111 111),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,(R (R Z7456 u47 47) u111 111),(R u65 Z34 65)⟩,⟨Z796,(R (R (R Z4796 u8 8) u72 72) u124 124),Z796,Z796⟩,⟨(R u91 Z1597 91),Z6126,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2532 121),(R (R Z6843 u47 47) u111 111),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3579,Z7770,(R (R Z324 u5 5) u8 8)⟩,⟨Z1141,(R Z4956 u22 22),Z1141,Z1141⟩,⟨Z1818,Z6269,Z1818,Z1818⟩,⟨Z2806,Z6990,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z557 91),Z3820,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u18 Z1324 18),Z5348,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u101 Z1997 101),(R Z6524 u54 54),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2934 121),Z7131,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z686,Z4068,Z686,Z686⟩,⟨(R Z1494 u85 85),Z5990,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R u108 Z2270 108) u124 124),Z6716,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,⟨(R (R Z3184 u54 54) u64 64),(R (R Z7285 u47 47) u111 111),(R (R Z3184 u54 54) u64 64),(R (R Z3184 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3418,Z7643,(R u1 Z103 1)⟩,⟨(R Z827 u72 72),(R (R Z4815 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u128 Z1636 128),(R Z6159 u54 54),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2613,(R (R Z6876 u47 47) u111 111),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z437 65),Z3637,(R (R (R Z7834 u47 47) u54 54) u111 111),(R u65 Z437 65)⟩,⟨(R u21 Z1162 21),(R Z5096 u22 22),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6319,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2849,(R (R Z7022 u47 47) u111 111),Z2849,Z2849⟩⟩,⟨⟨(R u108 Z595 108),Z3854,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1369 27),(R Z5480 u22 22),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u57 Z2067 57),(R Z6560 u54 54),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2951 57),(R (R Z7165 u47 47) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z707,(R Z4460 u124 124),Z707,Z707⟩,⟨(R Z1521 u22 22),(R Z6020 u54 54),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u101 Z2320 101),Z6740,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3204,Z7344,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3465,Z7676,(R (R Z162 u2 2) u8 8)⟩,⟨(R u91 Z967 91),(R (R Z4838 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6200,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2686 116),Z6908,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z478,Z3690,Z478,Z478⟩,⟨Z1199,Z5127,Z1199,Z1199⟩,⟨(R u101 Z1892 101),Z6450,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2888,Z7057,Z2888,Z2888⟩⟩,⟨⟨Z619,Z3880,Z619,Z619⟩,⟨(R u91 Z1391 91),(R Z5866 u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2135,Z6596,Z2135,Z2135⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7199 u54 54),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z723,(R (R Z4744 u8 8) u72 72),Z723,Z723⟩,⟨Z1539,Z6059,Z1539,Z1539⟩,⟨(R Z2355 u38 38),Z6768,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u128 Z3304 128),Z7371,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3341,Z7438,(R u65 Z19 65)⟩,⟨(R Z774 u111 111),(R (R (R Z4769 u8 8) u22 22) u72 72),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u27 Z1566 27),Z6095,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z6823,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3525,(R Z7738 u54 54),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u116 Z1033 116),(R (R Z4876 u8 8) u72 72),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1765,Z6234,Z1765,Z1765⟩,⟨Z2784,(R (R Z6941 u47 47) u111 111),Z2784,Z2784⟩⟩,⟨⟨Z511,Z3756,Z511,Z511⟩,⟨(R Z1253 u72 72),Z5182,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z1941 101),Z6497,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2921 57),Z7112,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z674,(R (R Z4016 u8 8) u72 72),Z674,Z674⟩,⟨(R Z1446 u124 124),Z5963,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u108 Z2200 108),(R Z6664 u54 54),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z3143 121),Z7259,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,(R (R Z7463 u47 47) u111 111),(R u65 Z66 65)⟩,⟨(R Z801 u8 8),(R (R (R Z4801 u8 8) u22 22) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1609,Z6134,Z1609,Z1609⟩,⟨(R u18 Z2561 18),Z6850,(R u18 Z2561 18),(R u18 Z2561 18)⟩⟩,⟨⟨(R Z348 u72 72),Z3599,(R (R Z7782 u47 47) u111 111),(R Z348 u72 72)⟩,⟨(R Z1145 u85 85),Z5028,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1831,(R (R Z6276 u47 47) u111 111),Z1831,Z1831⟩,⟨Z2813,(R (R Z6996 u47 47) u111 111),Z2813,Z2813⟩⟩,⟨⟨Z567,Z3826,Z567,Z567⟩,⟨Z1345,(R Z5431 u22 22),Z1345,Z1345⟩,⟨Z2028,Z6534,Z2028,Z2028⟩,⟨(R u121 Z2939 121),Z7137,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z690,(R Z4256 u22 22),Z690,Z690⟩,⟨(R Z1499 u85 85),Z5996,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R u108 Z2274 108) u124 124),Z6722,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,⟨Z3192,Z7299,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,(R Z7649 u54 54),(R u65 Z116 65)⟩,⟨(R (R Z878 u82 82) u85 85),(R (R Z4822 u8 8) u72 72),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1643,Z6164,Z1643,Z1643⟩,⟨(R u116 Z2623 116),Z6889,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3644,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1168,(R Z5101 u22 22),Z1168,Z1168⟩,⟨(R u108 Z1862 108),Z6328,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2854,(R (R Z7029 u47 47) u111 111),Z2854,Z2854⟩⟩,⟨⟨Z602,Z3861,Z602,Z602⟩,⟨(R u91 Z1378 91),(R Z5584 u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u57 Z2080 57),Z6577,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2955 57),Z7178,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z711,Z4614,Z711,Z711⟩,⟨Z1527,Z6024,Z1527,Z1527⟩,⟨Z2330,Z6748,Z2330,Z2330⟩,⟨(R (R Z3234 u47 47) u64 64),Z7351,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3472,Z7688,(R (R Z167 u2 2) u8 8)⟩,⟨(R u91 Z979 91),(R (R (R Z4846 u8 8) u72 72) u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6204,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R u116 Z2695 116) u124 124),(R Z6914 u54 54),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R Z484 u2 2),Z3708,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨Z1208,Z5144,Z1208,Z1208⟩,⟨(R u101 Z1896 101),Z6455,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u116 Z2892 116),Z7062,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R Z640 u5 5),Z3885,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1395 27),Z5887,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2145 108),Z6608,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7232,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z727,(R (R Z4750 u8 8) u72 72),Z727,Z727⟩,⟨Z1544,Z6068,Z1544,Z1544⟩,⟨Z2376,Z6773,Z2376,Z2376⟩,⟨(R u128 (R Z3311 u124 124) 128),(R (R Z7383 u47 47) u111 111),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,Z7444,(R u65 Z23 65)⟩,⟨Z778,(R (R (R Z4784 u8 8) u22 22) u72 72),Z778,Z778⟩,⟨(R u91 Z1580 91),Z6105,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2490 57),Z6829,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z296 u72 72),Z3545,(R Z7745 u54 54),(R Z296 u72 72)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R Z4896 u8 8) u72 72),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨Z1788,Z6249,Z1788,Z1788⟩,⟨Z2797,Z6974,Z2797,Z2797⟩⟩,⟨⟨(R u27 Z528 27),Z3773,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5190 u124 124),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z1962 37),Z6510,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2926 57),Z7118,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z678,(R (R Z4028 u8 8) u72 72),Z678,Z678⟩,⟨Z1451,Z5968,Z1451,Z1451⟩,⟨(R u108 Z2251 108),(R (R (R Z6680 u47 47) u54 54) u111 111),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3155,Z7266,Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z88,Z3401,(R Z7476 u54 54),Z88⟩,⟨Z806,(R (R (R Z4806 u8 8) u22 22) u72 72),Z806,Z806⟩,⟨Z1623,Z6145,Z1623,Z1623⟩,⟨Z2573,Z6857,Z2573,Z2573⟩⟩,⟨⟨Z406,Z3614,(R (R Z7789 u47 47) u111 111),Z406⟩,⟨(R u21 Z1149 21),Z5071,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1848,Z6301,Z1848,Z1848⟩,⟨Z2824,Z7003,Z2824,Z2824⟩⟩,⟨⟨Z582,Z3832,Z582,Z582⟩,⟨Z1356,(R Z5441 u22 22),Z1356,Z1356⟩,⟨(R (R Z2035 u8 8) u38 38),Z6540,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2943 121),Z7143,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z699,(R Z4334 u22 22),Z699,Z699⟩,⟨Z1504,Z6006,Z1504,Z1504⟩,⟨(R u37 Z2284 37),(R Z6728 u54 54),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u128 Z3196 128),Z7333,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3441,(R (R Z7655 u47 47) u111 111),(R u65 Z126 65)⟩,⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R (R Z4828 u8 8) u72 72),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22)⟩,⟨(R u128 Z1647 128),Z6185,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2632,Z6895,Z2632,Z2632⟩⟩,⟨⟨Z462,Z3658,Z462,Z462⟩,⟨Z1183,Z5113,Z1183,Z1183⟩,⟨(R u37 Z1880 37),(R (R Z6332 u47 47) u111 111),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2858,Z7044,Z2858,Z2858⟩⟩,⟨⟨(R u108 Z606 108),Z3866,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1382 91),Z5754,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2100 121),(R (R Z6582 u47 47) u111 111),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2979 121),(R Z7185 u54 54),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z715,(R Z4724 u124 124),Z715,Z715⟩,⟨Z1531,Z6040,Z1531,Z1531⟩,⟨Z2341,Z6754,Z2341,Z2341⟩,⟨(R u128 Z3246 128),(R (R Z7357 u47 47) u111 111),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3491,Z7699,(R Z188 u72 72)⟩,⟨Z989,(R (R Z4853 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1733 u38 38),(R (R Z6213 u47 47) u111 111),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R u116 Z2699 116) u124 124),Z6921,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z492,Z3718,Z492,Z492⟩,⟨(R (R Z1224 u8 8) u22 22),Z5155,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z1902 101),Z6461,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u116 Z2897 116),Z7070,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z645,(R (R Z3984 u8 8) u72 72),Z645,Z645⟩,⟨(R u27 Z1399 27),Z5919,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2154 108),(R Z6617 u54 54),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z3106 57),Z7239,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z747 u47 47),(R (R Z4755 u8 8) u72 72),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1548,Z6072,Z1548,Z1548⟩,⟨Z2380,Z6781,Z2380,Z2380⟩,⟨(R u128 (R Z3315 u124 124) 128),(R (R Z7390 u47 47) u111 111),(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,(R Z7450 u54 54),(R u65 Z27 65)⟩,⟨Z787,(R (R Z4788 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1590 91),Z6112,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2516 121),(R Z6836 u54 54),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z317,Z3572,Z7757,Z317⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z4914,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1813,Z6258,Z1813,Z1813⟩,⟨Z2802,Z6980,Z2802,Z2802⟩⟩,⟨⟨(R u91 Z548 91),Z3787,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5314 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1985 101),(R (R Z6515 u47 47) u111 111),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2930 121),(R Z7125 u54 54),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z682,(R (R Z4044 u8 8) u72 72),Z682,Z682⟩,⟨(R u21 Z1467 21),Z5982,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u108 Z2260 108),(R (R Z6684 u47 47) u111 111),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R (R Z3179 u54 54) u64 64),(R (R Z7278 u47 47) u111 111),(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3412,(R Z7486 u54 54),(R u1 Z92 1)⟩,⟨Z822,(R (R (R Z4811 u8 8) u22 22) u72 72),Z822,Z822⟩,⟨(R Z1630 u64 64),(R (R Z6151 u47 47) u111 111),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2584,(R (R Z6869 u47 47) u111 111),Z2584,Z2584⟩⟩,⟨⟨(R u1 Z417 1),Z3620,Z7806,(R u1 Z417 1)⟩,⟨Z1154,(R Z5089 u22 22),Z1154,Z1154⟩,⟨(R u116 Z1854 116),Z6313,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2830,Z7010,Z2830,Z2830⟩⟩,⟨⟨(R Z590 u44 44),Z3839,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1363 27),(R Z5452 u22 22),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2060 u72 72),(R (R Z6550 u47 47) u111 111),(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u57 Z2947 57),(R (R Z7158 u47 47) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z703,(R Z4368 u22 22),Z703,Z703⟩,⟨Z1512,(R (R Z6010 u47 47) u111 111),Z1512,Z1512⟩,⟨(R Z2299 u47 47),Z6733,(R Z2299 u47 47),(R Z2299 u47 47)⟩,⟨(R u128 Z3200 128),(R (R Z7338 u47 47) u111 111),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨Z139,Z3447,(R Z7664 u54 54),Z139⟩,⟨(R u27 Z941 27),(R (R Z4833 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1651 128),Z6191,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u116 Z2676 116),Z6901,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z469,Z3666,Z469,Z469⟩,⟨(R Z1195 u85 85),Z5120,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6340 u54 54),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R (R Z2881 u52 52) u54 54) u64 64),(R Z7050 u54 54),(R (R (R Z2881 u52 52) u54 54) u64 64),(R (R (R Z2881 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u108 Z610 108),Z3874,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1387 91),Z5812,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2117,(R Z6591 u54 54),Z2117,Z2117⟩,⟨(R Z2998 u124 124),Z7193,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z719,(R (R Z4737 u8 8) u72 72),Z719,Z719⟩,⟨Z1535,Z6044,Z1535,Z1535⟩,⟨(R Z2350 u38 38),(R Z6761 u54 54),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u128 Z3294 128),Z7364,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3512,(R (R Z7718 u47 47) u111 111),(R Z192 u72 72)⟩,⟨(R u18 Z1000 18),(R (R Z4861 u8 8) u72 72),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1755,(R Z6222 u54 54),Z1755,Z1755⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6929 u54 54),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z501,Z3724,Z501,Z501⟩,⟨Z1229,Z5170,Z1229,Z1229⟩,⟨(R u101 Z1933 101),(R (R Z6474 u47 47) u111 111),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2901,Z7074,Z2901,Z2901⟩⟩,⟨⟨Z665,(R (R Z3994 u8 8) u72 72),Z665,Z665⟩,⟨(R u27 Z1403 27),Z5946,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2158 108),Z6621,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z3123 57),Z7246,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z753,(R (R Z4759 u8 8) u72 72),Z753,Z753⟩,⟨Z1552,(R (R Z6082 u47 47) u111 111),Z1552,Z1552⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z6785,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,⟨Z3321,Z7425,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3337,Z7432,(R u1 Z11 1)⟩,⟨Z771,(R (R Z4766 u8 8) u72 72),Z771,Z771⟩,⟨(R u27 Z1560 27),(R Z6091 u54 54),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u128 Z2475 128),Z6819,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z247,Z3521,(R Z7730 u54 54),Z247⟩,⟨(R u116 Z1022 116),(R (R Z4867 u8 8) u72 72),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1761,Z6227,Z1761,Z1761⟩,⟨(R u101 Z2738 101),Z6937,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z508,Z3746,Z508,Z508⟩,⟨(R Z1250 u72 72),Z5179,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z1938 101),(R Z6484 u54 54),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2915 57),Z7108,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z671,(R (R Z4004 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1425 91),Z5960,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2170,(R (R Z6654 u47 47) u111 111),Z2170,Z2170⟩,⟨(R u121 Z3137 121),(R Z7254 u54 54),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3380,(R Z7458 u54 54),(R u65 Z62 65)⟩,⟨(R Z798 u8 8),(R (R Z4797 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1598 91),Z6130,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2537,(R Z6845 u54 54),Z2537,Z2537⟩⟩,⟨⟨Z343,Z3589,(R (R Z7771 u47 47) u111 111),Z343⟩,⟨(R (R Z1142 u82 82) u85 85),Z4979,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1819,Z6270,Z1819,Z1819⟩,⟨Z2807,Z6992,Z2807,Z2807⟩⟩,⟨⟨(R u91 Z558 91),Z3823,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u18 Z1325 18),Z5388,(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨(R u101 Z2000 101),Z6525,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2935 121),(R (R Z7132 u47 47) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z687,Z4140,Z687,Z687⟩,⟨(R Z1495 u85 85),Z5992,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2271 108),Z6719,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u128 Z3186 128),(R Z7290 u54 54),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3420,Z7644,(R u1 Z104 1)⟩,⟨(R Z828 u72 72),(R (R Z4816 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1640,(R Z6160 u54 54),Z1640,Z1640⟩,⟨(R Z2616 u52 52),(R Z6881 u54 54),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3639,(R (R Z7835 u47 47) u111 111),(R u65 Z441 65)⟩,⟨(R u21 Z1163 21),(R Z5097 u22 22),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u108 Z1859 108),Z6320,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2850,(R Z7024 u54 54),Z2850,Z2850⟩⟩,⟨⟨Z596,Z3858,Z596,Z596⟩,⟨(R u27 Z1371 27),(R (R Z5500 u22 22) u124 124),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u57 Z2070 57),Z6569,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2952 57),(R Z7170 u54 54),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z708,Z4472,Z708,Z708⟩,⟨(R Z1524 u22 22),Z6021,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u101 Z2322 101),Z6742,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3209,Z7347,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3469,(R (R (R Z7679 u47 47) u54 54) u111 111),(R (R Z163 u2 2) u8 8)⟩,⟨(R u91 Z970 91),(R (R Z4839 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6201,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2689 116),Z6909,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R Z480 u2 2),Z3691,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R Z1200 u85 85),Z5131,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1893 101),Z6451,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2889,Z7058,Z2889,Z2889⟩⟩,⟨⟨Z631,Z3881,Z631,Z631⟩,⟨(R u91 Z1392 91),(R Z5869 u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2137,Z6605,Z2137,Z2137⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7200,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z724,(R (R Z4747 u8 8) u72 72),Z724,Z724⟩,⟨Z1540,Z6062,Z1540,Z1540⟩,⟨Z2367,Z6769,Z2367,Z2367⟩,⟨(R u128 Z3305 128),(R (R Z7372 u47 47) u111 111),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3343,(R (R Z7439 u47 47) u111 111),(R u65 Z20 65)⟩,⟨(R Z775 u111 111),(R (R Z4770 u8 8) u72 72),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u27 Z1570 27),Z6101,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2479 108),(R (R Z6824 u47 47) u111 111),(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),Z3538,Z7739,(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨(R u116 Z1034 116),(R (R Z4884 u8 8) u72 72),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1773,Z6245,Z1773,Z1773⟩,⟨Z2786,(R Z6943 u54 54),Z2786,Z2786⟩⟩,⟨⟨(R u27 Z515 27),Z3760,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1254,(R Z5187 u124 124),Z1254,Z1254⟩,⟨Z1958,Z6498,Z1958,Z1958⟩,⟨(R u57 Z2923 57),(R (R Z7113 u47 47) u111 111),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z675,(R (R Z4020 u8 8) u72 72),Z675,Z675⟩,⟨Z1447,Z5964,Z1447,Z1447⟩,⟨(R u108 Z2205 108),Z6665,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3144 121),(R (R Z7260 u47 47) u111 111),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3386,(R Z7465 u54 54),(R u65 Z68 65)⟩,⟨(R Z802 u8 8),(R (R (R Z4802 u8 8) u22 22) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1614,Z6136,Z1614,Z1614⟩,⟨(R (R Z2562 u52 52) u54 54),(R (R Z6851 u47 47) u111 111),(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨(R Z349 u72 72),Z3602,(R Z7784 u54 54),(R Z349 u72 72)⟩,⟨(R (R Z1146 u82 82) u85 85),(R Z5058 u22 22),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6282 u54 54),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2815,(R Z6998 u54 54),Z2815,Z2815⟩⟩,⟨⟨Z570,Z3828,Z570,Z570⟩,⟨Z1352,(R Z5432 u22 22),Z1352,Z1352⟩,⟨(R Z2032 u38 38),Z6535,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2940 121),Z7139,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z691,(R Z4314 u22 22),Z691,Z691⟩,⟨Z1500,Z5998,Z1500,Z1500⟩,⟨(R (R u108 Z2275 108) u124 124),Z6723,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,⟨Z3193,Z7301,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3436,Z7650,(R u65 Z117 65)⟩,⟨(R u18 Z898 18),(R (R Z4824 u8 8) u72 72),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1644,Z6169,Z1644,Z1644⟩,⟨(R u116 Z2626 116),Z6890,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z455,Z3645,Z455,Z455⟩,⟨Z1173,Z5102,Z1173,Z1173⟩,⟨(R u116 Z1863 116),(R (R Z6329 u47 47) u111 111),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2855,(R Z7034 u54 54),Z2855,Z2855⟩⟩,⟨⟨Z603,Z3862,Z603,Z603⟩,⟨(R u91 Z1379 91),Z5676,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 Z2083 57),Z6578,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2972,Z7180,Z2972,Z2972⟩⟩,⟨⟨Z712,Z4616,Z712,Z712⟩,⟨Z1528,Z6030,Z1528,Z1528⟩,⟨Z2332,Z6749,Z2332,Z2332⟩,⟨(R (R Z3236 u47 47) u64 64),Z7353,(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z175,Z3475,Z7691,Z175⟩,⟨(R u91 Z980 91),(R (R Z4847 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6209,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2696 116),Z6915,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R Z485 u2 2),Z3710,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨Z1210,Z5146,Z1210,Z1210⟩,⟨(R u101 Z1898 101),Z6457,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u128 Z2893 128),(R (R Z7063 u47 47) u111 111),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z3976 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1396 27),Z5890,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2147 108),(R (R Z6609 u47 47) u111 111),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7233 u47 47) u111 111),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z729,(R (R Z4752 u8 8) u72 72),Z729,Z729⟩,⟨Z1545,Z6069,Z1545,Z1545⟩,⟨Z2377,(R (R Z6774 u47 47) u111 111),Z2377,Z2377⟩,⟨(R u128 (R Z3312 u124 124) 128),(R Z7385 u54 54),(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,Z7445,(R u65 Z24 65)⟩,⟨Z781,(R (R Z4785 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1584 91),Z6106,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2493 57),Z6830,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z297 u72 72),Z3546,Z7746,(R Z297 u72 72)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R (R Z4898 u8 8) u72 72) u124 124),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨Z1789,Z6254,Z1789,Z1789⟩,⟨Z2798,Z6976,Z2798,Z2798⟩⟩,⟨⟨(R u27 Z531 27),Z3780,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5192,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z1970 37),Z6512,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2927 57),Z7119,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z679,(R (R Z4032 u8 8) u72 72),Z679,Z679⟩,⟨(R u21 Z1455 21),Z5970,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2253 108),(R (R Z6681 u47 47) u111 111),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3158,(R (R Z7267 u47 47) u111 111),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3403,Z7477,(R u1 Z89 1)⟩,⟨Z807,(R (R (R Z4807 u8 8) u22 22) u72 72),Z807,Z807⟩,⟨Z1627,Z6146,Z1627,Z1627⟩,⟨(R u116 Z2578 116),(R (R Z6858 u47 47) u111 111),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3615,(R Z7794 u54 54),(R u1 Z408 1)⟩,⟨(R u21 Z1150 21),Z5081,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u116 Z1850 116),Z6305,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2826,(R (R Z7004 u47 47) u111 111),Z2826,Z2826⟩⟩,⟨⟨(R Z587 u44 44),Z3833,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1357 u82 82),(R Z5442 u22 22),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6546,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2944 121),Z7146,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z700,(R Z4348 u22 22),Z700,Z700⟩,⟨Z1506,Z6007,Z1506,Z1506⟩,⟨(R u37 Z2285 37),Z6729,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u128 Z3197 128),Z7334,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3443,(R Z7657 u54 54),(R u65 Z127 65)⟩,⟨(R u18 (R (R Z907 u2 2) u17 17) 18),(R (R Z4829 u8 8) u72 72),(R u18 (R (R Z907 u2 2) u17 17) 18),(R u18 (R (R Z907 u2 2) u17 17) 18)⟩,⟨(R u128 Z1648 128),Z6186,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2639,(R (R Z6896 u47 47) u111 111),Z2639,Z2639⟩⟩,⟨⟨Z463,Z3661,Z463,Z463⟩,⟨Z1184,Z5115,Z1184,Z1184⟩,⟨(R u37 Z1882 37),(R Z6337 u54 54),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2859,Z7045,Z2859,Z2859⟩⟩,⟨⟨(R u108 Z607 108),Z3868,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1383 91),Z5759,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u121 Z2102 121),(R (R Z6583 u47 47) u111 111),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2980 121),Z7190,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z716,(R (R Z4733 u8 8) u72 72),Z716,Z716⟩,⟨Z1532,Z6041,Z1532,Z1532⟩,⟨Z2342,Z6756,Z2342,Z2342⟩,⟨(R Z3263 u111 111),(R Z7359 u54 54),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3493,(R (R Z7700 u47 47) u111 111),(R Z189 u72 72)⟩,⟨(R u18 Z990 18),(R (R Z4855 u8 8) u72 72),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R (R Z1734 u2 2) u38 38),(R (R Z6214 u47 47) u111 111),(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨Z2700,Z6924,Z2700,Z2700⟩⟩,⟨⟨Z497,Z3719,Z497,Z497⟩,⟨(R (R Z1225 u8 8) u22 22),Z5158,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z1903 101),Z6469,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u116 Z2898 116),Z7071,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z647,(R (R Z3988 u8 8) u72 72),Z647,Z647⟩,⟨(R u27 Z1400 27),Z5930,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2155 108),(R Z6618 u54 54),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z3110 57),Z7242,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z750 u47 47),(R (R Z4756 u8 8) u72 72),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1549,Z6078,Z1549,Z1549⟩,⟨Z2381,Z6782,Z2381,Z2381⟩,⟨(R u128 (R Z3316 u124 124) 128),(R Z7395 u54 54),(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3373,Z7451,(R u65 Z28 65)⟩,⟨Z789,(R (R Z4789 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1591 91),Z6121,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2519 121),Z6837,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3574,(R (R (R Z7760 u47 47) u54 54) u111 111),(R (R Z321 u5 5) u8 8)⟩,⟨Z1135,Z4939,Z1135,Z1135⟩,⟨Z1814,Z6261,Z1814,Z1814⟩,⟨Z2803,Z6983,Z2803,Z2803⟩⟩,⟨⟨(R u91 Z550 91),Z3789,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1307,(R Z5318 u22 22),Z1307,Z1307⟩,⟨(R u101 Z1987 101),(R (R Z6516 u47 47) u111 111),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2931 121),Z7126,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z683,(R (R Z4048 u8 8) u72 72),Z683,Z683⟩,⟨Z1470,Z5984,Z1470,Z1470⟩,⟨(R u108 Z2262 108),Z6713,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R (R Z3180 u54 54) u64 64),(R Z7280 u54 54),(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3413,Z7637,(R u1 Z99 1)⟩,⟨(R Z824 u72 72),(R (R (R Z4812 u8 8) u22 22) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1631 u64 64),(R (R Z6152 u47 47) u111 111),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R Z2592 u82 82),(R Z6871 u54 54),(R Z2592 u82 82),(R Z2592 u82 82)⟩⟩,⟨⟨(R u1 Z424 1),Z3632,(R (R (R Z7809 u47 47) u54 54) u111 111),(R u1 Z424 1)⟩,⟨Z1158,(R Z5090 u22 22),Z1158,Z1158⟩,⟨(R u108 Z1855 108),Z6314,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2832,(R (R Z7011 u47 47) u111 111),Z2832,Z2832⟩⟩,⟨⟨(R Z591 u44 44),Z3840,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1365 27),(R Z5454 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2061 u72 72),(R (R Z6551 u47 47) u111 111),(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u57 Z2948 57),(R Z7160 u54 54),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z704,Z4382,Z704,Z704⟩,⟨Z1513,(R (R Z6011 u47 47) u111 111),Z1513,Z1513⟩,⟨(R u101 Z2307 101),Z6736,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3201,(R Z7340 u54 54),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z141,Z3449,Z7665,Z141⟩,⟨(R u27 Z945 27),(R (R Z4834 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1652 128),Z6194,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u116 Z2677 116),Z6902,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z471,Z3668,Z471,Z471⟩,⟨(R Z1196 u85 85),Z5123,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1889 101),Z6341,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R (R Z2885 u52 52) u54 54) u64 64),Z7051,(R (R (R Z2885 u52 52) u54 54) u64 64),(R (R (R Z2885 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u108 Z611 108),Z3875,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1388 91),Z5813,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2122,(R Z6592 u54 54),Z2122,Z2122⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7194,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z720,(R (R Z4739 u8 8) u72 72),Z720,Z720⟩,⟨Z1536,Z6054,Z1536,Z1536⟩,⟨(R Z2351 u38 38),Z6762,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u128 Z3298 128),(R (R Z7365 u47 47) u111 111),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3514,(R Z7720 u54 54),(R Z193 u72 72)⟩,⟨(R u18 Z1001 18),(R (R Z4862 u8 8) u72 72),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1757,(R Z6223 u54 54),Z1757,Z1757⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6930,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z502,Z3739,Z502,Z502⟩,⟨Z1231,Z5172,Z1231,Z1231⟩,⟨(R u101 Z1934 101),(R (R Z6476 u47 47) u111 111),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7076,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z666,(R (R Z3996 u8 8) u72 72),Z666,Z666⟩,⟨(R u27 Z1404 27),Z5954,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2160,Z6622,Z2160,Z2160⟩,⟨(R u57 Z3124 57),Z7248,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z755,(R (R Z4761 u8 8) u72 72),Z755,Z755⟩,⟨Z1553,(R (R Z6083 u47 47) u111 111),Z1553,Z1553⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z6787,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,⟨Z3323,Z7426,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3339,Z7434,(R u1 Z16 1)⟩,⟨(R Z772 u111 111),(R (R Z4767 u8 8) u72 72),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u27 Z1564 27),Z6093,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2476,Z6820,Z2476,Z2476⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3522,Z7733,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u116 Z1025 116),(R (R Z4869 u8 8) u72 72),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1762,Z6228,Z1762,Z1762⟩,⟨(R u101 Z2740 101),Z6938,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z509,Z3747,Z509,Z509⟩,⟨(R Z1251 u72 72),(R Z5180 u124 124),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z1939 101),Z6486,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2917 57),Z7109,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z672,(R (R Z4008 u8 8) u72 72),Z672,Z672⟩,⟨(R u91 Z1426 91),Z5961,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2193 u44 44) u47 47),(R Z6662 u54 54),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨(R u121 Z3138 121),Z7255,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,Z7459,(R u65 Z63 65)⟩,⟨(R Z799 u8 8),(R (R (R Z4799 u8 8) u22 22) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1606,Z6132,Z1606,Z1606⟩,⟨Z2541,Z6846,Z2541,Z2541⟩⟩,⟨⟨Z346,Z3591,(R Z7773 u54 54),Z346⟩,⟨(R (R Z1143 u82 82) u85 85),Z5024,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1822,(R (R Z6273 u47 47) u111 111),Z1822,Z1822⟩,⟨Z2810,Z6993,Z2810,Z2810⟩⟩,⟨⟨Z560,Z3824,Z560,Z560⟩,⟨(R u18 Z1327 18),(R Z5418 u22 22),(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨(R Z2009 u111 111),Z6526,(R Z2009 u111 111),(R Z2009 u111 111)⟩,⟨(R u121 Z2936 121),(R Z7134 u54 54),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z688,Z4156,Z688,Z688⟩,⟨Z1496,Z5993,Z1496,Z1496⟩,⟨(R (R u108 Z2272 108) u124 124),Z6720,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,⟨(R u128 Z3187 128),Z7296,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩⟩,⟨⟨⟨Z113,Z3432,Z7646,Z113⟩,⟨(R Z829 u72 72),(R (R Z4819 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u128 Z1641 128),Z6162,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R Z2618 u52 52),Z6884,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3641,(R Z7840 u54 54),(R u65 Z443 65)⟩,⟨(R u21 Z1164 21),(R (R Z5099 u22 22) u124 124),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u116 Z1860 116),Z6325,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2852,Z7025,Z2852,Z2852⟩⟩,⟨⟨(R u108 Z598 108),Z3859,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1376 27),(R Z5505 u22 22),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u57 Z2074 57),Z6571,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2953 57),Z7173,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z709,Z4508,Z709,Z709⟩,⟨(R Z1525 u22 22),Z6022,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2325 u111 111),(R (R Z6743 u47 47) u111 111),(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨Z3211,(R (R Z7348 u47 47) u111 111),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3470,(R (R Z7680 u47 47) u111 111),(R (R Z164 u2 2) u8 8)⟩,⟨(R u91 Z971 91),(R (R Z4842 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6202,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2692 116),Z6911,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R Z481 u2 2),Z3694,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1201,Z5134,Z1201,Z1201⟩,⟨(R u101 Z1894 101),Z6452,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u128 (R u116 Z2890 116) 128),Z7059,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z637,Z3882,Z637,Z637⟩,⟨(R u91 Z1393 91),Z5871,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2140 u44 44),Z6606,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7228,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z725,(R (R (R Z4748 u8 8) u72 72) u124 124),Z725,Z725⟩,⟨Z1541,Z6064,Z1541,Z1541⟩,⟨Z2371,Z6770,Z2371,Z2371⟩,⟨(R u128 Z3306 128),(R Z7374 u54 54),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3347,(R Z7441 u54 54),(R u65 Z21 65)⟩,⟨(R Z776 u111 111),(R (R Z4772 u8 8) u72 72),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u27 Z1571 27),Z6102,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u128 (R u108 Z2480 108) 128),(R Z6826 u54 54),(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨(R Z294 u72 72),Z3539,Z7742,(R Z294 u72 72)⟩,⟨(R u116 Z1035 116),(R (R (R Z4886 u8 8) u72 72) u124 124),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1786,Z6246,Z1786,Z1786⟩,⟨Z2790,Z6944,Z2790,Z2790⟩⟩,⟨⟨(R u27 Z518 27),Z3762,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5188,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1959 37),Z6501,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2924 57),(R Z7115 u54 54),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z676,(R (R Z4022 u8 8) u72 72),Z676,Z676⟩,⟨(R u21 Z1449 21),Z5965,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z2222 u111 111),Z6666,(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨(R u121 Z3149 121),(R Z7262 u54 54),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3388,Z7466,(R u65 Z70 65)⟩,⟨(R Z803 u8 8),(R (R (R Z4803 u8 8) u22 22) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1618,Z6137,Z1618,Z1618⟩,⟨(R u116 Z2568 116),(R Z6853 u54 54),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R Z350 u72 72),Z3603,Z7785,(R Z350 u72 72)⟩,⟨(R Z1147 u82 82),Z5060,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u108 Z1846 108),Z6285,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2816,Z6999,Z2816,Z2816⟩⟩,⟨⟨Z576,Z3829,Z576,Z576⟩,⟨(R Z1354 u82 82),(R Z5439 u22 22),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6536,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2941 121),(R (R Z7140 u47 47) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z694,(R Z4320 u22 22),Z694,Z694⟩,⟨Z1501,Z6000,Z1501,Z1501⟩,⟨Z2276,Z6725,Z2276,Z2276⟩,⟨Z3194,(R (R Z7302 u47 47) u111 111),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,Z7652,(R u65 Z118 65)⟩,⟨(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R (R Z4826 u8 8) u72 72),(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22)⟩,⟨(R u128 Z1645 128),Z6170,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u116 Z2627 116),Z6892,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z459,Z3649,Z459,Z459⟩,⟨Z1180,Z5106,Z1180,Z1180⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6330 u47 47) u111 111),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2856,Z7038,Z2856,Z2856⟩⟩,⟨⟨(R u108 Z604 108),Z3863,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1380 91),Z5678,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2093 121),Z6580,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2977 121),Z7182,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z713,(R Z4684 u124 124),Z713,Z713⟩,⟨Z1529,Z6034,Z1529,Z1529⟩,⟨Z2333,Z6752,Z2333,Z2333⟩,⟨(R u128 Z3239 128),Z7354,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨Z177,Z3488,(R (R Z7692 u47 47) u111 111),Z177⟩,⟨(R u91 Z982 91),(R (R Z4849 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1712,Z6210,Z1712,Z1712⟩,⟨(R (R u116 Z2697 116) u124 124),Z6917,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z488,Z3713,Z488,Z488⟩,⟨Z1219,Z5148,Z1219,Z1219⟩,⟨(R u101 Z1899 101),Z6458,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u128 Z2894 128),(R Z7065 u54 54),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z3980 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1397 27),Z5891,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2148,(R (R Z6610 u47 47) u111 111),Z2148,Z2148⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),(R Z7235 u54 54),(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z732,(R (R (R Z4753 u8 8) u22 22) u72 72),Z732,Z732⟩,⟨Z1546,Z6070,Z1546,Z1546⟩,⟨Z2378,(R Z6776 u54 54),Z2378,Z2378⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7386,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,Z7447,(R u65 Z25 65)⟩,⟨Z783,(R (R Z4786 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1585 91),Z6109,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2499 57),Z6833,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z298,Z3550,(R (R Z7754 u47 47) u111 111),Z298⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z4899 u8 8) u72 72),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z1791,Z6256,Z1791,Z1791⟩,⟨Z2800,(R (R Z6977 u47 47) u111 111),Z2800,Z2800⟩⟩,⟨⟨(R u91 Z544 91),Z3784,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5210 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z1971 37),(R (R Z6513 u47 47) u111 111),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2928 57),Z7122,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z680,(R (R Z4036 u8 8) u72 72),Z680,Z680⟩,⟨(R u21 Z1456 21),Z5972,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u108 Z2256 108),(R (R Z6682 u47 47) u111 111),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3168,(R Z7269 u54 54),Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3408,(R (R (R Z7480 u47 47) u54 54) u111 111),(R u1 Z90 1)⟩,⟨Z815,(R (R (R Z4809 u8 8) u22 22) u72 72),Z815,Z815⟩,⟨(R Z1628 u64 64),(R (R Z6149 u47 47) u111 111),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2579 116),(R Z6860 u54 54),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3616,(R (R Z7803 u47 47) u111 111),(R u1 Z411 1)⟩,⟨(R u21 Z1151 21),Z5086,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6306,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2827,(R Z7006 u54 54),Z2827,Z2827⟩⟩,⟨⟨(R Z588 u44 44),Z3835,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1358 u82 82),(R Z5443 u22 22),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2058,Z6548,Z2058,Z2058⟩,⟨(R u121 Z2945 121),(R (R Z7147 u47 47) u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z701,(R Z4354 u22 22),Z701,Z701⟩,⟨Z1507,Z6008,Z1507,Z1507⟩,⟨(R u37 Z2294 37),Z6731,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u128 Z3198 128),Z7335,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3445,Z7661,(R u65 Z129 65)⟩,⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),(R (R Z4831 u8 8) u72 72),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22)⟩,⟨Z1649,Z6189,Z1649,Z1649⟩,⟨Z2646,(R Z6898 u54 54),Z2646,Z2646⟩⟩,⟨⟨Z465,Z3663,Z465,Z465⟩,⟨Z1193,Z5116,Z1193,Z1193⟩,⟨(R u37 Z1883 37),(R Z6338 u54 54),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2869,Z7047,Z2869,Z2869⟩⟩,⟨⟨Z608,Z3871,Z608,Z608⟩,⟨(R u91 Z1384 91),Z5772,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2109 121),(R (R Z6584 u47 47) u111 111),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2981 121),Z7191,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z717,(R (R Z4735 u8 8) u72 72),Z717,Z717⟩,⟨Z1533,Z6042,Z1533,Z1533⟩,⟨Z2345,Z6758,Z2345,Z2345⟩,⟨(R u128 Z3292 128),Z7360,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3495,Z7703,(R Z190 u72 72)⟩,⟨(R u18 Z992 18),(R (R (R Z4856 u8 8) u72 72) u124 124),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R (R Z1735 u2 2) u38 38),(R (R Z6216 u47 47) u111 111),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u37 Z2714 37),Z6926,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z498,Z3721,Z498,Z498⟩,⟨(R (R Z1227 u8 8) u22 22),Z5159,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u101 Z1904 101),Z6470,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u128 Z2899 128),Z7072,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z648,(R (R (R Z3990 u8 8) u22 22) u72 72),Z648,Z648⟩,⟨(R u27 Z1401 27),(R (R Z5934 u47 47) u111 111),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2156 108),(R Z6619 u54 54),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z3112 57),(R (R Z7243 u47 47) u111 111),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z751,(R (R Z4757 u8 8) u72 72),Z751,Z751⟩,⟨Z1550,Z6080,Z1550,Z1550⟩,⟨Z2435,Z6783,Z2435,Z2435⟩,⟨Z3317,Z7423,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3375,Z7453,(R u65 Z32 65)⟩,⟨Z790,(R (R Z4792 u8 8) u72 72),Z790,Z790⟩,⟨(R u91 Z1592 91),Z6122,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2523 121),Z6840,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3575,(R (R Z7761 u47 47) u111 111),(R (R Z322 u5 5) u8 8)⟩,⟨Z1136,(R Z4952 u22 22),Z1136,Z1136⟩,⟨Z1815,Z6262,Z1815,Z1815⟩,⟨Z2804,Z6986,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z554 91),Z3791,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u18 Z1318 18),Z5338,(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨(R u101 Z1988 101),(R Z6522 u54 54),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2932 121),Z7128,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z684,Z4052,Z684,Z684⟩,⟨Z1476,Z5985,Z1476,Z1476⟩,⟨(R u108 Z2264 108),Z6714,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z3181 u64 64),Z7281,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3415,(R (R Z7638 u47 47) u111 111),(R u1 Z100 1)⟩,⟨(R Z825 u72 72),(R (R Z4813 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1632 u64 64),(R Z6157 u54 54),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2594,Z6872,Z2594,Z2594⟩⟩,⟨⟨Z429,Z3633,(R (R Z7810 u47 47) u111 111),Z429⟩,⟨(R u21 Z1160 21),(R Z5091 u22 22),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u116 Z1856 116),Z6317,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2841,(R Z7013 u54 54),Z2841,Z2841⟩⟩,⟨⟨Z592,Z3841,Z592,Z592⟩,⟨(R u27 Z1367 27),(R Z5462 u22 22),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2062 u72 72),(R (R Z6552 u47 47) u111 111),(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u57 Z2949 57),Z7161,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z705,Z4424,Z705,Z705⟩,⟨Z1516,(R (R Z6012 u47 47) u111 111),Z1516,Z1516⟩,⟨(R u101 Z2310 101),Z6737,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3202,Z7341,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z149,Z3454,(R (R Z7673 u47 47) u111 111),Z149⟩,⟨(R u27 Z954 27),(R (R Z4836 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1653,Z6197,Z1653,Z1653⟩,⟨(R u116 Z2680 116),Z6905,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z472,Z3670,Z472,Z472⟩,⟨(R Z1197 u85 85),Z5125,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1890 101),Z6344,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u116 Z2886 116),Z7053,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z612,Z3876,Z612,Z612⟩,⟨(R u91 Z1389 91),(R Z5814 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2124,Z6594,Z2124,Z2124⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7196,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z721,(R (R Z4740 u8 8) u72 72),Z721,Z721⟩,⟨Z1537,Z6057,Z1537,Z1537⟩,⟨(R Z2353 u38 38),Z6764,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u128 Z3299 128),(R Z7367 u54 54),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3515,Z7721,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u18 Z1003 18),(R (R Z4863 u8 8) u72 72),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1758,(R Z6224 u54 54),Z1758,Z1758⟩,⟨(R u101 Z2729 101),Z6934,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z504,Z3742,Z504,Z504⟩,⟨Z1232,Z5174,Z1232,Z1232⟩,⟨(R u101 Z1935 101),(R Z6481 u54 54),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u128 (R u116 Z2903 116) 128),(R (R Z7077 u47 47) u111 111),(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨Z668,(R (R Z4000 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1421 91),Z5956,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2161,Z6623,Z2161,Z2161⟩,⟨Z3129,Z7249,Z3129,Z3129⟩⟩,⟨⟨Z758,(R (R Z4762 u8 8) u72 72),Z758,Z758⟩,⟨(R u27 Z1554 27),(R (R Z6084 u47 47) u111 111),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2472 108),(R (R Z6788 u47 47) u111 111),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3325,Z7428,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17),Z3340,Z7435,(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17)⟩,⟨(R Z773 u111 111),(R (R Z4768 u8 8) u72 72),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u27 Z1565 27),Z6094,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u128 Z2477 128),Z6821,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z3524,(R (R Z7736 u47 47) u111 111),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1032,(R (R Z4874 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1763,Z6233,Z1763,Z1763⟩,⟨Z2781,Z6940,Z2781,Z2781⟩⟩,⟨⟨Z510,Z3749,Z510,Z510⟩,⟨(R Z1252 u72 72),Z5181,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z1940 101),Z6494,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2918 57),Z7110,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z673,(R (R Z4012 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1428 91),Z5962,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2198 108),(R Z6663 u54 54),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3142 121),Z7257,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3384,Z7462,(R u65 Z65 65)⟩,⟨Z800,(R (R (R Z4800 u8 8) u22 22) u72 72),Z800,Z800⟩,⟨Z1608,Z6133,Z1608,Z1608⟩,⟨(R u18 Z2551 18),Z6848,(R u18 Z2551 18),(R u18 Z2551 18)⟩⟩,⟨⟨(R Z347 u72 72),Z3593,Z7774,(R Z347 u72 72)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5025,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1825,(R (R Z6274 u47 47) u111 111),Z1825,Z1825⟩,⟨Z2811,Z6995,Z2811,Z2811⟩⟩,⟨⟨Z565,Z3825,Z565,Z565⟩,⟨Z1330,(R (R Z5428 u22 22) u124 124),Z1330,Z1330⟩,⟨Z2011,Z6533,Z2011,Z2011⟩,⟨(R u121 Z2937 121),Z7135,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z689,(R Z4254 u22 22),Z689,Z689⟩,⟨(R Z1498 u85 85),Z5994,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6721,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,⟨(R u128 Z3188 128),Z7297,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3433,(R (R Z7647 u47 47) u111 111),(R u65 Z115 65)⟩,⟨(R u65 Z872 65),(R (R Z4820 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u128 Z1642 128),Z6163,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u116 Z2621 116),Z6886,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3642,(R (R (R Z7846 u47 47) u54 54) u111 111),(R u65 Z447 65)⟩,⟨Z1167,(R Z5100 u22 22),Z1167,Z1167⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6326,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2853,(R (R (R Z7028 u47 47) u54 54) u111 111),Z2853,Z2853⟩⟩,⟨⟨(R u108 Z600 108),Z3860,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1377 27),(R Z5508 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u57 Z2076 57),Z6572,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2954 57),Z7177,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z710,Z4512,Z710,Z710⟩,⟨(R Z1526 u22 22),Z6023,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2329,(R Z6745 u54 54),Z2329,Z2329⟩,⟨(R Z3233 u64 64),(R Z7350 u54 54),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3471,(R Z7685 u54 54),(R Z165 u2 2)⟩,⟨(R u91 Z977 91),(R (R Z4845 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6203,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R u116 Z2694 116) u124 124),(R (R Z6912 u47 47) u111 111),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R Z483 u2 2),Z3696,(R Z483 u2 2),(R Z483 u2 2)⟩,⟨Z1206,Z5136,Z1206,Z1206⟩,⟨(R u101 Z1895 101),Z6453,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u116 Z2891 116),Z7060,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R Z639 u5 5),Z3883,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1394,Z5882,Z1394,Z1394⟩,⟨(R u108 Z2144 108),Z6607,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7230,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z726,(R (R Z4749 u8 8) u72 72),Z726,Z726⟩,⟨Z1542,Z6066,Z1542,Z1542⟩,⟨Z2374,Z6771,Z2374,Z2374⟩,⟨(R u128 Z3310 128),Z7375,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,Z7442,(R u65 Z22 65)⟩,⟨Z777,(R (R Z4774 u8 8) u72 72),Z777,Z777⟩,⟨(R u27 Z1572 27),Z6104,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u128 Z2481 128),Z6827,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R Z295 u72 72),Z3543,(R (R Z7743 u47 47) u111 111),(R Z295 u72 72)⟩,⟨(R Z1036 u82 82),(R (R Z4887 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1787,Z6247,Z1787,Z1787⟩,⟨Z2794,Z6972,Z2794,Z2794⟩⟩,⟨⟨(R u27 Z522 27),Z3763,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5189,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1961 37),Z6509,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2925 57),Z7116,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z677,(R (R Z4024 u8 8) u72 72),Z677,Z677⟩,⟨Z1450,Z5966,Z1450,Z1450⟩,⟨(R u108 Z2250 108),(R (R (R Z6678 u47 47) u54 54) u111 111),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3150 121),Z7263,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3390,(R (R Z7474 u47 47) u111 111),(R Z87 u82 82)⟩,⟨Z804,(R (R (R Z4804 u8 8) u22 22) u72 72),Z804,Z804⟩,⟨Z1620,Z6139,Z1620,Z1620⟩,⟨(R u116 Z2570 116),Z6854,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z352,Z3613,(R (R (R Z7788 u47 47) u54 54) u111 111),Z352⟩,⟨Z1148,Z5061,Z1148,Z1148⟩,⟨(R u116 Z1847 116),Z6286,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2819,Z7001,Z2819,Z2819⟩⟩,⟨⟨Z579,Z3830,Z579,Z579⟩,⟨(R Z1355 u82 82),(R (R Z5440 u22 22) u124 124),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6538,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2942 121),(R Z7142 u54 54),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z698,(R Z4332 u22 22),Z698,Z698⟩,⟨Z1503,Z6005,Z1503,Z1503⟩,⟨(R u37 Z2281 37),(R (R Z6726 u47 47) u111 111),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u128 Z3195 128),(R Z7304 u54 54),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3439,Z7654,(R u65 Z125 65)⟩,⟨(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R Z4827 u8 8) u72 72),(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22)⟩,⟨Z1646,Z6176,Z1646,Z1646⟩,⟨(R u116 Z2630 116),Z6893,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z460,Z3654,Z460,Z460⟩,⟨Z1182,Z5108,Z1182,Z1182⟩,⟨(R u37 Z1879 37),(R (R Z6331 u47 47) u111 111),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2857,Z7043,Z2857,Z2857⟩⟩,⟨⟨Z605,Z3864,Z605,Z605⟩,⟨(R u91 Z1381 91),Z5703,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2096 121),(R (R Z6581 u47 47) u111 111),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2978 121),(R (R Z7183 u47 47) u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z714,Z4688,Z714,Z714⟩,⟨Z1530,Z6038,Z1530,Z1530⟩,⟨Z2335,Z6753,Z2335,Z2335⟩,⟨(R u128 Z3241 128),Z7356,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨Z181,Z3489,Z7695,Z181⟩,⟨Z985,(R (R Z4852 u8 8) u72 72),Z985,Z985⟩,⟨Z1726,Z6211,Z1726,Z1726⟩,⟨(R (R u116 Z2698 116) u124 124),Z6920,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨Z491,Z3716,Z491,Z491⟩,⟨(R (R Z1222 u8 8) u22 22),Z5150,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z1901 101),Z6459,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u128 (R u116 Z2896 116) 128),Z7066,(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z3982 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1398 27),Z5894,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2150,(R (R Z6611 u47 47) u111 111),Z2150,Z2150⟩,⟨Z3105,Z7238,Z3105,Z3105⟩⟩,⟨⟨Z738,(R (R Z4754 u8 8) u72 72),Z738,Z738⟩,⟨Z1547,Z6071,Z1547,Z1547⟩,⟨Z2379,Z6777,Z2379,Z2379⟩,⟨(R u128 Z3314 128),(R (R (R Z7389 u47 47) u54 54) u111 111),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,(R (R Z7448 u47 47) u111 111),(R u65 Z26 65)⟩,⟨Z784,(R (R Z4787 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1586 91),Z6110,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2511 u17 17),(R (R Z6834 u47 47) u111 111),(R Z2511 u17 17),(R Z2511 u17 17)⟩⟩,⟨⟨Z300,Z3564,(R Z7756 u54 54),Z300⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),Z4908,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨Z1812,Z6257,Z1812,Z1812⟩,⟨Z2801,(R Z6979 u54 54),Z2801,Z2801⟩⟩,⟨⟨(R u91 Z546 91),Z3786,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5231,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z1974 37),(R (R Z6514 u47 47) u111 111),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2929 57),(R (R Z7123 u47 47) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z681,(R (R (R Z4040 u8 8) u72 72) u124 124),Z681,Z681⟩,⟨(R u21 Z1461 21),Z5981,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u108 Z2258 108),(R (R Z6683 u47 47) u111 111),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3177,Z7270,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3410,(R (R Z7481 u47 47) u111 111),(R u1 Z91 1)⟩,⟨Z819,(R (R (R (R Z4810 u8 8) u22 22) u72 72) u124 124),Z819,Z819⟩,⟨(R Z1629 u64 64),(R (R Z6150 u47 47) u111 111),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2581 116),Z6861,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3619,(R Z7805 u54 54),(R u1 Z415 1)⟩,⟨(R u21 Z1152 21),(R Z5088 u22 22),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z1853 108),Z6312,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2829,Z7007,Z2829,Z2829⟩⟩,⟨⟨(R Z589 u44 44),Z3837,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1362 27),(R Z5444 u22 22),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2059 u72 72),(R (R Z6549 u47 47) u111 111),(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2946,(R Z7149 u54 54),Z2946,Z2946⟩⟩,⟨⟨Z702,(R (R Z4360 u22 22) u124 124),Z702,Z702⟩,⟨Z1510,(R (R Z6009 u47 47) u111 111),Z1510,Z1510⟩,⟨(R u37 Z2296 37),Z6732,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u128 Z3199 128),Z7337,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3446,(R (R Z7662 u47 47) u111 111),(R u65 Z130 65)⟩,⟨Z936,(R (R Z4832 u8 8) u72 72),Z936,Z936⟩,⟨(R u128 Z1650 128),Z6190,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u116 Z2674 116),Z6899,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z466,Z3665,Z466,Z466⟩,⟨Z1194,Z5117,Z1194,Z1194⟩,⟨(R u37 Z1885 37),(R Z6339 u54 54),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R (R Z2880 u52 52) u54 54) u64 64),(R (R Z7048 u47 47) u111 111),(R (R (R Z2880 u52 52) u54 54) u64 64),(R (R (R Z2880 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u108 Z609 108),Z3873,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1385 91),(R Z5811 u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2112,(R Z6590 u54 54),Z2112,Z2112⟩,⟨(R u121 Z2982 121),Z7192,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z718,(R (R (R Z4736 u8 8) u22 22) u72 72),Z718,Z718⟩,⟨Z1534,Z6043,Z1534,Z1534⟩,⟨Z2348,(R (R Z6759 u47 47) u111 111),Z2348,Z2348⟩,⟨(R u128 Z3293 128),Z7362,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨Z191,Z3508,(R (R Z7707 u47 47) u111 111),Z191⟩,⟨Z995,(R (R Z4857 u8 8) u72 72),Z995,Z995⟩,⟨(R (R Z1737 u2 2) u38 38),(R Z6221 u54 54),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6927 u47 47) u111 111),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z499,Z3722,Z499,Z499⟩,⟨Z1228,Z5163,Z1228,Z1228⟩,⟨(R u101 Z1932 101),(R (R Z6473 u47 47) u111 111),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u128 Z2900 128),Z7073,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z656,(R (R (R Z3992 u8 8) u22 22) u72 72),Z656,Z656⟩,⟨(R u27 Z1402 27),(R Z5943 u54 54),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2157 108),(R Z6620 u54 54),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z3118 57),(R Z7245 u54 54),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z752,(R (R Z4758 u8 8) u72 72),Z752,Z752⟩,⟨Z1551,(R (R Z6081 u47 47) u111 111),Z1551,Z1551⟩,⟨Z2450,Z6784,Z2450,Z2450⟩,⟨Z3319,Z7424,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3376,Z7455,(R u65 Z33 65)⟩,⟨Z793,(R (R Z4795 u8 8) u72 72),Z793,Z793⟩,⟨(R u91 Z1596 91),Z6125,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2529 121),Z6842,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3578,(R Z7766 u54 54),(R (R Z323 u5 5) u8 8)⟩,⟨Z1137,(R Z4953 u22 22),Z1137,Z1137⟩,⟨Z1817,Z6264,Z1817,Z1817⟩,⟨Z2805,(R (R Z6987 u47 47) u111 111),Z2805,Z2805⟩⟩,⟨⟨(R u91 Z555 91),Z3792,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u18 Z1321 18),Z5342,(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨(R u101 Z1996 101),(R Z6523 u54 54),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2933 121),Z7129,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z685,Z4066,Z685,Z685⟩,⟨Z1483,Z5986,Z1483,Z1483⟩,⟨(R u108 Z2267 108),Z6715,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3183 u54 54),(R (R (R Z7284 u47 47) u54 54) u111 111),(R Z3183 u54 54),(R Z3183 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3417,(R Z7640 u54 54),(R u1 Z101 1)⟩,⟨Z826,(R (R Z4814 u8 8) u72 72),Z826,Z826⟩,⟨Z1634,(R Z6158 u54 54),Z1634,Z1634⟩,⟨Z2606,(R (R (R Z6875 u47 47) u54 54) u111 111),Z2606,Z2606⟩⟩,⟨⟨(R u65 Z434 65),Z3635,(R Z7815 u54 54),(R u65 Z434 65)⟩,⟨(R u21 Z1161 21),(R Z5093 u22 22),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1857,Z6318,Z1857,Z1857⟩,⟨Z2847,Z7014,Z2847,Z2847⟩⟩,⟨⟨Z593,Z3845,Z593,Z593⟩,⟨(R u27 Z1368 27),(R (R Z5478 u22 22) u124 124),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2063 u72 72),(R Z6558 u54 54),(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u57 Z2950 57),(R (R (R Z7164 u47 47) u54 54) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z706,Z4428,Z706,Z706⟩,⟨Z1519,(R Z6018 u54 54),Z1519,Z1519⟩,⟨(R u101 Z2311 101),Z6738,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3203,Z7343,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z161,Z3463,(R Z7675 u54 54),Z161⟩,⟨(R u91 Z964 91),(R (R Z4837 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6198,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2683 116),Z6906,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z475,Z3689,Z475,Z475⟩,⟨(R Z1198 u85 85),Z5126,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1891 101),Z6449,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u128 Z2887 128),Z7056,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,⟨(R u91 Z1390 91),Z5816,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2134,Z6595,Z2134,Z2134⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7197 u47 47) u111 111),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z722,(R (R Z4741 u8 8) u72 72),Z722,Z722⟩,⟨Z1538,Z6058,Z1538,Z1538⟩,⟨(R Z2354 u38 38),Z6767,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u128 Z3300 128),Z7368,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3517,(R (R (R Z7724 u47 47) u54 54) u111 111),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1014 u52 52),(R (R Z4864 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1759,Z6225,Z1759,Z1759⟩,⟨(R u101 Z2732 101),Z6935,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z506,Z3743,Z506,Z506⟩,⟨Z1238,(R Z5175 u124 124),Z1238,Z1238⟩,⟨(R u101 Z1936 101),(R Z6482 u54 54),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u116 Z2904 116),(R Z7079 u54 54),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z669,(R (R Z4002 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1422 91),Z5957,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2162,Z6624,Z2162,Z2162⟩,⟨(R u121 Z3132 121),Z7251,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z761,(R (R Z4764 u8 8) u72 72),Z761,Z761⟩,⟨(R u27 Z1558 27),(R Z6089 u54 54),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u128 (R u108 Z2473 108) 128),(R Z6790 u54 54),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,⟨Z3326,(R (R Z7429 u47 47) u111 111),Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42605 ok42605)
