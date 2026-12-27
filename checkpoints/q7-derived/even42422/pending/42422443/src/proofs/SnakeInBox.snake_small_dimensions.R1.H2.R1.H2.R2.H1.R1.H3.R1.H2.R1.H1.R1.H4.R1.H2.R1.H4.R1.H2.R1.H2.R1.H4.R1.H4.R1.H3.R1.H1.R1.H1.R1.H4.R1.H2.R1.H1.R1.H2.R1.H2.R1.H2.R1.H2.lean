import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33682 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3342685) (lf 90119) (lf 90119)) (node (lf 12685025453) (lf 8486340042399976734772) (lf 12685025453) (lf 12685025453)) (node (lf 1679501) (lf 9445453618654073847820) (lf 1679501) (lf 1679501)) (lf 140753663525040)) (node (node (lf 5704491033) (lf 1035913683047833628) (lf 5704491033) (lf 5704491033)) (node (lf 466997) (lf 806232303625043980) (lf 466997) (lf 466997)) (node (lf 136354475983000) (lf 999902477677985806) (lf 136354475983000) (lf 136354475983000)) (lf 17114816747)) (node (node (lf 103914654638235) (lf 1144019868133081152) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504365) (lf 891800691847618592) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265145767599913156766) (lf 8781650062872800903194) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304359002305)) (node (node (lf 106113677861009) (lf 1117024659453181980) (lf 106113677861009) (lf 106113677861009)) (node (lf 70922862469153) (lf 1112518863621029958) (lf 70922862469153) (lf 70922862469153)) (node (lf 1621361843396968520) (lf 9445804919216218685488) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3309861))) (node (node (node (lf 4764917767) (lf 3178861) (lf 4764917767) (lf 4764917767)) (node (lf 61027123585039) (lf 1135039059573309492) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040714439) (lf 891789697402585100) (lf 16040714439) (lf 16040714439)) (lf 1859763)) (node (node (lf 14429708439) (lf 711654512695427100) (lf 14429708439) (lf 14429708439)) (node (lf 1466535) (lf 1112510063635562508) (lf 1466535) (lf 1466535)) (node (lf 14967070875) (lf 1062970465587003406) (lf 14967070875) (lf 14967070875)) (lf 141304224768237)) (node (node (lf 18144022454287) (lf 136355549151352) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714830349899516968988) (lf 846773494955343920) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 12987084341976450596896) (lf 9445579730438756728864) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3162371)) (node (node (lf 6778429481) (lf 6641602578033813061672) (lf 6778429481) (lf 6778429481)) (node (lf 141300197695649) (lf 135805658841168) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925347) (lf 8707863105269526151228) (lf 1925347) (lf 1925347)) (lf 3359035))) (node (node (node (lf 221195) (lf 3506547) (lf 221195) (lf 221195)) (node (lf 1369121227842879528) (lf 1144046259633373248) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1744981) (lf 8781650055176219508748) (lf 1744981) (lf 1744981)) (lf 16980549813)) (node (node (lf 85232590957988797898440714) (lf 131952670801960) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825541145) (lf 103366105989134) (lf 3825541145) (lf 3825541145)) (node (lf 121510733455517) (lf 8781370839695903424538) (lf 121510733455517) (lf 121510733455517)) (lf 9335178535360133824700)) (node (node (lf 122608365609119) (lf 8264852999531353325596) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401632412) (lf 1153018270220443696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772475619) (lf 8707863089876363362336) (lf 15772475619) (lf 15772475619)) (lf 3162383)) (node (node (lf 11745419399) (lf 1117024660258488360) (lf 11745419399) (lf 11745419399)) (node (lf 15302557900) (lf 1112519965682810988) (lf 15302557900) (lf 15302557900)) (node (lf 139104127393965) (lf 8781650087062056714310) (lf 139104127393965) (lf 139104127393965)) (lf 3211591))) (node (node (node (lf 9961593105864873598986) (lf 3383707) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 132504104607913) (lf 1080990369707769956) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430134471) (lf 87966299193358) (lf 14430134471) (lf 14430134471)) (lf 13872528070710259515448)) (node (node (lf 4093878299) (lf 1008905282241953844) (lf 4093878299) (lf 4093878299)) (node (lf 11585104751532957909018) (lf 806241100657721370) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701855) (lf 9445579727140221845530) (lf 69825498701855) (lf 69825498701855)) (lf 9445881521099733975230)) (node (node (lf 10625756950164884652056) (lf 1080962877084827676) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325103) (lf 1071960072789655603) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526599) (lf 8781541988576371720240) (lf 131407143526599) (lf 131407143526599)) (lf 3490073)) (node (node (lf 102266259734690) (lf 1035922479140896812) (lf 102266259734690) (lf 102266259734690)) (node (lf 745551) (lf 6936669403027247153164) (lf 745551) (lf 745551)) (node (lf 140203907735727) (lf 8781650099156684619868) (lf 140203907735727) (lf 140203907735727)) (lf 3260753)))) (node (node (node (node (lf 286739) (lf 3293535) (lf 286739) (lf 286739)) (node (lf 15906349229) (lf 8265006135112823734324) (lf 15906349229) (lf 15906349229)) (node (lf 1695823) (lf 8117360102938608271372) (lf 1695823) (lf 1695823)) (lf 2056437)) (node (node (lf 1243039680132481042) (lf 810742495423397932) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 1098981675520925874) (lf 806241099718197260) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6241869907) (lf 108857020432398) (lf 6241869907) (lf 6241869907)) (lf 9372081034554964132026)) (node (node (lf 121508719730843) (lf 16107307080) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860077) (lf 98417028759584) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371950412022486253726) (lf 792721500716531744) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358904033)) (node (node (lf 8265006124671624773784) (lf 9372062967922403770396) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288176160) (lf 1153030368271532102) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925227) (lf 8707755018878469062716) (lf 1925227) (lf 1925227)) (lf 3457327))) (node (node (node (lf 1630343) (lf 3309933) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 9298023806540972556346) (lf 11879702695) (lf 11879702695)) (node (lf 1513262256791076936) (lf 8781541968785162420236) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8121131061)) (node (node (lf 3825475609) (lf 837755302262030364) (lf 3825475609) (lf 3825475609)) (node (lf 2023615) (lf 1062947927746248716) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 1071978764487606286) (lf 1810525) (lf 1810525)) (lf 141304224719069)) (node (node (lf 34636831121423) (lf 1144052853481914492) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021045) (lf 891809491229130800) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821471) (lf 8707755003485306273824) (lf 17248821471) (lf 17248821471)) (lf 3293443)) (node (node (lf 1315106070263562274) (lf 8264952085320225423400) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 9445602264933595545760) (lf 999920075568562268) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68726792478765) (lf 9445795918614033694780) (lf 68726792478765) (lf 68726792478765)) (lf 3195197))) (node (node (node (lf 1206988891270258698) (lf 3408249) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 97318524526761) (lf 131956831207496) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832804051) (lf 9445804899425009385484) (lf 14832804051) (lf 14832804051)) (lf 9298276040562678857908)) (node (node (lf 102815008776339) (lf 94567664255020) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622745) (lf 12013142030) (lf 12416622745) (lf 12416622745)) (node (lf 139103053717661) (lf 792718202181648410) (lf 139103053717661) (lf 139103053717661)) (lf 115457138711704186634747966)) (node (node (lf 8191210140627843104918) (lf 6862963500321660567580) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592315) (lf 891816085010481203) (lf 4362592315) (lf 4362592315)) (node (lf 7852630117) (lf 9445795903220870905888) (lf 7852630117) (lf 7852630117)) (lf 3293455)) (node (node (lf 1384489) (lf 6862999537914772619308) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848834) (lf 720652908340822028) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9298240007368015970476) (lf 9445804931310846591046) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3424585))) (node (node (node (lf 97317584773261) (lf 3539327) (lf 97317584773261) (lf 97317584773261)) (node (lf 8855301943827497287824) (lf 1117024664419237990) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9076798001593970114710) (lf 1071944679626637326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056315)) (node (node (lf 51131384569883) (lf 864793392700719162) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685107355) (lf 1112497969947000858) (lf 12685107355) (lf 12685107355)) (node (lf 105785658228184424664186958) (lf 8707755000186771390490) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023841401)) (node (node (lf 88521357631641) (lf 8264979100320919928860) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325167) (lf 1153024867290767420) (lf 17114325167) (lf 17114325167)) (node (lf 1108012517094375590) (lf 1062946276331094064) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3277083)) (node (node (lf 128655344124066) (lf 1080987067414741036) (lf 128655344124066) (lf 128655344124066)) (node (lf 876611) (lf 8191048000041778364428) (lf 876611) (lf 876611)) (node (lf 9372026984762366017710) (lf 9445804943405474496604) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 130304007577741) (lf 9371810779537410097204) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465167) (lf 9445525676248111906828) (lf 5436465167) (lf 5436465167)) (lf 2056439)) (node (node (lf 2080579607) (lf 131954280783936) (lf 2080579607) (lf 2080579607)) (node (lf 516153) (lf 891789696731340812) (lf 516153) (lf 516153)) (node (lf 6107586587) (lf 1071965570347876366) (lf 6107586587) (lf 6107586587)) (lf 68727731888189)) (node (node (lf 121508719730829) (lf 131956428898400) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221912093) (lf 990890335050367008) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332690051105) (lf 8781442900588476366880) (lf 53332690051105) (lf 53332690051105)) (lf 141303956250849)) (node (node (lf 1335331) (lf 9371756724247253647390) (lf 1335331) (lf 1335331)) (node (lf 141300197744817) (lf 122057803939920) (lf 141300197744817) (lf 141300197744817)) (node (lf 13355992209000642732130) (lf 999902477678149692) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3260721))) (node (node (node (lf 11342585991) (lf 3260783) (lf 11342585991) (lf 11342585991)) (node (lf 131404458762415) (lf 1144046259230720058) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 1062926485121794060) (lf 5839167571) (lf 5839167571)) (lf 7852564533)) (node (node (lf 12416458905) (lf 1116978479159509020) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361316282518) (lf 1071933685114978316) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 1153052355081388046) (lf 68725987057693) (lf 68725987057693)) (lf 141304224522429)) (node (node (lf 34636696870927) (lf 810731500642664472) (lf 34636696870927) (lf 34636696870927)) (node (lf 139101174472885) (lf 96765009854512) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101304993) (lf 999887084515360800) (lf 15101304993) (lf 15101304993)) (lf 3547567)) (node (node (lf 3154436131) (lf 1080981569588084776) (lf 3154436131) (lf 3154436131)) (node (lf 581699) (lf 1071977669606621276) (lf 581699) (lf 581699)) (node (lf 13429788191944845590572) (lf 1062958370958999622) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3326269))) (node (node (node (lf 112160656195725) (lf 3187075) (lf 112160656195725) (lf 112160656195725)) (node (lf 106114751783057) (lf 8486511196778003169364) (lf 106114751783057) (lf 106114751783057)) (node (lf 2007253) (lf 84667764260878) (lf 2007253) (lf 2007253)) (lf 974935)) (node (node (lf 981886983818403986) (lf 1116987275252531244) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711688377) (lf 135804450734094) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811344028) (lf 8781442897289941483546) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304358887647)) (node (node (lf 1318945) (lf 8412490002516081475612) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 103362079621180) (lf 4228341791) (lf 4228341791)) (node (lf 134156258156770) (lf 8191201142220318539824) (lf 134156258156770) (lf 134156258156770)) (lf 3227925)) (node (node (lf 466985) (lf 1080962878158569516) (lf 466985) (lf 466985)) (node (lf 126458200178887) (lf 76971182768140) (lf 126458200178887) (lf 126458200178887)) (node (lf 69826438324271) (lf 1153042459476590672) (lf 69826438324271) (lf 69826438324271)) (lf 3162443))) (node (node (node (lf 188435) (lf 94567664214060) (lf 188435) (lf 188435)) (node (lf 483379) (lf 1144052859924365436) (lf 483379) (lf 483379)) (node (lf 15101255833) (lf 96762392346638) (lf 15101255833) (lf 15101255833)) (lf 8523833451)) (node (node (lf 33537319477261) (lf 1035930178541109306) (lf 33537319477261) (lf 33537319477261)) (node (lf 16845889723) (lf 990890334647713818) (lf 16845889723) (lf 16845889723)) (node (lf 140202833862875) (lf 999883785980477466) (lf 140202833862875) (lf 140202833862875)) (lf 70927023808577)) (node (node (lf 123705863954577) (lf 1080969474154692636) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356260913) (lf 108859637760070) (lf 35738356260913) (lf 35738356260913)) (node (lf 6913040457) (lf 8707854091473201627184) (lf 6913040457) (lf 6913040457)) (lf 3211553)) (node (node (lf 7315267629) (lf 1117024660526923820) (lf 7315267629) (lf 7315267629)) (node (lf 1794253) (lf 6493974566855176880140) (lf 1794253) (lf 1794253)) (lf 9372022478413690945710) (lf 3473751)))) (node (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 1080987067951611956) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449862223) (lf 8191201122429109239820) (lf 7449862223) (lf 7449862223)) (lf 2056419)) (node (node (lf 10671562903) (lf 138554572243011) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 135799081926668) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 129749620490254) (lf 16846135515) (lf 16846135515)) (lf 68727329366109)) (node (node (lf 8117414157133615939724) (lf 131956697333860) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570745373) (lf 1071944679626792992) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010313297) (lf 8117414157129253093408) (lf 70925010313297) (lf 70925010313297)) (lf 9482770506747171569856)) (node (node (lf 1859747) (lf 1080990365010149406) (lf 1859747) (lf 1859747)) (node (lf 141300197728433) (lf 129750358917200) (lf 141300197728433) (lf 141300197728433)) (node (lf 1941739) (lf 8191345264005464424508) (lf 1941739) (lf 1941739)) (lf 3408183))) (node (node (node (lf 11275534470) (lf 3359091) (lf 11275534470) (lf 11275534470)) (node (lf 1450033) (lf 9298167925027583557696) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 8707854071681992327180) (lf 14698586323) (lf 14698586323)) (lf 16712114389)) (node (node (lf 50031738740763) (lf 810734804009386014) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120639541) (lf 98416625664014) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861148) (lf 720660608143589402) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445872513900345131228)) (node (node (lf 88521357615255) (lf 1080987066072563736) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905906333) (lf 999897535378866224) (lf 139100905906333) (lf 139100905906333)) (node (lf 7181492323) (lf 8191345248612301635616) (lf 7181492323) (lf 7181492323)) (lf 3244301)) (node (node (lf 11342766215) (lf 9150611973642008690728) (lf 11342766215) (lf 11342766215)) (node (lf 15302557900) (lf 1071978764487606323) (lf 15302557900) (lf 15302557900)) (node (lf 139104396091621) (lf 8707854103567829532742) (lf 139104396091621) (lf 139104396091621)) (lf 3440961))) (node (node (node (lf 43432789794823) (lf 3416479) (lf 43432789794823) (lf 43432789794823)) (node (lf 97318390276241) (lf 1080990369439334496) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232641372183) (lf 1071941381091704846) (lf 52232641372183) (lf 52232641372183)) (lf 2023639)) (node (node (lf 18143888236557) (lf 95667175882798) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 135805524606990) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 8117414153830718210074) (lf 1826911) (lf 1826911)) (lf 140204578693311)) (node (node (lf 35736342732825) (lf 7084360458003596869660) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575611) (lf 999902483382517820) (lf 12953575611) (lf 12953575611)) (node (lf 7449927751) (lf 891809488611885104) (lf 7449927751) (lf 7449927751)) (lf 3227927)) (node (node (lf 101166882300070) (lf 8264979109117012951084) (lf 101166882300070) (lf 101166882300070)) (node (lf 1035945575865442438) (lf 1071933684510212108) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13503584176538181550126) (lf 1071986461069115472) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3342667))) (node (node (node (lf 14161240211) (lf 131951596429336) (lf 14161240211) (lf 14161240211)) (node (lf 1532083) (lf 135799081385996) (lf 1532083) (lf 1532083)) (node (lf 16711950489) (lf 1153018270220419086) (lf 16711950489) (lf 16711950489)) (lf 17114833147)) (node (node (lf 6241361933) (lf 1008911879311720512) (lf 6241361933) (lf 6241361933)) (node (lf 35738222026805) (lf 806241101060374560) (lf 35738222026805) (lf 35738222026805)) (node (lf 122609976598687) (lf 8191345245313766752282) (lf 122609976598687) (lf 122609976598687)) (lf 70926889394241)) (node (node (lf 123705863938201) (lf 9150593952646429409308) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738221944865) (lf 1112510067527876678) (lf 35738221944865) (lf 35738221944865)) (node (lf 6912811049) (lf 8781650074967428808752) (lf 6912811049) (lf 6912811049)) (lf 3178789)) (node (node (lf 4094009357) (lf 9371981913024715604014) (lf 4094009357) (lf 4094009357)) (node (lf 1925339) (lf 8117288045344570212364) (lf 1925339) (lf 1925339)) (lf 141303419347121) (lf 3195229))))) (node (node (node (node (node (lf 155655) (lf 3162463) (lf 155655) (lf 155655)) (node (lf 11879686285) (lf 1080966177230372916) (lf 11879686285) (lf 11879686285)) (node (lf 15906611405) (lf 6936768482219049484300) (lf 15906611405) (lf 15906611405)) (lf 1007699)) (node (node (lf 5704687641) (lf 131951864864796) (lf 5704687641) (lf 5704687641)) (node (lf 499765) (lf 720652914179440652) (lf 499765) (lf 499765)) (node (lf 136354475966616) (lf 1062952873400696846) (lf 136354475966616) (lf 136354475966616)) (lf 17114816731)) (node (node (lf 121506840682651) (lf 117657408553032) (lf 121506840682651) (lf 121506840682651)) (node (lf 33539064504349) (lf 891811143248035872) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161194654) (lf 8781713113267584204826) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358969585)) (node (node (lf 123705863905425) (lf 1135039057962696732) (lf 123705863905425) (lf 123705863905425)) (node (lf 96716463925156082222497824) (lf 1071965570347876403) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1621361843396968488) (lf 891816085681651772) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3326245))) (node (node (node (lf 4765048839) (lf 3195245) (lf 4765048839) (lf 4765048839)) (node (lf 11142112670088899641358) (lf 1144046258828066868) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16040845519) (lf 8117459182130410602508) (lf 16040845519) (lf 16040845519)) (lf 1728691)) (node (node (lf 14429642887) (lf 756690508969213980) (lf 14429642887) (lf 14429642887)) (node (lf 1466519) (lf 999876089398845452) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 1071977664975962126) (lf 14698569883) (lf 14698569883)) (lf 141304224768189)) (node (node (lf 52229017165851) (lf 138554572406908) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187757) (lf 1112492473865175088) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101321437) (lf 891800692518862880) (lf 15101321437) (lf 15101321437)) (lf 3195139)) (node (node (lf 6778429485) (lf 8264916056523206393896) (lf 6778429485) (lf 6778429485)) (node (lf 141300197630113) (lf 140749501890640) (lf 141300197630113) (lf 141300197630113)) (node (lf 2056427) (lf 8781650081564498575420) (lf 2056427) (lf 2056427)) (lf 3391803))) (node (node (node (lf 1155085) (lf 3539315) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430828) (lf 1035951066443415624) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6241820755) (lf 9445732841830971326476) (lf 6241820755) (lf 6241820755)) (lf 16443547861)) (node (node (lf 87421711769747) (lf 783720902826508332) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639513) (lf 108863664209934) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766813) (lf 9445453626350655242266) (lf 139103053766813) (lf 139103053766813)) (lf 9445872510601273245884)) (node (node (lf 122608365592731) (lf 1080950782456741916) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298010295745849426076) (lf 1153019922709741616) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504007331) (lf 8781650066171335786528) (lf 15504007331) (lf 15504007331)) (lf 3211535)) (node (node (lf 15503581351) (lf 1135039058768003112) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 1153051258992459884) (lf 1630279) (lf 1630279)) (node (lf 9298240007368016167116) (lf 9445732873716808532038) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3227975))) (node (node (node (lf 81605370723245044522893318) (lf 3408255) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 132503030800529) (lf 9150621013826612281444) (lf 132503030800529) (lf 132503030800529)) (node (lf 14967038151) (lf 990879885126008846) (lf 14967038151) (lf 14967038151)) (lf 17249018101)) (node (node (lf 6241361947) (lf 1035926880006225972) (lf 6241361947) (lf 6241361947)) (node (lf 12819341499) (lf 1112485875318915098) (lf 12819341499) (lf 12819341499)) (node (lf 69825364451415) (lf 891797393983979546) (lf 69825364451415) (lf 69825364451415)) (lf 9445881518900173848766)) (node (node (lf 10625756967207516225564) (lf 9297969746852769595420) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325087) (lf 1071960077420576828) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 9445624775231123537968) (lf 131407143297191) (lf 131407143297191)) (lf 3162395)) (node (node (lf 128654538801314) (lf 131952938647596) (lf 128654538801314) (lf 128654538801314)) (node (lf 876623) (lf 7305604284502109274124) (lf 876623) (lf 876623)) (node (lf 132507191861423) (lf 9445732885811436437596) (lf 132507191861423) (lf 132507191861423)) (lf 3293521)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 15906218125) (lf 8486367063997741006900) (lf 15906218125) (lf 15906218125)) (node (lf 5436465223) (lf 8191147079233580695564) (lf 5436465223) (lf 5436465223)) (lf 2007267)) (node (node (lf 1243039680132513810) (lf 131952938418187) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 1098981675520925874) (lf 792710508217499660) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8255152219) (lf 990900775847247886) (lf 8255152219) (lf 8255152219)) (lf 2072701)) (node (node (lf 103914654638221) (lf 139647641436232) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977645) (lf 87968916832288) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843297) (lf 8117360113933724549152) (lf 1843297) (lf 1843297)) (lf 141304358904001)) (node (node (lf 8265006124671624773776) (lf 9372080982320913285148) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268019740704) (lf 1153057307581481030) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449976939) (lf 8781541995173441486908) (lf 7449976939) (lf 7449976939)) (lf 3178801))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (node (lf 12819243183) (lf 1080987068354265146) (lf 12819243183) (lf 12819243183)) (node (lf 184723389923400) (lf 9445624755439914237964) (lf 184723389923400) (lf 184723389923400)) (lf 8389566565)) (node (node (lf 1261038684137005078) (lf 864776900026302492) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1368215) (lf 1112518859728715788) (lf 1368215) (lf 1368215)) (node (lf 68725987057755) (lf 1153043558988234766) (lf 68725987057755) (lf 68725987057755)) (lf 141304224719037)) (node (node (lf 52229017165839) (lf 1080949682676662296) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399599773) (lf 1112497971423395888) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101321377) (lf 8781541979780278698016) (lf 15101321377) (lf 15101321377)) (lf 3318163)) (node (node (lf 1315106070263595042) (lf 9297969753449839362088) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 9445602264933595480224) (lf 1062970470351863900) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1639378441399517284) (lf 9445804925813288452156) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3244349))) (node (node (node (lf 1206988891270258698) (lf 3424633) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 106114751783081) (lf 1135033558256894024) (lf 106114751783081) (lf 106114751783081)) (node (lf 1745107) (lf 720660604922314766) (lf 1745107) (lf 1745107)) (lf 991351)) (node (node (lf 837756402579759250) (lf 1008900884195442732) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622837) (lf 7986610190) (lf 16711622837) (lf 16711622837)) (node (lf 139103053652125) (lf 8117360110635189665818) (lf 139103053652125) (lf 139103053652125)) (lf 115457138711704186634616894)) (node (node (lf 999903581619609754) (lf 7084324429206577840156) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4362592303) (lf 891816092325429308) (lf 4362592303) (lf 4362592303)) (node (lf 893029) (lf 7305757426680649449520) (lf 893029) (lf 893029)) (lf 3326223)) (node (node (lf 3288670247) (lf 7084360466799689891884) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 792710503452491788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9298226494919463764140) (lf 999920069864292432) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3457353))) (node (node (node (lf 11879587985) (lf 3211649) (lf 11879587985) (lf 11879587985)) (node (lf 8855301943827363070096) (lf 1144046262183510118) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15101255893) (lf 1153009474127265806) (lf 15101255893) (lf 15101255893)) (lf 8523849851)) (node (node (lf 2214830093) (lf 102264245649466) (lf 2214830093) (lf 2214830093)) (node (lf 16845873339) (lf 98416626106394) (lf 16845873339) (lf 16845873339)) (node (lf 105784551419033653416149022) (lf 8781541976481743814682) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023841377)) (node (node (lf 88521357631633) (lf 1080966175619760156) (lf 88521357631633) (lf 88521357631633)) (node (lf 17114325151) (lf 1153057306910392380) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365720617126) (lf 1071953475720052784) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3293467)) (node (node (lf 1417261) (lf 1080989266438029356) (lf 1417261) (lf 1417261)) (node (lf 876635) (lf 8707556834106585333772) (lf 876635) (lf 876635)) (node (lf 8855513644349823500462) (lf 8781713150650979549278) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 130304812884109) (lf 1008905279020531764) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989319) (lf 7305757406889440149516) (lf 6375989319) (lf 6375989319)) (lf 2023651)) (node (node (lf 5838675991) (lf 123151745351747) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123072213014) (lf 891811141905858572) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255135771) (lf 1153030364848504846) (lf 8255135771) (lf 8255135771)) (lf 70926889492573)) (node (node (lf 846764701413228684) (lf 1117015862554853472) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723839311917) (lf 1112510064977739808) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010329681) (lf 9445525687243228184608) (lf 70925010329681) (lf 70925010329681)) (lf 141303956250817)) (node (node (lf 319523) (lf 1080969474288910366) (lf 319523) (lf 319523)) (node (lf 141300197744801) (lf 135804584968272) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040960235) (lf 1062952873400860732) (lf 16040960235) (lf 16040960235)) (lf 3309873))) (node (node (node (lf 92369178460294) (lf 3285391) (lf 92369178460294) (lf 92369178460294)) (node (lf 16040452263) (lf 1008911876090298432) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1071933684510752780) (lf 6107619411) (lf 6107619411)) (lf 7852433461)) (node (node (lf 1319065) (lf 1134992877669023772) (lf 1319065) (lf 1319065)) (node (lf 1515577) (lf 1112519959240359948) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861204) (lf 6493974574551758274586) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139104664527069)) (node (node (lf 52228882915343) (lf 864774696171208728) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557073053) (lf 135801497845808) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345474209) (lf 1062937480238071840) (lf 141302345474209) (lf 141302345474209)) (lf 3383707)) (node (node (lf 6912598055) (lf 1080987067146305576) (lf 6912598055) (lf 6912598055)) (node (lf 680003) (lf 1112519964609069148) (lf 680003) (lf 680003)) (node (lf 1639378441399468076) (lf 1071965570347958342) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3350935))) (node (node (node (lf 112161729937549) (lf 3219847) (lf 112161729937549) (lf 112161729937549)) (node (lf 132504104607919) (lf 1080987070099095636) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443482325) (lf 990876586591076366) (lf 16443482325) (lf 16443482325)) (lf 2040055)) (node (node (lf 981886983952621714) (lf 1135001673762045996) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416524441) (lf 122057803939854) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811278492) (lf 9445525683944693301274) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304358887615)) (node (node (lf 35736342749209) (lf 1080958479038251036) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341883) (lf 135802303152188) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 8707709976285125509168) (lf 1892455) (lf 1892455)) (lf 3277077)) (node (node (lf 3825606697) (lf 9297969755648862617644) (lf 3825606697) (lf 3825606697)) (node (lf 117661570228358) (lf 990868890009583628) (lf 117661570228358) (lf 117661570228358)) (node (lf 13503584176538450182222) (lf 1062971565098647632) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3195211))) (node (node (node (lf 221203) (lf 123154966773827) (lf 221203) (lf 221203)) (node (lf 417827) (lf 135799081689100) (lf 417827) (lf 417827)) (node (lf 16711950549) (lf 990888681219162126) (lf 16711950549) (lf 16711950549)) (lf 8523833435)) (node (node (lf 51129505521677) (lf 131953878761530) (lf 51129505521677) (lf 51129505521677)) (node (lf 16845856923) (lf 1112510064575086618) (lf 16845856923) (lf 16845856923)) (node (lf 140202833862863) (lf 1062934181703188506) (lf 140202833862863) (lf 140202833862863)) (lf 70927023611969)) (node (node (lf 123708011454623) (lf 9298023790048298139676) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356162593) (lf 135802974240838) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040425) (lf 8781641067768174051376) (lf 6913040425) (lf 6913040425)) (lf 3244321)) (node (node (lf 33538393350157) (lf 1135039059036438572) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925325) (lf 6936696424625011425292) (lf 1925325) (lf 1925325)) (lf 141303419363565) (lf 3490135)))) (node (node (node (node (lf 1543626759) (lf 3391851) (lf 1543626759) (lf 1543626759)) (node (lf 34637904994319) (lf 9298167918430513791028) (lf 34637904994319) (lf 34637904994319)) (node (lf 6375989263) (lf 8707709956493916209164) (lf 6375989263) (lf 6375989263)) (lf 2056403)) (node (node (lf 10671546515) (lf 139654083887171) (lf 10671546515) (lf 10671546515)) (node (lf 1515671) (lf 990868890009886732) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 130849266335758) (lf 14832853147) (lf 14832853147)) (lf 68726792364093)) (node (node (lf 990895282651873420) (lf 1135032460087623780) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 95507501207548606221221916) (lf 1071955128343183392) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332555735073) (lf 8191201133424225517600) (lf 53332555735073) (lf 53332555735073)) (lf 9482770506746634698944)) (node (node (lf 3020234787) (lf 9371981904228622581790) (lf 3020234787) (lf 3020234787)) (node (lf 141300197728417) (lf 135805524607056) (lf 141300197728417) (lf 141300197728417)) (node (lf 16040943843) (lf 8707854098070271393852) (lf 16040943843) (lf 16040943843)) (lf 3424567))) (node (node (node (lf 11275534480) (lf 3391859) (lf 11275534480) (lf 11275534480)) (node (lf 35737416622125) (lf 1080990367291850816) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 8781641047976964751372) (lf 14295916691) (lf 14295916691)) (lf 16712114357)) (node (node (lf 85231410240267290920763402) (lf 86871082860574) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543145) (lf 135800021008398) (lf 4362543145) (lf 4362543145)) (node (lf 12839492372788973043740) (lf 8117288053041151606810) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445872513900345131196)) (node (node (lf 105014166282395) (lf 1080990364607496216) (lf 105014166282395) (lf 105014166282395)) (node (lf 7084401006900703232156) (lf 1062947930162167856) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504023779) (lf 8707854082677108604960) (lf 15504023779) (lf 15504023779)) (lf 3260685)) (node (node (lf 15503532199) (lf 1080990365681238056) (lf 15503532199) (lf 15503532199)) (node (lf 1736908) (lf 1112519964743286878) (lf 1736908) (lf 1736908)) (node (lf 132507057823917) (lf 8781641079862801956934) (lf 132507057823917) (lf 132507057823917)) (lf 3522881))) (node (node (node (lf 43433863667727) (lf 3441021) (lf 43433863667727) (lf 43433863667727)) (node (lf 132503030833321) (lf 1117024664016584800) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104422856248672278) (lf 792721498568917006) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2039929)) (node (node (lf 33537319477275) (lf 837768496401563700) (lf 33537319477275) (lf 33537319477275)) (node (lf 11584834534455804051482) (lf 130849266098190) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 69825498701915) (lf 8191201130125690634266) (lf 69825498701915) (lf 69825498701915)) (lf 140203773386943)) (node (node (lf 53330676293661) (lf 810733699665920028) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575599) (lf 1112511166368432188) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 8117459201921619902512) (lf 6912794663) (lf 6912794663)) (lf 3375385)) (node (node (lf 11745468579) (lf 9297996777246626889772) (lf 11745468579) (lf 11745468579)) (node (lf 5436416071) (lf 1152998479010840588) (lf 5436416071) (lf 5436416071)) (node (lf 140203907735783) (lf 1153051255569743952) (lf 140203907735783) (lf 140203907735783)) (lf 3178833))) (node (node (node (lf 945853788618670227) (lf 1143997876692082712) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1466531) (lf 693631311851765772) (lf 1466531) (lf 1466531)) (node (lf 123159665344664) (lf 891816085010481166) (lf 123159665344664) (lf 123159665344664)) (lf 16980599019)) (node (node (lf 6241624093) (lf 131954281414720) (lf 6241624093) (lf 6241624093)) (node (lf 35738222026797) (lf 846764694902824992) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699579551) (lf 8707854079378573721626) (lf 140202699579551) (lf 140202699579551)) (lf 70926620958785)) (node (node (lf 106113677893777) (lf 9298167905236374257692) (lf 106113677893777) (lf 106113677893777)) (node (lf 70922862567473) (lf 999907980940656710) (lf 70922862567473) (lf 70922862567473)) (node (lf 8121000009) (lf 9445732861622180626480) (lf 8121000009) (lf 8121000009)) (lf 3195173)) (node (node (lf 7315365933) (lf 1144046258425413678) (lf 7315365933) (lf 7315365933)) (node (lf 128657491869900) (lf 8191075021639542636556) (lf 128657491869900) (lf 128657491869900)) (lf 140753663541484) (lf 3244381))))) (node (node (node (node (node (lf 286727) (lf 3211615) (lf 286727) (lf 286727)) (node (lf 15906250925) (lf 9297996781644673400884) (lf 15906250925) (lf 15906250925)) (node (lf 14832738445) (lf 7305703363693911605260) (lf 14832738445) (lf 14832738445)) (lf 679987)) (node (node (lf 1243022086335823890) (lf 1144000075715338268) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 958517) (lf 1112477078286237708) (lf 958517) (lf 958517)) (node (lf 1794139) (lf 1071960072789655566) (lf 1794139) (lf 1794139)) (lf 17114816699)) (node (node (lf 103914386186381) (lf 123154966773832) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 1112497970349654048) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161129118) (lf 6936768493214165762080) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358969569)) (node (node (lf 123708011454609) (lf 1144046257217454108) (lf 123708011454609) (lf 123708011454609)) (node (lf 96718788228421268288241712) (lf 1071965574978715718) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1621351947657871400) (lf 8117459208518689669180) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3408175))) (node (node (node (lf 1237127) (lf 3244397) (lf 1237127) (lf 1237127)) (node (lf 11142328850567662002214) (lf 8265006138411358617658) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 130856783569094) (lf 8191246158425383026700) (lf 130856783569094) (lf 130856783569094)) (lf 9224480056518695862450)) (node (node (lf 1253401) (lf 774704907478728732) (lf 1253401) (lf 1253401)) (node (lf 1564839) (lf 999897532962947084) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 1153042459476590606) (lf 16846119067) (lf 16846119067)) (lf 139105067180253)) (node (node (lf 18144022421519) (lf 139654084034686) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187741) (lf 891809487940640816) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345490653) (lf 8117459193125526880288) (lf 141302345490653) (lf 141302345490653)) (lf 3227907)) (node (node (lf 1315079681447624738) (lf 8486276985408123666472) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 7121298999747529801888) (lf 140754065293392) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1941613) (lf 9445732868219250393148) (lf 1941613) (lf 1941613)) (lf 3440955))) (node (node (node (lf 147336437276682) (lf 3252619) (lf 147336437276682) (lf 147336437276682)) (node (lf 1369129474381430824) (lf 131956428505160) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 7852499029) (lf 8781713105571002810380) (lf 7852499029) (lf 7852499029)) (lf 16443547829)) (node (node (lf 102815008792731) (lf 810742500590780460) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 135802974158862) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928797) (lf 6936768489915630878746) (lf 123709890928797) (lf 123709890928797)) (lf 2089087)) (node (node (lf 855771900802187414) (lf 6346436651858344083484) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9298023808193998979228) (lf 1153018270221000752) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1053968771944571042) (lf 9445732852826087604256) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3244303)) (node (node (lf 15503515783) (lf 1144046258022760488) (lf 15503515783) (lf 15503515783)) (node (lf 56630687899719) (lf 1153052355081388083) (lf 56630687899719) (lf 56630687899719)) (node (lf 9298240007368016167084) (lf 8781713137456840015942) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3293511))) (node (node (node (lf 10805715085) (lf 3441023) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320616) (lf 1117024664285020260) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967038103) (lf 999887084514967566) (lf 14967038103) (lf 14967038103)) (lf 17249018041)) (node (node (lf 33537051025421) (lf 131953476108340) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559963) (lf 891797393312735258) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451359) (lf 8117459189826991996954) (lf 69825364451359) (lf 69825364451359)) (lf 9408965512754617893054)) (node (node (lf 10625756967207516225560) (lf 9371756723147742019612) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325179) (lf 1153024867290284083) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720846534) (lf 990888681219424304) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3195163)) (node (node (lf 128655344124076) (lf 1080980470344876076) (lf 128655344124076) (lf 128655344124076)) (node (lf 647179) (lf 693631313797922828) (lf 647179) (lf 647179)) (node (lf 140203773452463) (lf 8781713149551467921500) (lf 140203773452463) (lf 140203773452463)) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 103915728511117) (lf 1080969475765305396) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 8707655913298387664908) (lf 6376005711) (lf 6376005711)) (lf 2007251)) (node (node (lf 1243039680132513816) (lf 131952938606636) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 134152768102578) (lf 1112485874379390988) (lf 134152768102578) (lf 134152768102578)) (node (lf 6241869851) (lf 999907975236206606) (lf 6241869851) (lf 6241869851)) (lf 70926889607277)) (node (node (lf 121506840682637) (lf 131955623592020) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977629) (lf 135800424103968) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690051153) (lf 8191147090228696973344) (lf 53332690051153) (lf 53332690051153)) (lf 141304224751857)) (node (node (lf 8265006124671624741008) (lf 6641602572536254922782) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691421857) (lf 120958292295760) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315742819) (lf 9445624781828193304636) (lf 7315742819) (lf 7315742819)) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 16040468655) (lf 9298167921729048674362) (lf 16040468655) (lf 16040468655)) (node (lf 184724396580942) (lf 990868890010124300) (lf 184724396580942) (lf 184724396580942)) (lf 8389566549)) (node (node (lf 10805780631) (lf 1008892088102420508) (lf 10805780631) (lf 10805780631)) (node (lf 2023591) (lf 1071933684510515212) (lf 2023591) (lf 2023591)) (node (lf 68725718605909) (lf 1071986461069115406) (lf 68725718605909) (lf 68725718605909)) (lf 141304224653533)) (node (node (lf 52231030448159) (lf 1080956279746527256) (lf 52231030448159) (lf 52231030448159)) (node (lf 139100906021037) (lf 96762392371248) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345490593) (lf 9445624766435030515744) (lf 141302345490593) (lf 141302345490593)) (lf 3326211)) (node (node (lf 1315106070263595048) (lf 1080969474959999016) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 9445602264933327044768) (lf 1112518865097424988) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1639370194860933164) (lf 990900775847329862) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3277117))) (node (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524493969) (lf 136355548954696) (lf 97318524493969) (lf 97318524493969)) (node (lf 1810645) (lf 792718200033984526) (lf 1810645) (lf 1810645)) (lf 1040503)) (node (node (lf 981871590655615122) (lf 1026915282704957484) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526441) (lf 16576544782) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811344076) (lf 8191147086930162090010) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304358985967)) (node (node (lf 999903581619609750) (lf 774704902646890524) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4362592287) (lf 103359462211635) (lf 4362592287) (lf 4362592287)) (node (lf 15906676963) (lf 846773492338098224) (lf 15906676963) (lf 15906676963)) (lf 3178773)) (node (node (lf 3825606697) (lf 8264952087519248678956) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 846753699786244108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9298240007367613317292) (lf 1062970465587003472) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3490121))) (node (node (node (lf 96767761850508) (lf 3277185) (lf 96767761850508) (lf 96767761850508)) (node (lf 1466419) (lf 1135043461646352504) (lf 1466419) (lf 1466419)) (node (lf 16711868629) (lf 846773490995822606) (lf 16711868629) (lf 16711868629)) (lf 8389615723)) (node (node (lf 4093911069) (lf 1008908580776837178) (lf 4093911069) (lf 4093911069)) (node (lf 138001394393243) (lf 84670381948954) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664121374) (lf 9445624763136495632410) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023841345)) (node (node (lf 106113677910173) (lf 9297996768450533867548) (lf 106113677910173) (lf 106113677910173)) (node (lf 9371810785588751483038) (lf 108857020432435) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870067985174806694) (lf 1153018270220681264) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326235)) (node (node (lf 4094042157) (lf 1080990365949673516) (lf 4094042157) (lf 4094042157)) (node (lf 12175328519692063621130) (lf 8781343810401557757964) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9372026984762365821102) (lf 9445795937305731367006) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (node (lf 1062952877965025420) (lf 131953475518516) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449731143) (lf 846753701128798220) (lf 7449731143) (lf 7449731143)) (lf 2023635)) (node (node (lf 5838725143) (lf 131956428505155) (lf 5838725143) (lf 5838725143)) (node (lf 1515699) (lf 1112497969007476748) (lf 1515699) (lf 1515699)) (node (lf 14967087323) (lf 120952453726222) (lf 14967087323) (lf 14967087323)) (lf 70926889492541)) (node (node (lf 990879889489084556) (lf 1135030261064368224) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 33538661785629) (lf 999887084515123232) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332689952801) (lf 7305757417884556427296) (lf 53332689952801) (lf 53332689952801)) (lf 9482770506747171700960)) (node (node (lf 811043) (lf 131951999123486) (lf 811043) (lf 811043)) (node (lf 106115557171377) (lf 129749620490291) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906726115) (lf 1071960072789819452) (lf 15906726115) (lf 15906726115)) (lf 3326257))) (node (node (node (lf 10201727110) (lf 3309935) (lf 10201727110) (lf 10201727110)) (node (lf 16040583343) (lf 1080981571198697536) (lf 16040583343) (lf 16040583343)) (node (lf 102157552558725185994768402) (lf 1152998479011381260) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980582645)) (node (node (lf 1515673) (lf 1144000076923781148) (lf 1515673) (lf 1515673)) (node (lf 4362543157) (lf 1153019920293822476) (lf 4362543157) (lf 4362543157)) (node (lf 12839366271999406669852) (lf 6936696432321592819738) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 139104664527037)) (node (node (lf 52228882882575) (lf 131951596470296) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472861) (lf 990890336124108848) (lf 139101174472861) (lf 139101174472861)) (node (lf 17248821409) (lf 1071944679627030560) (lf 17248821409) (lf 17248821409)) (lf 3178765)) (node (node (lf 11342766243) (lf 8486529186987256873000) (lf 11342766243) (lf 11342766243)) (node (lf 811075) (lf 1062971569863491678) (lf 811075) (lf 811075)) (node (lf 132507057873125) (lf 1153030364848586822) (lf 132507057873125) (lf 132507057873125)) (lf 3375425))) (node (node (node (lf 112161730035853) (lf 3375485) (lf 112161730035853) (lf 112161730035853)) (node (lf 132503030849681) (lf 1144046260975550548) (lf 132503030849681) (lf 132503030849681)) (node (lf 1761367) (lf 999883785980035086) (lf 1761367) (lf 1761367)) (lf 2089207)) (node (node (lf 1286173) (lf 1144008873016803372) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 135804584968206) (lf 16711622825) (lf 16711622825)) (node (lf 9298154428528259072156) (lf 7305757414586021543962) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304358756543)) (node (node (lf 53328528793625) (lf 9297933718055750565916) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228243487) (lf 990895278289027123) (lf 4228243487) (lf 4228243487)) (node (lf 7449927779) (lf 8781496952580097933360) (lf 7449927779) (lf 7449927779)) (lf 3293461)) (node (node (lf 11879653543) (lf 9371756731943835041836) (lf 11879653543) (lf 11879653543)) (node (lf 126457663250566) (lf 999876089398542348) (lf 126457663250566) (lf 126457663250566)) (node (lf 13503516619794991923246) (lf 1071978764487606352) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3260747))) (node (node (node (lf 679955) (lf 16107307019) (lf 679955) (lf 679955)) (node (lf 417811) (lf 98418102820912) (lf 417811) (lf 417811)) (node (lf 15101239449) (lf 999895880608120846) (lf 15101239449) (lf 15101239449)) (lf 8523833403)) (node (node (lf 51131384602653) (lf 1135009370343440442) (lf 51131384602653) (lf 51131384602653)) (node (lf 9224227824150620029082) (lf 1062947928685772826) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025097375) (lf 1071941381092147226) (lf 123710025097375) (lf 123710025097375)) (lf 70926889590881)) (node (node (lf 88521223381137) (lf 131951864905756) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738222010417) (lf 990900775847247923) (lf 35738222010417) (lf 35738222010417)) (node (lf 8121016393) (lf 9445723854422925869104) (lf 8121016393) (lf 8121016393)) (lf 3277089)) (node (node (lf 59927477755949) (lf 1144046258291195948) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794255) (lf 7305631306099873546252) (lf 1794255) (lf 1794255)) (lf 132507192107185) (lf 3539287)))) (node (node (node (node (lf 2617368583) (lf 3441003) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060943) (lf 1080989266974900276) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731087) (lf 8781496932788888633356) (lf 7449731087) (lf 7449731087)) (lf 2056371)) (node (node (lf 14429642899) (lf 83572547977240) (lf 14429642899) (lf 14429642899)) (node (lf 2023609) (lf 990890333708189708) (lf 2023609) (lf 2023609)) (node (lf 14967070931) (lf 140746078945294) (lf 14967070931) (lf 14967070931)) (lf 114852675792889672658419772)) (node (node (lf 990895282853224588) (lf 1144039659342381156) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 95509714830349899919622172) (lf 846773490995847216) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010313249) (lf 8707709967489032486944) (lf 70925010313249) (lf 70925010313249)) (lf 9482770504547611443392)) (node (node (lf 3557105699) (lf 1117024659587399710) (lf 3557105699) (lf 3557105699)) (node (lf 106115288670369) (lf 130849266335795) (lf 106115288670369) (lf 106115288670369)) (node (lf 16846282987) (lf 8781641074365243818044) (lf 16846282987) (lf 16846282987)) (lf 3506487))) (node (node (node (lf 106507) (lf 3424627) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 1117024661869101120) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 9445723834631716569100) (lf 14430134419) (lf 14430134419)) (lf 16980549861)) (node (node (lf 85232590831888008332066826) (lf 1008893187614048286) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543129) (lf 98417028366350) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441811996) (lf 8191075029336124031002) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445872513900345000124)) (node (node (lf 122606352326811) (lf 1144046256949018648) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401697964) (lf 1071953475719815216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772459235) (lf 8781641058972081029152) (lf 15772459235) (lf 15772459235)) (lf 3293453)) (node (node (lf 11745419427) (lf 9150620980841263448104) (lf 11745419427) (lf 11745419427)) (node (lf 1867980) (lf 1071986461069115443) (lf 1867980) (lf 1867980)) (node (lf 139104127590605) (lf 9445723866517553774662) (lf 139104127590605) (lf 139104127590605)) (lf 3547567))) (node (node (node (lf 9961593097067773902854) (lf 3539325) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 106114751766673) (lf 1135039062526099552) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104419007622332438) (lf 846764694902669326) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8121131065)) (node (node (lf 51129505521691) (lf 864790094165835828) (lf 51129505521691) (lf 51129505521691)) (node (lf 11585104751533025091634) (lf 806232304564568090) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332690034719) (lf 8707709964190497603610) (lf 53332690034719) (lf 53332690034719)) (lf 9445881521099734106334)) (node (node (lf 53330676293657) (lf 8264952078723155656732) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575583) (lf 1062952878165819452) (lf 12953575583) (lf 12953575583)) (node (lf 61029808365639) (lf 8191246178216592326704) (lf 61029808365639) (lf 61029808365639)) (lf 3424537)) (node (node (lf 12550791341) (lf 8265006130714777223212) (lf 12550791341) (lf 12550791341)) (node (lf 180325276262470) (lf 5903651734897633214476) (lf 180325276262470) (lf 180325276262470)) (node (lf 132507192058031) (lf 1153052355081388112) (lf 132507192058031) (lf 132507192058031)) (lf 3211601))) (node (node (node (lf 3556974611) (lf 711654507528044572) (lf 3556974611) (lf 3556974611)) (node (lf 1466515) (lf 806229005090111500) (lf 1466515) (lf 1466515)) (node (lf 1117015867253227672) (lf 103359462211598) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980599003)) (node (node (lf 51131384569869) (lf 1116998270368809024) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026781) (lf 846775146974248992) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202699514015) (lf 8781641055673546145818) (lf 140202699514015) (lf 140202699514015)) (lf 14167680482238421467232)) (node (node (lf 123705863938193) (lf 9371954881531346681884) (lf 123705863938193) (lf 123705863938193)) (node (lf 70922862567457) (lf 1112511167039520838) (lf 70922862567457) (lf 70922862567457)) (node (lf 6778593321) (lf 8781713125362212110384) (lf 6778593321) (lf 6778593321)) (lf 3227941)) (node (node (lf 7315234829) (lf 7084387492795500675124) (lf 7315234829) (lf 7315234829)) (node (lf 1810637) (lf 8707583855704349605900) (lf 1810637) (lf 1810637)) (lf 132507124990128) (lf 3277149))))) (node (node (node (node (node (lf 548871) (lf 3277151) (lf 548871) (lf 548871)) (node (lf 12684992653) (lf 864790089333997620) (lf 12684992653) (lf 12684992653)) (node (lf 15906480269) (lf 792710505600253964) (lf 15906480269) (lf 15906480269)) (lf 111830139851395718072385586)) (node (node (lf 1243039678521868306) (lf 131951999082526) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 103366442524850) (lf 792710503654096908) (lf 103366442524850) (lf 103366442524850)) (node (lf 6376104027) (lf 1153024867290284046) (lf 6376104027) (lf 6376104027)) (lf 16846119099)) (node (node (lf 121506572230797) (lf 126453501706312) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064438813) (lf 87966299349024) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918370892693662) (lf 7305703374689027883040) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358969537)) (node (node (lf 7084274890716363292816) (lf 9298275991627431346204) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 96718788228421268288241696) (lf 1112519963132674118) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1621361843262521384) (lf 8191246184813662093372) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3440943))) (node (node (node (lf 1368199) (lf 3260781) (lf 1368199) (lf 1368199)) (node (lf 11142328850567594819598) (lf 1080969476167958586) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1513262256791076936) (lf 8707754992490189996044) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8389599349)) (node (node (lf 2214797335) (lf 810733704497758236) (lf 2214797335) (lf 2214797335)) (node (lf 1564823) (lf 1112511163147206668) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 1062971565098647566) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067180221)) (node (node (lf 52229017165847) (lf 1135043455203901560) (lf 52229017165847) (lf 52229017165847)) (node (lf 139101174472891) (lf 891811144321777712) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025212065) (lf 8191246169420499304480) (lf 123710025212065) (lf 123710025212065)) (lf 3260675)) (node (node (lf 1315106069726691362) (lf 1080958479843557416) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 9445602264933595545776) (lf 999920069864292403) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 68726792478821) (lf 8781713131959281877052) (lf 68726792478821) (lf 68726792478821)) (lf 3522875))) (node (node (node (lf 147337511018506) (lf 3375481) (lf 147337511018506) (lf 147337511018506)) (node (lf 1369129474381414440) (lf 131956696973384) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1531287651155091538) (lf 9445795892225754628108) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16443416757)) (node (node (lf 120409073885339) (lf 864785696119324716) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622761) (lf 5369126926) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218653) (lf 7305703371390492999706) (lf 139103322218653) (lf 139103322218653)) (lf 70927023726687)) (node (node (lf 999887088878043286) (lf 6641602571436743295004) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1564735) (lf 1153057306105086000) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 8781713116566119088160) (lf 1876069) (lf 1876069)) (lf 3260687)) (node (node (lf 8486285992611741450374) (lf 6641611587432091074604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56629748359175) (lf 693631310173945868) (lf 56629748359175) (lf 56629748359175)) (node (lf 8855504637150434525356) (lf 9445795924111591833670) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3342663))) (node (node (node (lf 11879456909) (lf 3473791) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 1135039062794535012) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430036119) (lf 1062937480237678606) (lf 14430036119) (lf 14430036119)) (lf 1153058410315284664)) (node (node (lf 51129237069837) (lf 1135006071808557108) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001528627387) (lf 891811142845382682) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825364418591) (lf 8191246166121964421146) (lf 69825364418591) (lf 69825364418591)) (lf 2105473)) (node (node (lf 10625756967207516209176) (lf 7084387479601361141788) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819226783) (lf 1153024870713393212) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846502) (lf 999895880608383024) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244315)) (node (node (lf 128655344107682) (lf 1080981569856520236) (lf 128655344107682) (lf 128655344107682)) (node (lf 745539) (lf 8117261023746805940236) (lf 745539) (lf 745539)) (node (lf 9372026984762366017742) (lf 9445795936206219739228) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3342675)))) (node (node (node (node (lf 9518817198302440800262) (lf 3440993) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 130304812916909) (lf 9298023803242437673012) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449747535) (lf 8781442889593360089100) (lf 7449747535) (lf 7449747535)) (lf 2007219)) (node (node (lf 1237015) (lf 1144008871808360492) (lf 1237015) (lf 1237015)) (node (lf 134153036538034) (lf 846775145632071692) (lf 134153036538034) (lf 134153036538034)) (node (lf 6376087579) (lf 1062958370958917646) (lf 6376087579) (lf 6376087579)) (lf 68727732019293)) (node (node (lf 121508719763613) (lf 1026943870007279712) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311925) (lf 990879885126164512) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329693) (lf 8707655924293503942688) (lf 70925010329693) (lf 70925010329693)) (lf 141304224751809)) (node (node (lf 8265006124671490523280) (lf 1080958479172468766) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115691323553) (lf 135804450734160) (lf 106115691323553) (lf 106115691323553)) (node (lf 8255283307) (lf 990895278289190972) (lf 8255283307) (lf 8255283307)) (lf 3244337))) (node (node (node (lf 10268844167) (lf 3211631) (lf 10268844167) (lf 10268844167)) (node (lf 131403519221927) (lf 1135039059975962682) (lf 131403519221927) (lf 131403519221927)) (node (lf 184724396580936) (lf 999876089399083020) (lf 184724396580936) (lf 184724396580936)) (lf 8389566517)) (node (node (lf 1253527) (lf 131951865495580) (lf 1253527) (lf 1253527)) (node (lf 2023575) (lf 1071955127001006092) (lf 2023575) (lf 2023575)) (node (lf 68725987057749) (lf 1153051255569743886) (lf 68725987057749) (lf 68725987057749)) (lf 141304224653501)) (node (node (lf 17044242358287) (lf 1080958478769815576) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021021) (lf 98418102501424) (lf 139100906021021) (lf 139100906021021)) (node (lf 17248821469) (lf 990879885126402080) (lf 17248821469) (lf 17248821469)) (lf 3514795)) (node (node (lf 6912548903) (lf 131952670212136) (lf 6912548903) (lf 6912548903)) (node (lf 9445602263833815416992) (lf 1071977664975962163) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1639378441399517228) (lf 999907975236288582) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3309885))) (node (node (node (lf 94568470151309) (lf 3506553) (lf 94568470151309) (lf 94568470151309)) (node (lf 132503030849705) (lf 139654083887176) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443482325) (lf 891797393312530446) (lf 16443482325) (lf 16443482325)) (lf 974951)) (node (node (lf 981886983952629915) (lf 131952939237420) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526425) (lf 120958292295694) (lf 12953526425) (lf 12953526425)) (node (lf 8265136760400524181660) (lf 8707655920994969059354) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358985951)) (node (node (lf 999903581552459926) (lf 8264916049926136627228) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523358271) (lf 103366106153020) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 8117414165925346115632) (lf 16443613413) (lf 16443613413)) (lf 3195157)) (node (node (lf 401449) (lf 8486313016404165951532) (lf 401449) (lf 401449)) (node (lf 98531217821735768159698950) (lf 891789696731037708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 1071977664975962192) (lf 1957999) (lf 1957999)) (lf 3539273))) (node (node (node (lf 1204243) (lf 3309953) (lf 1204243) (lf 1204243)) (node (lf 434227) (lf 1144050660901109880) (lf 434227) (lf 434227)) (node (lf 14430150809) (lf 891809487940616206) (lf 14430150809) (lf 14430150809)) (lf 8389615675)) (node (node (lf 6241394717) (lf 1026922979286351930) (lf 6241394717) (lf 6241394717)) (node (lf 12819325083) (lf 135800021450778) (lf 12819325083) (lf 12819325083)) (node (lf 105785658223678075989245982) (lf 990876586591518746) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 70927023808609)) (node (node (lf 106113677910161) (lf 8265006121918684200988) (lf 106113677910161) (lf 106113677910161)) (node (lf 1581121) (lf 108863664291910) (lf 1581121) (lf 1581121)) (node (lf 8121016421) (lf 8191345257408394657840) (lf 8121016421) (lf 8121016421)) (lf 3178785)) (node (node (lf 3288702989) (lf 9150620983040286703660) (lf 3288702989) (lf 3288702989)) (node (lf 1695949) (lf 9445426597056309575692) (lf 1695949) (lf 1695949)) (node (lf 9372026984762097385646) (lf 9445804944504986124382) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3424599)))) (node (node (node (node (lf 10872832134) (lf 3228009) (lf 10872832134) (lf 10872832134)) (node (lf 1433647) (lf 1144013269854912564) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 8117414146134136815628) (lf 5302181903) (lf 5302181903)) (lf 2023603)) (node (node (lf 84023517438318590189256710) (lf 136355548954691) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564857) (lf 98415686582284) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 122052099571726) (lf 14832853203) (lf 14832853203)) (lf 70926889361469)) (node (node (lf 990895282853224602) (lf 1144037460319125600) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570810925) (lf 1062947929088426016) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010329633) (lf 846764696245076000) (lf 70925010329633) (lf 70925010329633)) (lf 9482770506747171700928)) (node (node (lf 1368227) (lf 1080987066475216926) (lf 1368227) (lf 1368227)) (node (lf 106115557105825) (lf 129754385449040) (lf 106115557105825) (lf 106115557105825)) (node (lf 16846266603) (lf 1153024867290447932) (lf 16846266603) (lf 16846266603)) (lf 3359031))) (node (node (node (lf 11275468934) (lf 3482023) (lf 11275468934) (lf 11275468934)) (node (lf 1071961176731410598) (lf 1080987068756918336) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430150867) (lf 8191345237617185357836) (lf 14430150867) (lf 14430150867)) (lf 16712114405)) (node (node (lf 1269787) (lf 783713206245113886) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 1153057303689166860) (lf 3825639449) (lf 3825639449)) (node (lf 105181121531399715726983196) (lf 7305631313796454940698) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 139104127525053)) (node (node (lf 52231030431759) (lf 1134990677303164952) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100905971885) (lf 1112510066051481648) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153045214564941984) (lf 1153009474127659040) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195149)) (node (node (lf 11745435815) (lf 1080989266169593896) (lf 11745435815) (lf 11745435815)) (node (lf 15369674957) (lf 1112518865231642718) (lf 15369674957) (lf 15369674957)) (node (lf 139104127639781) (lf 8191345269503022563398) (lf 139104127639781) (lf 139104127639781)) (lf 3408193))) (node (node (node (lf 25840603750407) (lf 3391869) (lf 25840603750407) (lf 25840603750407)) (node (lf 106114751766697) (lf 1144046261109768278) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232641470535) (lf 1062934181702746126) (lf 52232641470535) (lf 52232641470535)) (lf 2023655)) (node (node (lf 2214830107) (lf 864786795630952494) (lf 2214830107) (lf 2214830107)) (node (lf 16711622809) (lf 129754385448974) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976408625308) (lf 846761397710192666) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 140204578824415)) (node (node (lf 53330676293663) (lf 6862999529118679597084) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341871) (lf 990895284127760444) (lf 8523341871) (lf 8523341871)) (node (lf 6913024071) (lf 9445579739234849751088) (lf 6913024071) (lf 6913024071)) (lf 3326229)) (node (node (lf 12416589993) (lf 7084387488397454164012) (lf 12416589993) (lf 12416589993)) (node (lf 126458200121478) (lf 1062926485121253388) (lf 126458200121478) (lf 126458200121478)) (node (lf 13503584176538449985582) (lf 1153043558988234832) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3293515))) (node (node (node (lf 10403111059) (lf 16107307075) (lf 10403111059) (lf 10403111059)) (node (lf 1482931) (lf 98415686041612) (lf 1482931) (lf 1482931)) (node (lf 16711852185) (lf 1062946276330831886) (lf 16711852185) (lf 16711852185)) (lf 8255266875)) (node (node (lf 4093878285) (lf 105562780532800) (lf 4093878285) (lf 4093878285)) (node (lf 1548349) (lf 1071941381091909658) (lf 1548349) (lf 1548349)) (node (lf 122610245099679) (lf 1153006175592775706) (lf 122610245099679) (lf 122610245099679)) (lf 70926889590849)) (node (node (lf 106113677893785) (lf 1080987066340999196) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222010401) (lf 990900781685899334) (lf 35738222010401) (lf 35738222010401)) (node (lf 8121016361) (lf 8707863098672456384560) (lf 8121016361) (lf 8121016361)) (lf 3326241)) (node (node (lf 59926672416781) (lf 1080969475362652206) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925327) (lf 720652911562194956) (lf 1925327) (lf 1925327)) (lf 141303419363505) (lf 3178845)))) (node (node (node (node (lf 4764852231) (lf 3539307) (lf 4764852231) (lf 4764852231)) (node (lf 61026049777679) (lf 1080990366486544436) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966972615) (lf 9445579719443640451084) (lf 14966972615) (lf 14966972615)) (lf 1859795)) (node (node (lf 10671546503) (lf 131951597060120) (lf 10671546503) (lf 10671546503)) (node (lf 1564851) (lf 990868891822161932) (lf 1564851) (lf 1564851)) (node (lf 16846151899) (lf 999920069864292366) (lf 16846151899) (lf 16846151899)) (lf 114852675792889672658288700)) (node (node (lf 1302559) (lf 131956831551590) (lf 1302559) (lf 1302559)) (node (lf 95509714816837451367415836) (lf 846775148047990832) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010214945) (lf 8781496943784004911136) (lf 70925010214945) (lf 70925010214945)) (lf 9482761497348356702400)) (node (node (lf 3557138473) (lf 1144046257351671838) (lf 3557138473) (lf 3557138473)) (node (lf 141300197695665) (lf 130853897093200) (lf 141300197695665) (lf 141300197695665)) (node (lf 1958123) (lf 9445723861019995635772) (lf 1958123) (lf 1958123)) (lf 3522871))) (node (node (node (lf 122891) (lf 3473779) (lf 122891) (lf 122891)) (node (lf 11215908654132681343016) (lf 1135039060378615872) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 981902380739747986) (lf 8707863078881247084556) (lf 981902380739747986) (lf 981902380739747986)) (lf 16980549845)) (node (node (lf 85232590957989897477251082) (lf 131951999713310) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120705081) (lf 98418102239246) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766869) (lf 8707583863400931000346) (lf 139103053766869) (lf 139103053766869)) (lf 9445872513899808129212)) (node (node (lf 122606352326807) (lf 6641539521041959993372) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808194401697948) (lf 1071955129416925232) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789603) (lf 9445723845626832846880) (lf 15369789603) (lf 15369789603)) (lf 3326221)) (node (node (lf 15503515811) (lf 9371981909726180720680) (lf 15503515811) (lf 15503515811)) (node (lf 1867988) (lf 1071986465699643500) (lf 1867988) (lf 1867988)) (node (lf 139104127590573) (lf 8707863110767084290118) (lf 139104127590573) (lf 139104127590573)) (lf 3162439))) (node (node (node (lf 9961593105863866925062) (lf 3359103) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106114751733905) (lf 1144046261780856928) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967038163) (lf 891800691847462926) (lf 14967038163) (lf 14967038163)) (lf 8658034745)) (node (node (lf 1946378253) (lf 98965710766132) (lf 1946378253) (lf 1946378253)) (node (lf 94905178124558541550665754) (lf 1112477079225761818) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001951) (lf 8781496940485470027802) (lf 53332690001951) (lf 53332690001951)) (lf 9445881521099734106302)) (node (node (lf 10625612834976808796184) (lf 8486313007608072929308) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114341567) (lf 1112518862949941308) (lf 17114341567) (lf 17114341567)) (node (lf 108203214782563297027211302) (lf 8707755012281399296048) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473689)) (node (node (lf 12550791331) (lf 9298023798844391161900) (lf 12550791331) (lf 12550791331)) (node (lf 647235) (lf 6493947545257412608012) (lf 647235) (lf 647235)) (node (lf 140203907735759) (lf 8707863122861712195676) (lf 140203907735759) (lf 140203907735759)) (lf 3244369))) (node (node (node (lf 3557007385) (lf 864776894858919964) (lf 3557007385) (lf 3557007385)) (node (lf 1482805) (lf 720652909616037900) (lf 1482805) (lf 1482805)) (node (lf 136353804877976) (lf 990895278289027086) (lf 136353804877976) (lf 136353804877976)) (lf 16980598971)) (node (node (lf 88521223397517) (lf 1135012668878323776) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311931) (lf 1112492472791433248) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161194702) (lf 8707863086577828479002) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 14167680482238421270592)) (node (node (lf 123708011454621) (lf 1080990364875931676) (lf 123708011454621) (lf 123708011454621)) (node (lf 35737953509409) (lf 1062958375723958342) (lf 35737953509409) (lf 35737953509409)) (node (lf 8120770601) (lf 9445795912016963928112) (lf 8120770601) (lf 8120770601)) (lf 3260709)) (node (node (lf 59927477723149) (lf 8264979113515059462196) (lf 59927477723149) (lf 59927477723149)) (node (lf 1941709) (lf 8781370831999322030092) (lf 1941709) (lf 1941709)) (lf 140753663541424) (lf 3293533))))))
set_option maxRecDepth 524288 in
private def p33682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c6454f3b86f2058a79cc46d0e313cde16c81e89e5f3cbc79acf331b5e106c6444f33882210346464f2f87fa102424a8f2f1912107477d8db29e5f10446478411092a0ff4435868b0d2a324c2928f13889a1332786cf011b6610646d74f01881e10346e0486b90d6360c4358f0d1e263c0443583e307c236c42d7882710661ff4797839f1b5a100407d84bb1e6311041dd439f880a0e7a797cf1300ca3c02796c2d903cd3cae25080ce9e5306640f44ed78a5a3b5a789c86b1e253c9e36d85049e4b1b442f64f158c6a1b02789cc2101ee3c52780cf1310d63c344358f0106f20f8c6d885af104e20cc3d68f2385060c82790c78d0f53214c3d44f1f8a1e12e278ec2cd074d3b2e1f28eca9e373b1c0c64f1980e6030417c80849e2f0fe40f44f1587ca0f8c6d88ec118413c4e0768f009e23073c2a581a69e1f110425d4f0d83ea36c2785c4a101a53c064358d229dd720cc3d6473f8f661cfa435c3e308223bac4358c8f18f616bc41088510ec610442068c8d1e02317c09e8c4f01c210442068c8d027a313c08f8e949e0303b4208882710661ff47808c8b1052202c39e8ef3179e10142068c8d092a0de441188530ee2047c0b1850b1d9e313c0838f09889a133a779c3e51de53a561f283e11d291dd641987749d9f0f941f08ece9e0f167c10a81e49e0b214c3fc4f038b3e17b2767cecf104121ae208840f1dd6103420483e310d632446478c8d192631ec77b86d10b5e322c411882710a620cc3c687fd1e02317c296850308ca2b1456183e507c63b0c5e78065016606341b78ec7048e009c0e480329e030f8428d8efc9dff209c71784b89df7167c1fd4ef98a52141277bc4950da214942824eeb83da07c46c4486b87c63bdc2d786e7081a103c20884091df232446468c7b06f621ac62f80650dae322c35f8efa8daf149c36b486b88221034646882710661ff4411885310d610241f0851f0dfe1b147758efd19153bae24a8eea8daf101408684950a0a133c26986d70c7e1aea77ec0f509713bee295851912293be677b84111dd22f3a77bc411191d3bd62cf81e89de703c40244ef189420332777c2471ddb3adc3f14eeb8a461412774c3e31d993b9e32c86550a113b9632c865509fd3b8e15086210acd3b86087818e9dbf011c39a88510ec6037c74a4edd882231ea76dc54b03551da641987689db317dc2f64ed78da2141276ac6a30d561892769c02907a93b460e78e3a9d1f03647474ecf90a21d8c74a4ecd9d7e011a761c69b1d853b2e70280489d933aa43ff4ec787260e841584ec584fa09ec00b4ec381f207fc760c0451d7f38142d74ebd846a17b275dc73d101620a46ff4eb98392091a2f0c71f0bc21c6275bc80b0f253ad61d0871e9d671f94400842907c212d2758c40700a93abe2018e2a9d5b00f407580449d57012c70285ac9d53202c414450788020152281c50707ea140a72ec65506ca3972370c6550dc13a9e14d8297029d3a9629384d28fb31f641f64ea388523a8639f87b30fc93a7e3a18e9d90a6208a74dc35f0e160eb216fc27105bd218614d82970289217e430885e8ccf194c16a86669d33123c09980bc9d2f05fc1d54e9580e602f2749c7bf10413a4622683ba9d1f01cc02280bd1d1b382439a4e8b85560512744c7c3108a1d1242ec80310a21f6a3ddc7bb0f7a2172743c75b0f4321843d04e85837615a2741c6530ccd3a0605980349cb3194c72c4e7f88c6140273ec0b3031139ee22486249cf3194c16a8e589cef186c35e4e7586d217aa0a5c63d029539ce320828c9ce303ec5f34e6f8caa19e436e428b84ee0cc416286410515397e32b8e5e9cdb1ee4425c84d109539ae31e86bc851f09dc147414b8b721aea0a3c147054e052a734c0e317b9399e0b08e658e6e398e42987708e631cc43dd4e6181be30da72dce5b01551d76426875c9073194c31d82cb0ccd1cce39988390c0d397e29d85689cbb1a1437047978e661e5c1494e5b8eba21343dc4e598c6a199a72bc6790c493956322828c8ec302cc01c472f8e5e1d82729c2790caa1a14312428984ee0a22146c2770519394633782dd84e20b723f5c8610fd5393e33c86de8ea720cc3a946c389360332143c277050d1afe36186090d7d393631e86c11c9718642a84e138526384c3da43af8cae06fc2a1856687570ebc14b83aa94db28f453686ed14dd0e7e086805087230e7c1c882b09c93102420c840f1912325c40cc46307a51cae39588189c8f0a941d34e4585261e1c426879a9c8710040294e41859a0b4c0c6486790ce1e2641b87889c7f06ec2b54e3d838614ec2b34e3b83de011c71cc2411c6f1cdc429878c9c6b08b42f54e33897238c639d8e2f90661ff2716c4390c4938ae2cc83fa9c5306643124e278416171a3c0c80b0f01389624e862485cb0b9409d80ca9c47007c710c21d00bd387e3a087789c3b12841fd4e1b836a0762701ce03008f00f4023405f807e017a70cc2d303b1385e22d87ed8c0e1fb470ac85910751efe42887be9c2721843cb4e11890e13b2707c01f00bd383639a874190a21d02705c0ad0561382642887629c0f1d9442987429c0b20a4405873c9c07069c700c7390efb21143be4dff8a9616b26fec43108b537ee32b81bb056137e61b2868505e937de20083bc9beb15c45264df38376159a6f8c04d04290e1615a82f90709) (ReplayFast.packedGroup 6 0x162c10e85d690b307540eb82b090af1cd43a0805e90a7107c24a8e7e90a307f46c9484d80823a3a422c03d1d55210e20e8e489083102c7b0483f83ee3ba241ec4231dad20de2118f269067010474c4819883e20622afc64f0abd0b8613882e085b709c416d445b8ca2116a416c6511bf91986325866088bb194422e46cb8c9a1b2a364c64d0d910f3e1d883ce8177010405d40c18082030205fc041017d0f261d883c8879b0ec41e648118ade37d205ec0410179018601f806080c700fc031405d807e01721e5c3b107950e161a48384808b00f4022404b807a012a3f4cf0d08163c023dec4231ded1e9e3de87a68faf21343eb4759909a1d623d9c84d0fd11cb63d9872c8f631ecc3d847838f661e0a3b6c7b30ed91d5e3d987568e971ecc3a5479d90a61e72391c8530e451dee429877a8fe720443f947cd90221f323e5c8370f9520a642c88288fa321643e8481f90b2215a3d1c8590f45202e405886e8f5f202c3d7481d906621b204bc845012d1c964228724902f211440b47c3908a1f0a3ccc8510f311c86428872090372144416480390a2200a303c8430c0d1f9e42086068faf20f430347d5907e181a2c8c81f0b211f4e40e85908fa3206c2c844358fce10d21f6c7d507d91e763e983ec8f371f5c1f647998fa20fb2149c79d05251d663cd82928e4f1e6414940978eb2025a007c727001d1c8e391800e8e5b1cb400747298e52003a392c725001d1c86390800e9c1f105c01f8e0e9d0b195c7424e4f8caa393a71ec6571c7938fe32b8e3e8dbb195436e46e58caa1b9236fc6550dbd1b8e32a86e280f709f403d45698cae15a22b6c6570ad9159632b85649be7195c6f945678cae159a2b5c6570ad511a632c84688c2f185c77148079066201a76fc03d1dbd3e0621083fa9e5312647944f7f83ae075409d813905613df62988f0987fa3c227bdc53f002d3de620f8e7e906b202c41a4f778d8e175a7bac54b0b653dce1ce8f6a9ee319fc0f34f6b804a3daa7b7c1fd008d3db6032839e9ed7009c1584f698a8e16ca2c0c5590b013d9e149879b109a1e1c1124f658846125429385009ec7110422a80a508f51b0e08186c29ec30f6c2154e9187fa3a427afc63d0d753d762cf822d03c53d6e34d84b89c2b0a4c3038e150f313d5631e86c09e53125c3124f0d9e1a104c20a8dd48ec71d8c428876f02c53bce79480f11de53ca65fb80e519711e7e14987bd0f3d3c5638d8f150e391d9642987649e333c6407480f519713c6669780db19dd398e2d08f288ff3398c3fc473790a61cda6fcc2791bf13b7634186e09d9f1a6c2d747fd86ba1ff40a647939016085c3c9824285eb09e41b182f49d970f8c1f0869b1db93b060e781a690d7147425c482384f20bd23fec29b07491eb634a869b1a7d1d461bc82428daf168c312404990d6105c2058c7d104621ac20b84130816325c64c86d7027a3144070840b082e104c64b813d18a2047c0fa83e30092325434d87508093102c20b8413192e105464d8049027a314408f81f507c610140868ea50d161d4676785ae809304f4628811f03ea0f8c5e88ecb0b5e1a5464e86d1159a10241f283e100921cf439a880b10a21e4c3b180bf05b20bfc12182171ea91b5e4358415082e102c64d8413192e208c204875101ee2f4436b80fb19291d464358417081632640fa84151936104c64b882308120f8c1f08ec117a21b5c64a869b0b5e2084412882710a2211441987630ea21eb43fe84b900ca3c62791c0b303193c6620584170812104c64b841519363d6c628850b1e460f941f0836f031a029478c4f5b81fe12840678ed705b232741bd831c8daf3bdc36b4ec183ea0f941f18ec11d863252760c40907ca0f8c77b8ec11939205642688149eb3167c0f24f5781ee03ec61647958f661e52760c6951d813d3e05280869dff10dc3124edd9dfe16ba41dc6650e31208e435840b1046105c63e48299076181a411c86b082e104c2058c9710d6208c20584171931208e414886b082e102c1f183e103ea3d3c1bc8edd023e325434d80f50b5e208c413885310661dc43d687fd064212ec041815e9eab167c7aa4edd86f207d420a8417081610241f183e101da2b3464a8c9b0d3616bc411882710a620cc3c687ad0ffa0c7425c82d90a16147464e86d10a0a0fe476e8f558be207a40cc81970ad13d3e435841708163182414c86b082e104c2058c970a4620a2779c0db17c920a64358415082e104c205840910523bcc64b8c9b092a101477d4ef3882e102c1f18bd11932318464e81f70d2a3afc779482990d6105c2058c9910d6105420b8413081610241f181f51e9e16bc410882710a220cc3b187ad105210145668ac9192e326c63084951dee0de408f80ed1d2a0c7462882d9020e034426980790d523cba7a9cf430c4920a61f181f51e9e16bc414880b0e7a21ac20b840b17a23bcc6304f518a8e16b27a7c68b10d6105c209840b07fa325c24a8f129e9b12d47a5cf050fb93d2641188530fb93b7610b824290d721ac76e8d828e9f214c3a747918f221dd479d4f4785b20c6a3e4c84d0f913d1642287508fdf21343f74f438b420fea79fc5a30b42189277cc6d11df13a9624a8ea48eef1ecc3bb4f3d85060212797c3fb0b3b16742cd862490d721ac7978f3d1e7d3d0634b8db89e7f36c434d8dac9e7b21ac7978411191e)) (q (ReplayFast.packedGroup 6 0x1612007c00b182a003c396c0651f3118ae2118e1c8527017c3a48eb70481003e0058c150eae01947cb800f0032007c6c1842107aa00dc01a85631c31003e0058c1508021d5c00783b11b06072e210802907aa1584056c3bd0776023e3218550801f002c60a80651c861d5c2cf8f6108023cc47cb8d4d03d603fc66b8073091a00fc6c98151169e2d345a88b531f5616342c780ad042e086c10c800f1e6e364440088330c5612d43b3850f1e8a365c04580b30526063401a808f004e3b1a056c58f0b1a01cc24681cb015a02f47038062815b064c0c88073091a05440978131015a03043b587670f023d140ce82930b4f06b404582b38a8e11041e042939e8a0a04142879f0526181c39784430156021a0cec193039a0674153c2931f3a0212056c2d905ba3bd43d2823504661d641598f6b056202b40ec80328397163c039848d007e1cb4390872310021de43a18063025e04c47d681cb034e151c2d38f0f0781003e0058c1508021d5c2cf842307f6127424f8d931f56163c0328e431f2e35340f580ff19ae01cc7b0848d007e2d345a882170436086479b87c7100218ac1538191001e3eb43b4812f01790a9e211859f1dea37e44118389054e360c03d8029002d3eb60398721001e1de43b48f8f05ba1e943ac8281039a06927d5c00b182a019472181eb01fe335c7b0848d007e10046c9879910423d441de4fa98d2616ba7d3c46f07a53e9623183d09e5b01cc246803f1f46085c02f87430eca1c8c7c781911e593e8e0f181e503220b64392876701813cde039876d0e5a3e3c0c88f369f4301cc05e47578eae31f27cfc0b300753e7639780aa9f371fdc25a4757801630547cd875701aa3e627cdc00b00ca30523abc75700163e6460a475780163054032800b182a364c6ca8f611f2e35347cd80ff19ae01cc10e858b08023e741d88d83005200d41de83bb014a151c22085ad010e1d5c4154f9d80e6123401f858b0f3a1f643cc882f0eda20842eb8f8f106616bc33a83530d260b7443486ca9f373e5c6a681f11b253e6620080509f2f002c60a8f9580d23e161018e429ec3002c60a8f6d1b1d3c4603583a3030d3b061d1806b0319002e0058c7c9d771cd402548898ab217521c4c5f10a0606be2a98455079d002e7488d8f1b26002c0fe8e7f07c607f475d400b9d22363c6c981af03fa0e240058e7e910b123405f400b823e1cd43a0873b1c5e1cf43c08d9303fa3a446c7800b1a9a0174440c0051e21002e0fe8f0101f2047c01e8b4f16a601ac00583eb1dbe335c116813d0272364442c88811b2e1a4c78f4881874617dc13443899b2607f47488d8f071239fa434c7a710d10e267488d8f01f20e22431c191034d21462d7843587d612e21d9c65b0b050e261c48d4d1b2607dc39d8e2f0e7a3aa47488d8f07660ed62d985af0a8e0fac7b084ba87670e246a68d9303ee1cd43a0873d0f023adc7488d8f008605445a68b510d260ecc2c485a7086a085c1da4813894220f221ac06100be0904121801d00360d3415d8e13070d0ed610a81e303223b0203ac44308ae01d421a43b39d22363c0d78d930d26365c42886990d1e0e246a681f70e6a1d0439f85cf008600f45a68b510fb20ec41da80070766017402f8829042e086410d88631026157c7c286c91e0e335c44488831102176c4424889969a2d44063883d1b2204d439382b3050208541438888871306bc7488d8f1b2603e41c44f938c6e14ec2a848878da21c6a1c4c03d1b1e07f41c4822d07d61cec717873d1d5218ac44385b309763e262a38f6188820efa443c06b169e2d4c34586931b2e0e8c2fb871b031a09a43698731815a2162315c50b1f1212e21c4c2390e7a3aa439f8151169a2d442d685af0c561a4c3478d97074617dc42887d9076a0ecc44388910c0e0d34398838890a31214243883d1b2106be7488d8f1b26365442880f9035e3d82005c11f00163e4c66b41af823e162c01e8b4d16a21cd40d78d4d1f26335c073800a9f2701ac5a78b53027a04ec09c8d9110b2121c3cc83b11b063e1e014803680173824246800b017921466c98d951d22363c5a68b5110a235340fb81af1cff03e402541af843a07dc2c5873d0e6a39fc7548eb7106a1d042d78241048621b42ea805f00c21a4c34781af069a0aec365801b10ff1d6443248519b2636547488d8f1f0e214443f80f91ec121fe11c858b007a05445a68b510e7a1cd475481fd0b5a16bc31586930d1e365c1d1852d1b22121c3cc83b50766181c39880f910fa21fc09b83889f23110425a400b80161e627c7c48d1f1b01cc06048519b2603544288f609f1715641e647c5906a1f12428cd931b2a162c7488d8f0e7a3aa442885af1f131a4c29a8d969f0f3a446c78d931f0e3dbc6ca858b0e7a3aa40fe85af0d26365c1d1806b03153e1e6c980d51ec236546c9858b1d22363c39e8ea910a216bc3498d9707463c8e0358f229f0b38242468799076a002c1d980c10c0e3e0e3d382dc9ee703e40224f6183fa012a793c38f1ee53c362e983cf0d8a11542814f01823e050409d8d9119ae3bde2478ede9dd307dc0234ee388420f4a3ddc7bb0d3d3b5e3a18eab8e6e011a74cc3fd07f53a3e10a81e29cff1cd43a0873d106a00f42c5821d10da017c03084e5000e1e62724c423083e36546c18dfd843a383a6fac133106621be001805c90db) (ReplayFast.packedGroup 6 0x360a0d8c00b1a2e30547488d8f01e6011439a8741003e40d46c8903119ae128420b805d023e06c408e80cf169e2d4c4c1c3ff077a0eec2a682f31f8906c660a800b1a2e3ab460a800b1a2e3a446c780f30362360c5a68b510e6a1cec3a088030eea38bc218c0291032364420d812b0a22121c81a84eb09da01840b08163096a007400d8357057a10c43cf87f508b9254624681211f6a02f20e3c59d0c5506c60058e91023a345c60a801f1b1e03cc02287350e8240d46c8841700ba047c3df873d106a364c0d885cf0b16156478685291b2e1afc2fd8693130506c60058d17182a3a446c7903119ae007c07980450e6a1d0481a8d910942105c02e811f023a033403c806f0022364c39c8f45169e2d4c6ca81fd0362110422880870b3a0294315803500720edc03682590a9625420d8cc1500163a4408e8d171b1e03cc02287350e82383c01e801f076240c466b90351b22128420b805d023e03340378721036201dc00a8011019e04a409282170e723d143df8b4f16a60eec1f982ef03c6085411c903f10b2089401c81c70f0e02942a987ef010e20b41e7503f90b20ac405a8038a07b40d40b0903b8eea1d1a81cc0a902be0ad40425037805a0ac281ac41b20693a560908e9500b940d6095805ca067117c21f5031803e105c817c12101b240b602e8e0d008940ae2c9862aa0531a9480885450c49409e06a8044a04b167c315502183c6079c0db8361046d3c0628784b280b3082c283400b80160164780840720420152811c06500a14086005820b1e01407e3a9873aa03b123407380c08a8b06642a2501b82663b7a80cc2cd03b1405e11481e29ff3106c09980609e0331f40598c1500160ffc1dd8441077a151c0a88e911b1e03e47808d4d03de073c0238e030e7a1cd439c80050012064c3c087411e8a06b404385990502405c6c18ff90812108402f821d1b29405e5a68b51082e383c02e821b01221e5c3ad80aa9e03305402c8b4f16a601ac01d803503ae004c7b5838f030e3c041b1836703d6078280ac5530b09404e20a8559079140462cb85950c49403e322828ea01b01cc06f8832a0170f34804c2170aa617aa803c68b096540162cb85951f89400e3ce8804a0030ffc1fd4fff894a0bcc0684ffd9fd61d0a7fdc2050b8d3fe61ff83fb169e2d4c2a683bb1d0a3f146c884a519ae3fa620d8fe89fef164c7c04e89879a3a247074ff58b3208140f14ff383d6011a7f8c1ef008d3fbe25186249fdb037c7d04feb8e6e3dca7f4c13300b9016600580591fcf101c7ecc0651f93082c0294e85877a0eec7ec83fa82eb0b540ec413188aa11ea02ccc7d00160ffc0ba83bd0a9e15342a383bb182a166402c80d5169e2d4c09884211fc60fec6a68439039e1894025849f094a1cd47018d9119ae382400488328263002c02c80d51b2a04c46a6821d039e0f9671c804a82eb31f46c18c1500160ffc2cc805901aa2d3c5a98fc91b2a0f946a6804b0e7a1cd43c087411c1e085c7f48175077a0eec2a3854d0a9e073c0d3819103c607a42dd8e85004e397c7f34e858072005c742843b1ca617a27f4cc150016360c7e48d9507ca353402c80d500961cd43a08e0f042e1ce47a2873d0f020ffc1de83bb0a8e11040e78fe9006a069c0528009010d3fa61ff83bd0a9a0eec2cc8b4f16a6004c01381e303d2397c2dd8fe78bd21a147e243e587fe166410283e49f93305402c80d51f92353410e804b1fcb38347074fc980161664102805b00d60ffc5a78b53077a0eec74880b30896153401a811b0c4a004c7e4403390b200ca7f1c06b1fc302cc7dd4fdf846217b2098c06b00520ffc7dd83bd077600dc2a681d50ace04c27eec7430e6e012a7edc6cd1f893f6624f854d1f893f5e32382889fab01a41088e429fa71c7c38e86e58cf21b927e8c3650d0a1b927c5c4151f153f3e29d85669f9b0fbc1fb85c69f97085c1204fc985e6079a02cc00b03d60164203806500a53f1e24787d90eda02f27e2c44b08a218927e1c48d0181382e24384b4816302c47054fc18e7e01127dfc7350089016660a81eb00160ffc02c859303de35341f2c22d0bea07942e4805b07ca3ec6035826687cb19fc1c783a31046040c35e4059982a01640f7806b1a990166005805907bf0ffc0148fbb077a0eec01b854d1be604c623783d680b30164098419d86c2208a098ce910016166400583ff03d62d3c5a983fb00b6046c06384a3094a38a40f3405b87fe153c2e5863f0781016660a842500b207bc6a6405987ee07ac748811b027a14ac0598035031a00ec009824b03c5003e24a841f1d5d002e0058c1500ca002c60a8f9918fa003c0058c1501fe335c03980d507ca0f8c1f083df1b2605445a68b511c8607ac1018d4d0a9616b44108825105638247a287951f6204bc098805b00b21c940ce82409f7b10ec03d4fbb805200d27dcc6d109fd003e0078c7c9f6f0fb43b48faf80e6038c05e42f58d0e0bd27b0c2b10136027c00b400f80163054032800b182a3e640078f611f5e047c0058c1502d23ec47db801900693ede08f8fb58ed23ece3a3805c9f63035407f8fa119ad3ebe246848719ae04f46c84fad8e8601727d5c53109a53e763bd81a69f2f0a940ec4f378d2616ca787c011006938761018f5c801f31f40058c15001e035439647c7834e1df441285ac8eaf064477a472f8a96))) (q (q (ReplayFast.packedGroup 6 0x27c23e86370982120a85ecdf9217a1c62882c3a30bee1c7a747c47d013e130c26085f32232191431b871f02f6239444f8083121912fe2f990b888fb0fe404f84c11d1e12fc116847d220a443c0f381eb0986130408680d5223211f410b8497093244948868a7720d9443624d84970932443453e906ca21b125424b8499221a2a948365125a232449489484970932126c24a848520da2ce480d8ae0a253125c24c8abf20d9448e75b9122a24b012c39e8eb72249449e14181cf0359449610b9123839e090223ec6590ca611f2887ce8f097e08b404f810d021e0fe4882910ea243027400b510584f6066479444bf897e4412747c3f90936126404f810f021a130c13c8df9104642f438d82a9046a17cc2fb8f2903323a3a87fc7690e76012a25fc3f907ea195c32a85f085eb191c14642af86ce0d8c77a409f892a126c25f844d09a21ac435482f52242053c15182af013e026c87f512185520d9c882511f8822018288ec7dd1081446e208842aa2330fe41f885f30b85445e205842aa22b1044637511387f20fd4888c6570caa179a887c21503cd442e755878c897f12fc885510d80e64422885c44d09a144267fc91079c0e20ca882cef51cc609ec79444bf831212fc3878482a2072b5c7078b7ea2033dac01c50ff9e52066400b50fd888243e287dc58b081e1e6287cc5ad21ef151c1df4ed98da23b6287ac101219543ce0fb85ae8a03047c28050f187360622877c065006943b607c8f7321d738c425a50e9890e10343ce44d7874602cc26b50e788da0f4a872c01f0799135e035818e89a313441f884d6a1c703640fb804aa1c30fcc0f450df806a00dc0db8e18a1bb1b1c2764ebf9d7e012a1e5c01f0795436e250813d0a0100ce0588032a1b31a6c25d4faf891a3eba86bc20b21ab16640f350d3896a433c7d747b18f622002868c5350736063a867c76d10014336750842c806701ac01950cb87e60fc417490c981a2431e00a81e6a18b039c0224d8385d203422e6c4071b0517162e283f30b99430e0db81d8a183005c76281bd056119f60488155015519ee33d867d07f542fe1ab86c89c0b152c70250bd86b2208a238c02907a611c401a4e6d869a0e1a15fc6f7057e19847368386a1771044215908500bd42e62c985c8a16f19e43704f1f890e3c7a85ac49508460fea859d0a9108142c62118efaa15f2104856c7dd21571cdc7b750a99fd61f72853c40f085542960fe90a38a96380a850d0851c1d427e2868426a13b1464213509b8b121a2c2e450998f3220842d750978c0a116a84ac1030936133a849c2171c1d42462928fb89c2b0ad470a508fa11a3a8483f508d81e601127dcc4231f71422e3928738a1130e8c0c74e7b899a16562cb859508a7114c73d5087874609aa842c74b0fc9420e3cc87da9f5b01cc7d650818242017283fc51b08511e0e3c1882aa0fb1b44281507b8f861f7a83ccea1008938162d68e05008d41de7508046a0d712343ce4fc780e63f1a832c24100c2418e3a0878aa0c3106c0958060a073107c1ea4d8f8e82364268bc011007106c6250814c801706c40058d1701de3a446c750038c8a0a227e4d00309d53cbe33f88229c93101c7e44e21893e41826cac49f093a41b26c9cea90f35364600f841700b9353623383d299af0aac0a64c7d89d611541e94b5388423cba5a8c21d00c12d3e0148818969b10747104889843a383c3a287c31f151b7e349851d097919a6231856707b10fb60398f0c850b1a141b286de83630a140d8840111120eec6fb8643005231f47488d8f0016345c5a78b5308420f4c1ea84370a761674312881908d60fec6c884a50256144408b814712810a164448c7d1d22363c6ca841d036210041dd8df700523cc40058d17169e2d345a88b531032112c6c8812b090e14441f68d930a9a41b43348cd70006007400d8d831a9a08740e780610e861d243a3874f1e0a3adc3ba8807011612dc122903909da0a14376834f0e4e207c34e4d8380ce08440294cd78a22121c0958029206a41c43a380a5100e00e42758df308aa0f5a1f6c487083a00fc2c590691c16001c1f648899d22363c0d88401077637dc321800b1a2e31f46c1801f082e418c66b8f31169e2d4c22588890b3a41aa444c1b108020eec2258c7d1b06105c5a78b531b2a41946a6821d1c92383c82187491b2620d42c588889c9331f46ca81b10802360c8328d4d043a37dc20b8b4f16a60fd41fb84251c921d0c3a48f05106a15642ec85d50d8a0fac2c584bb1b261a2c836907585e61a22832c1b100ce419402950738b463f12838c12b0a2240f2837c4a5094641b22cdc59b1f8941b62a6854f0c4941ae31590691b210fb671783eca0d3382c81a874b1001419e3678688a0cb080c0d8506380e62542830c5a307f5417e41a8748a0bb080c02a505b88024166033820300a53eb602083b1003e04843918fac836306c463e50578a46133282ac5471c05414e2c585aca0870ffc1de83bb0a9a40148218fc4816b02d405782b0a0a31cdc756504f891a3c342888f9b9c123e6a826c63d0aa1412e24a8eaea09310643cc50478a46133a822c2d90175382e2888e0aa08712941fd50418006021a81fc48f10993c36091848f017930562c58844886340441fd41b1982a3a446c7800b1a2e03cc022873b1c5e1dd439a88030e822d345a881b10862) (ReplayFast.packedGroup 6 0x87471d404f809e1cdc3ee847d07b636347488b4f1b3e45746d2404f809e307c7488f731b3d224e05a8038909307dc338d18b1d42466a23ecc8708fa1f7488d447da0721cdc02791d2879707240d3404f9b2e19c41e5804f19c22dac5b38c8708fa047c09088491a4214ac059818d007600d41668f271ed6355c1ad835f06b2236448588eb043a17ba23ec671079622ec027841108fa00a45a780350166051a338c3cb009e33840328d210016321c09084110ce2402c23ecd8d003e11f402e46718016321c208804f19c20194690812100ce355c1e5842f0fb61d04401805d00c2006400f821d1b1a36ac5a784211b4a0f4c24791868797013c670800b079601946908c87024244ec8e584411b3e0374246851b21a50f2e005804f07b636347488fbb1f3202cc08b404f809e03fc6908c870016477c20881071b3e0f2c6c68b4f146636921e5c3cb07b6002a1e5c04f01fe3484643800b23be10440838d9f112636a406a8b6b16ce2d945b4907f0ce21f743ed8da51e0a1d043df9179080244ec1de84410c8612f425a86990d1e12245a7844b1b1a071c87283cb1b56157470b48939b2e47946c68c87009e03fc6908407020e367c20891df2316224c6d284a1083e38aa449c12b11254796643804f01fe34842e68d57080e041c6cf8417003e002c8c587db0e822d3481a8dab204a3692027c00b009e40e67488d9ea01714545a78da49c47107c1fd404f990e1cb4690851b082247946d2842d0fc61f6c41a874100b236a40278d57190e10448058dab0b16388a027c20300ce013a711c21d169a388c2ea80191b1a154c81c500b80b2321c208859f1f32019c300900b07b6479a805c4232016479e5a78d8ca3cb146c2088a338256462c449c487082200fc3ee87db0e82200c02e806109d613b400c8007003e11548748d8d0ba20f4c2108daa8ce3348428d812b0952136429b8487082200fc5b28b69120a10a444980670fba1f6c8748d5707561d044018a3300ba0184276837306fe087433883a910ca42fa84fc40d213d478e24384b8a3c31ccc42a869e87db035c1f651df820e03fc6cf851b1a4147767828e9d096a0fac2d6507384821df43c74f4387f63d0c83951db8762121c2098798a3b3126c0818f7ca3af145421751d5890e12ea8e9cf73183d44d625a840d1c5e44d28e8c59903c5473e20d8c7ca39b07ac0f151cb889a44ea8bac12b08361444243917488c7118c23d5049882241fa81ec487209121a61ed8f8a8d9307bc0254675825640f22f7c3530cea0b7443486c88bd317bc1fb85e8a39332d40998d1aa38f19bc34f51c581be038c61c51c38142053a736c091057a396c73651c1856a0e1a144c641051146fe08791baa27b18a489e51bd86d21b8a424cc870266369240fc6610d3e207c4244ff9a10a3fe2700ce0103550afe31382bea117422c02351618a4e062287fc48d21fe45828ddc6b109a546e633a86caa36f0b1c72a43a9803600743ac435d86ba0ea28dac417201546ce2fc86af0b9146c635b85c8a35f001c02f44ff8d8a115427f4e37848e38dc02551ad838608da36ac6d5028214128d5c6370ccd45d68ba84eaa35306ec0ec51a786660eaa8d2d0770859418e03090630485468e39b911ca3431f7439b8ff0a33f0dec34b86fea33b047c7d7519b81e6012a8b2c06522c942868508840a333090415d8242a32f081c892519583da1d428c9c1f301fa012a6c1c49b1b05464623385630561463e0f6915288fb1d0423e518d8b3a42d28c5c51b085946261b7833ca30f1154275518585920a1a8c1c40d0a2a4606828842c9f4b107c7d2517f80d63e7a8bec2ef03c145ee00f8f8a9e973d2c25c5083a106109a8bcc01b024a0172828d0510fb945de00983af07a9159629d8564a2eb20343a5805ca2e7005406851718506239a8b7c12100e645428b6c0d3002a07821f2c21d07c93b861cb8ee0a2d7042c106804ea2d3000c05e407780ee04e40665167858e0a1a8b2c10b009d458e07a8f3a9df3108c77c516181ce02f2718ce310095457e8668f72a2bb14348adc40d08593afe34d858b1d7d4566207842ca2af0ba40f24501882e14028aac8650d95402e00f87410f7e402c02f515386f2091a8a8c48d01ba02f28a7c0f50a22121c7ad514d9e9216b263ec48710061d0428890350256006463e45018f7e1d0400f83cb00ba1154280514b8d1616aa8a4c54d0a9e3ca4266514787c607f42d6514584a602c40c6514381e63f0625c8fc110013a367468044a2831abc2e250eba1d6012a89fc095105944f615c8660a06f005403b82af029900ae0159036a27710041dd44c1808a102c2605139850607b44a3513784be3c7289ac7e108513a8e7518044a267036402242cf859e0ea2898c417079544be07b912d83f2012a895c3fd077144a61b586e2a24b10140888054a2330c4418a830713f927264e489df128e0be44a549df93920bf418189ca93af01cc87f80c0939325244e4830d13ad276e88c89df13a60be44ed5119a232275c18289caa2330bfc18789c8a21f37e42f6510d9bf217c204fc0b3013d4416103800aa17b104402f4e8f846608d41584df5839e26da23ec7db0855027e23e8663013d19267048741083637d2260c7370fba10aa04fd10d1d1e11f424d8499013e043c08684c30982192488290bd1e0e17841d08286a21b)) (q (ReplayFast.packedGroup 6 0x1c6c33286d300560f4c8c883d4a4af0c3c46252558a8e16c2929cfef01a53aae07e8eaaa4a3037c628524f84621b4c2f4524d832207a2925c0f310d71a4c43552498c9a193c2e944d38936042426946d783d2398c36b51e38a22478a064c0c900f5491e29a871aa3d7040c8f55245873604040c4524383c60cac10a5241a0a620ac39f8ee8a47f16cc12381ad0b060d2c18782be9e1b03647468f0ca47b3b5419e523b8a5241f291cc49b01a53c3606c8f0c89b7162c01e80470e7a1cd439b883521f61f742e984db085938e671c8ee8a45b103c91644d1821e134291bc5a303c548d60588188a46710346f552318a3e10ba917c27904f63bd287fc41921fd48b62c585d49d933b242d94f1b8a6a3c6a915cf49084d48a66ad85591ae5489e32c86550a0548960fa9218a44715642c252218a3210ba90fcf490b6548761ad83a6a437194c24052198d3616ca90bd0cb199148561b7831ca4270dec69b5211a19633ca8c6c58b082a1e623f9c58b082a1e723f3c7e70fe644fa84cc1f50d3642621afc35f0dc51aa6354918ca41f0bd4312520d850606928a9c1f522a5482e22f8fb8a4131a5c51f4fc780823f1a903c1f5240b1a6c901c58b0b5d48060fa869b10a303d4428511980824462399c733108d3f1e24690fa88b33aa42d9437380823f1a0b2c51b1add029e36880a6825b3bb412040a78a521c7204bc373025a058c040816480e301c401080a708b2025a8ffc2eb03d1026604c82b08ea307d43a851fd8ab229228fdc153048947e6141831a9d9f07d47674fa181ae3e828f9c48d23e51eae7a287aaa3ef1ffc7548f36a133162c84c475785b21d5a8f7d1ef0b6547d6004808aa3e7037425a44cf8a46101424a8111099d47c6091848f09d547be8f78246a197081c08290cb00a947be74e878ca3db041c8f5c49b019d3f2624385111f9143fe02090fea3d30ba41a049e593d211ac4f2514da29a40e23fcc0f50a22453c3fc8f3aa3cf14748f2c37d02c5477e06f80eb01f232ea8e9c3f107f2172266fccdf01ca03f467e4cdf99be039c6ce51cb81f203dc68c51b9881e10346f05077a0ee10aa7fdc5991ff546c6207840b1a55351628685191a890f6632b83d8a30f083c60f516b81e6382a8adc4030b860fe42664c8787de321a88cc40d21ff123c3cc50e5881e102c6dd50d3891a121c678508b824602fa82bc27d04f203426f1c5150a3e378a827c5890f313fbe2528fee833b079c0ce81e2a07314548ad50378e6e406a42ec59910b940ce00a80caa03f0fc41fc85caa0371f748ae500b8a2a10348664ff3a19a01127f5c3ef07ee172a7d6c44909a93e3e32c80a105613dde1c882649d4b100c35b810f1d493d4606f80ba9db710647bb4ec3a3b61f6a75fd08d1d42462a2e8c3e30ba11cc603587309d5707fc75f4e95882e3eb273ac0d71d29254606e89509cdb054c7364e2b81ce43fa70bd037028d277e88c89de9c0b123c80d49d781be275a6d5c1fd1c0936a606e904e8cd3107c3344075876201d26d2c03d1d85210e20a88428dab14b436a409f8a66027a6cfc2d52185242e104890a9b2f01a48b54d8d882e43921a9c3532371355e24e9032902704f44094d2181c63e3a2a2c40107810bd62d0854485930b2417a4adb87ce2b6a643c3f70b91307e20191b0978b126c08184d2977b0d6c11b4a338d6e28ca5dcc5990b912ebe24384ea90bb0ba486380ca8ba3121c28685d122ba21742764b9d8a1e43725b0c22d22ad2cf613a82711f852c6673a85e687cf0f9c5ce44638a7637ca1f3c3e71d222eba1f3cb3d0fba2c641f38aad0822321c0fe81f9177a2d841ff84630b3217243578bc5170714642164b3d87ce3fac5564b1987ce2ab475587dd082221042168b83169e3a445dc850d175d118e2318b3d082217e4216911b178a147c1ed8b191fc62e0a231c41108c643341f38ff115591dce8d0842a88c7118c3b98bbd15ef0ffc1dd44638a160f9c5568af7177211345d781ef1fe2407c2314af78a1a11345d7477388220f9c55687730e6e1f74216850b0e723d140fb8e91175e45745dc846387ce2ab413a826f01f2307c042808b1706029422084628ee70f9c7748aac87cf2e74208827504e2348406a877307ce2ebc083810d15ee2c640908fb501750f9e3b98d2101aa2e74643803f04ea09cc13784011c860eec03284411632022c28d874d1e8a1c843fd83e709691dce69080d5173a1044643827504de100472183bb00ca110458c808b0ea63d143f087731aae462c5d74d57803e2e0c06a8d57167a2e746439125020e04345b08af716320de409081630a2a2d3c5dc4d57990e019c7214d218a0e321e6438b3d1a4207ac139826f1aae1cf43c08eda9aaf321c59e82031fe62ab2690c2051779321e643820b177a07ac1038b610a9609c4139826f03561dfc7758d210d362ebc7b68b1906f203b418d4d218efa20942d94ce19ea237da643caad03d609d4139826f1fe2307c39e873917061e047a28029035606942a381c900720efc05284410111307e00f83b1007e09d4139908a96d709cc13781a496d311bc01c4b67839e069224cc49920d92d9624a90569467126c08484d485cb04041724731946600d439880369467009c01280b110b200ea485c59905c60792475c51111b3121c87648bb8e7e3dca027c04f1b2d222600f888888fb) (ReplayFast.packedGroup 6 0x24a474d8922869318bc8e342df81d61b9c425913d05be0ccc45a870711610b7e16f88d50e0e234216fc27b04f207f40f385991675068e14f8295075a1b9c1d282f706de2a2457c827904ee23b447081a3122a19bc317838501aa0ccc1a485a50d3a216c42a884b0f42217c2238ead022a1cec05b877505be0d440b14447870a09dc470827911da1b9c0848ae100e63c341a989170e0e44f44894385915a03cc06c8b3512de2b821a4c27b04f224440f3859f0bf9068e3588335166a03cc456415d95f21324544830304f209dc2618b1f0e06057459a851b01e623b447088ad069218cc48a8339034616dc1c287b50f42111c16d45b78c3a183c13d82790dce1ae42db81e683472be40ae8b350a360c0c2648a8901e622b42618b1f0e0618cc48a8339119609dc47081a3121d18ce13b88e104f223b41a48a8915f22cd407988ad0c1e0a543d9863307091ece33787b50f420b7c223c0b70229057657c830309922a242618703163e09e413b84a902ba23b447084470cde18bc3d987bb07091ece30782950c671b9c37b8e831225111e48a86b10d6e1804488415d89522c7c13c82770a3e055c0ae815b16861ac419f833d021207ac570804b1dbe01cc39a8739092238247a28f51010e02141c286330f721ecc2234703963e09e413b88e911ba23e428f851b0a2a2d0c59a86b111fe19bc317869f10b62154425885f227a0d4c47e89010e0623ea261caf909922a24181827904ee03c44b492ed11d2237447c8301060a147c28d8515009623fc5a18b3516721cf435684cb09863aa459d920321622cfa976c4c915122be418192ed0a2a055c59c8ead0e6a2afc3a08d9125df2d3c59352ed84f209dc47682f911c113262648b1f053e0a541d2830315f209e413b92ed166a146c47688e105f223e2976c303053e0a5426483a5163e2be40768969020e0a8c13b828311c223740ab8f09828a22e24b4c27904ee22a445382f91155132618184c90222101402844c9966a0c0c57c827b04fa3e6400b810500322b840398abf08222542181caf9060613244b4806c9be3084c7584969957e104459a80ef1d8a006420083bb088241a459c896915c22766039895092d31284082905689930c0c57c84c916721454036811112de2b8406b896892df126c82b496996722be414f82a315c20524091894089930c0c036849502223c22181caf90606146c7488b3486072c7c14f8295074a09e413b84c912d228245128303060225bc6f889dc92d309e413b92ed13fe0c3418589691be22762976c27705f20bf417d89cd1be22572264cb1f053e0a541d28af90c3a183c13c827725da2d0c1be8a09144a0c0c180830512de277451c86bd099216fc89552ed84f209dc9778a09144a0c0c180830512de27749768a38a5df09e413b92ef13fe0c34187830b12d228b497689d8a5e3013408e52ef84ee0be417f82fd05f627344ae8a1b25db0134356811c8003000400390faa5af03d496b514b87fa11345b2914b225515062a08566a5d705845d788030edd375e6e885111bad06860d0819f20a501e62308078a5d31a5c1be86fe887f0834721407980f210fa973c0791aad4b9634584bc89a7100c269514b8a8e452a24cc49709314b1609183ed091e4b12260c0f909814b8e2cc9000a5c3012c39e8ea925914b7e24680dd10d545f634a917ca5bb1a4c93452db8402455a96cc2e902394b5e34d84bc90ff1904147437786ee21fa96ac82120a547c68f883eca5a70bac83651f1a3e24b463b6880ca22f147c2164f8ba22e41ec7c552cf816a00d2966c5470779488e1ed9222a5970f6c26052c98a96414a60ac54b18293cf60768f3c9d43011c750915883570a0c0d54e0181ee0a0c700804aa58f3d2482945858b0a1f7e40b87dea58b1d9440284ec8ea71d4c3bf52c38a3614345fd52c1881e103462052bfa36e0cf28c2d18500754af606f8cd8a51703cc94552a181f24a8295dcbbf17820ac2760c0b30a6a3b0273bc60d1ced4ae672a833c9ea301cc7a844d38d6e134a95bc82905021c9a60ac1fd18294ad600481aa9bc7146c6f152b38a3a372a958c20103c54a661878954899b16dc2664a4da532318c0788c7e8aef29345248577135d45f61be831c887f112421f5151845645f2437c12110de4542957d2af01e203f469d52af9a3a03cc6cd52ad83221c82955c19124194aa6141895aa54f057404252a585d20cea951ce530bd14a8607b8d9aa53f039c3244f719ee2067294ec77b03494a6e10285c8a53303cc07e8c5ca52f1a5c78f529582463142949cac3158a18928a0c20f22814a462078ca8a51f065c0f4528d8d2e12f2945c0d919f54a2669d80e7197d4a1e0909150a50b08ac48552818e824a02941c6b70806172a86ec41d091e04cc86e527f825636420a1c143106d08be117927e9c6b167c71a5281842e018293fc2310561360e0848d82a2e70ba48ab81e107f245ca93ec22d1de949ee2948fb8a4f31b44781c22d1e0549de13c827b03d1039607e80e519dd39ce1a08e73067549d620d8798a4e71a4c901527184023d7222cc4590e7949be0098034a4db02c40c7526b80520f5a770c531016601ac77052698b1616aa933c0f70015499632a85e8a4c7121c259526187d612ca92fc465027e140a92ec6530caa1c7292dc41120ed496609e810105d23caa8c8c4210e3e)))) (q (q (q (ReplayFast.packedGroup 6 0x3bd45574149829200bc0ae8abd15ae07dc15187dd0e6e012c87180d503622ae2151c15d157a40e45698b4f0f422b0a0aec145042e0524017827b04f208740ad81f71dea49dc58d858907e60fe402384110e7a1cdc75487dd0b5e462c216868b1762142c789415b84f609e477a8bbe828b0524024802f0472215c0f5814515522c5c0ad8ad6828b00bc768814482b710440ad804700c21cf439b8eb70fba090c0ab842c82b71d0c3a487410e6e3adc3ed804b0486056c2164145805e08e442b81eb00920a7c1518a8114ee10440ae906300c20de43a08a8f0fb6462c2168a9d028a13220aeca77024212420a2c15d028905264568049005e09ec13c859903d2085c0a48ed1151d0526017814906f208e414f8295074a012445a806d0e0d22d645485c18b7e17041de48b183d622a20a4c149115b0824454c27b04f243520a4cafd005e012454081f30292012c39e878104720a7c14a83a51152113408e806d12d122a61ff83c10a8e449a024c02f04720124103885785420a7c13d827903c2079c2cf82368e0f09e413b838591ba23a418288fe8093130c017838504720a7c7628019054209ec13c88a90b12167c456826d046e07840f588b100922e1442087dd1d3a37fa024c04910ae08742a590531d521f8c38348b185420a7c14a82a325762b5c10e8856915b22a42cf8589098600bc5ae8b6304720a8414f827b04f209b45a58ac1046e37f40f0874303d63a7467048a9898600bc1c28ec5003209ec13c81e9042e22a413680491582017c3a087db23163a445ab48a984f609e40f482171d8a00641368857a32a01243c58eb70e821f8c02f8706898709ec13c90d6870b0e142c48847162e09ec13c84c2908f188430785a50f7715446fb47b5861e0bfc50147b38e8218ce3ed8840870b00bc1c28b1704da2c0c55e83db1112428458d82170b2649da261c20b03cd0e162a5802f15fa07b42d688250efa449a16fc3eb097500be01782df09860e14319905b14ed18ce1c286210c46183c30e826d252618cc3ee87a188161c1e8c58e91159d18ce1c290ab15ad16de28d9158870b10442db83850242036431981eb04f609e4022873525020782319c5b7070a0364025841102421cd43a08632870b16dc38387b5003e0e143d987371d221f7457883db20910e1620881b101aa012c39a87370e821f7402e9035023e1e848c583848f6b1c1c00f85b7082209ec13c81eb03fa2bd40d880d503c2085c42b80448e0f16dc38387350f66409c0d847b39ede2bd23d0c27904fa48e2383c741082209e413e862f00ba40d408f826d0e0d1c4e13c827d15ea3c2c5da470795ce3c2c5bd469d9e2e034a2dbd05b0b6d19d60338e431f32083408b45b78b6e12447488411153a19d420886328b6f10442db869d153a124e2498703882219ba34ec29f054602dc0a280d7024202dc03388a1087e045a33ac7410cdf1f6c8c545b78b6e101482c45b7853e0a8c05b814515520484208855d155e16dc319c05d0c5f006476245b78e8213242b6c7db22b1157613d827924f913263a18e9d0a3e145455a8aa50f7a2abc2c5914a89870d2401744938e8238244374491823e09e413e8a7714fa04ac06984a1154906c614f82a304f209f406581b120ad111e6c78734870b09e413e8af11e162ea216fc2df005e0e142d2861d0c1e09dc0338e911c862c441068afd0d820c0e34d917085bf2af40178a8106922c5c18183db05bd0e1658b834984f609e410290d4860742b488d42df84da2c0a0aac2171de9052606a80f901be2c444b78adc805f2be40a48b39081a00bc5448ead0e6a38241f68ae10e822ce457c829f054609e413e8abf029a04ac0698d9107ea126c5938c7d166900be57c826d164e052459c802f02aa142c14f82a304f209f455f814d0256007c6c887431e0a1d9416f83ed0cea2b8404180d323da121425a8b3485bf09e413e80d501ae032c5704149a5de0f6c2058149166a2be455f907f0fca09e413e874b0eda21bc6c88ae10347047c78541498a460552017c277005e052446f415d821225ba0a4c15d1d8900be0a4829f052a0eb457c827b04ee09f4036802f002e281c0aec02907b62c9a017cb4304f609dc13e8017157e00a40178b2702ba0f6c498415d84f609f400b8029164e104400c837d163e05640a9805d0e821f6c1ed82772092256c0888b34829305240ae913b00d905760d18155088205742978b3484db00a4762415d95f2057406a80dd04da2b820aecb3902ba2be2136c29f054609e413e814d0195068e294815482930554297852916722cd457c80ef029211040aecec5003241a455f414982920a7c151827904fa0eec0a683f101a5052659c8af9053e0a8c13b8ae10292048c45c415595f20a7c14a82a304ee0c0c2648a8902ba0e940d1851b166a03ac75687391e8a09b4453810915c201cc04281551e1109b657c84c915120a7c14a815d074a0c0c0d183ad0a362cd435885151672125475687351c1203ac37382f714ea1884150826d04f20b7c45488f5021218bc5708f511f1a047c24884930f7a3de48f08b3f164e15b42ae88f085bf2be418184c902ba068c28d8b35053e0a541d683a50d621b9c17b82df108e215489e8349124e1c4c49142df95f21324544829f052a05741d2830303460eb428d8b350d62145437382f710be0d4c16f885b0692) (ReplayFast.packedGroup 6 0x1f7e66d87df1aa22dec035800b07b63f846c34cdb8fbe35445bd800b1902103c21587db0f7e45ec7f18d8696f7068460c8d1b0016103c7488ebf1b312d468d088408fbf068460c8ed1043a320221cc3bd077e0fbc7d341a1834232021e5c1cf1082152c3ef9222834306845bd840108722d446a8821d001606840f58cdb0e82206c5a68dfd245a001400c8d870aa60ef41dd854707ae414c237882500721df41e54cdb90424b348294b51840606860d08da1080e3ac402980651a362d447488d9896a310e42e68d51043a002c06a8407081e462c3ee87e30fb61d3c75b8741169a2d4400183bb0882021c0e791fa834306846cc8e43001610e4207806500ce346c6a8918b03e21f7474e90531227151c6fb41a1801610e420784051eda014c02a8d1b00ce03540838d5119b607c410e8073024241948318b510e861d0474e874f0fb60684953842c91831f7448987da8873002c6d184391b423204208854b1b2601940338d1b1aa207c489d84411181364e20090591f3203546d08d930a96002c208840116b62d646a881cf1d2244ec2258e331b320ef422086430026006401488c1051e0a4c6c38d1b042e0f6c42084c901661b5c46f87dd19b6227416c807d0eca3f0a719d13b006a11040598d1b1183002c7488d990a3603bc8c591dd0fb910e620384391fb2346a21cc407077a101c21c8d871902153400f800b08222d6c5ac8e91227636647e2918b21421f743ed82170eca1d0473a820b1eb20bcc66d4439990205440058b5b16b20eec01484211fee0ef4321843907a615344608f29094a366466d8147022e146c077846b02422502711c02908420ef41ea85472029381e10585ca9b2707ac0fe8e431831363e2c58d9320a5338630f855097c307c40d34bc39d3e37f25dfc5e716323b725dac0d509792ec61c0804e9757162c8794ba9877a151c1dd85b108820b7a5c2c21d1da12dfe22583ba96f7082c6d04b63883a2d425b0c20116c12d5e2438b3981f238cc73f4b1b81fa44b23e2d17b0f8a2c5e2ac858b082a1752588cfe51cfd2c0e008803686c30d840f34af994da2bd457c4afd86ce08da57ac6f115e92be63748a3e95eb1bdc538484f84960b3490e47cd8f9a213a1c6c297071a0d847394ad78f02069a567c24f21852b062038a06957b03bc8384ab982663ebc7038d909553081c2834a8181d6399c7564a7da006170a53ac50d090e12d471787e122b9281e07f9022940701cc6d449df8a8e15124e4c5450b861104803496f892a113482345a1877a0eec32185a092d3108c2f885eb0da218024b3c53b1f8924c62cb83f700520eec460843707a524a608e8f2a924f128471149138eca1d04437490f80520f542318036920316642d0c5a10aa11b0e09e86c291ff108c93c48fd85b23482443c52d110d23e628d918b0fba3c1474e920091e3084c474c6af097d150e0fb919b0e7a1cec7548e2f1f520fac92541bf837e150c2b448e18242364246ec04b0e7a1cec7548e2f086b10d42d848d59392277c46a895705f6256246ac30b0602259a468cc1701c62f8204dc09b01863ef2465c93508ea2912460d06d077913ce1fe90b489e313cc27883fa9173100c35684be916b29144ca84e1149d22c621e809d00f522a6024871383fa36ac1f190768e0f1d9405e40cb894209e413e87068173108c79240518b26100c85a4049916a012405c8b3b019600bc3898bab00a22aa47b987350e8209b4881405180ca1004028826d09920354085910315ea2d743a180730e9e0a0c04587a1888244ea389c8b5009202e459d80cb005e3db41368aa922061d0c39b804702b707ac42b40cb842e08740ad40b99d2222c402480cb15ea02e445a802f175612340718f8515523dcc39a8e090c923fb45da811f0e26110429583bb07e23de2389c0491756032c57a88b11f0a2aa47b987391e8a038c0398f4f017222c47dd40cb809222d4208802f04f609e413e801700321c4c065896f0f42047c5d5806900ba3ff45544713809209ec13e8017003202dc45a8411005e09e406a80ff02062aa45d580450e6a1d0402e811f01a61c4c1f88f3102911e86024827b04fa005c00c88b5082209e47cc80cb12de2aa408f8bab1ffa017205cc049005e09dc45888a901722bd42648aa90f42229c4b780f917551e8613b827911b61874307810102062d745d586c111ce0bfc34b88dd07462f0a264c40101fe014205cc0490172416c55440b9809222c413b82791152236c45a8b7f003e0ec4208802f01721cd402381eb0f42132205cc03f0e82017c02e821701721e642c49276916301ac01748a980922dfc4548201116106c613c827d036122c602488b89153012445a8411005e390c55488b90f43007c13c8277072e0cec06a80450e6a1d043d0805e809322d41a483ff077a00bc150829503b2012445881cf11520f6c465806500a616ec46048cb8ec22a4a454c9af0b7622a2458c4c315110126458925b05420a540ec802f07b60124593876180521d8245ac8b515ae2afc261804914ed22e61418b5c916b0d2456b47a184f609e410b815b03c208741008b3a8e0f04f406944c983de07e458f834916b912462cc92768547085c91740498b32012493b41b18202032a0aec0df1d1a3fb20a4c50d11b105162c58daa8093085c768402f809200bc13d8279028a085c0a48a77043a)) (q (ReplayFast.packedGroup 6 0x1d947828c6d1d22353c5918b1f082236246018065080244ec68284410896114443780ef198a382c0d08b4f038e352c6aa8869803e21a26c4ce911a9e42a46c3ce911a9e002c6c3915d0341361e0058b4f1082352a6c0c0ef20d135fe3498f1e8b2b03bc70544cd880a1654266854482bb007c1ed815d10d135ee70690349aeb3b5c81a47038822048402e87410e0535b60958b628853364489884df0851358e72e85e89aa74ab40f44681845a3d620dac1b5002d150634086dc883f107c40c8e85005a15047d24d5181aa0162689c28319b74ad40454cd39d22359263cce4504453046059917f03ae07546088141027e3e3c90d8858982302cc0359227031a3c9c01a4b5f8b3207925aeccff0256315a51cc6091c95286e50d82f9147110d67828e9d08692d1e8e48c5c9687081c0f144319b2a10c25a0c593084640024abc59f09e51b9606a85068adb106c0798b5e8a030364280453da1f615b2280c6490e6a44ca15dc01f190504be0978b4082bb41ec88d412f825e30443728c791ada3dcc39a8b5d1af614ac5a78d6302ba0aec1de415d82ba334c3728b5d1af604f45a18b4719b6255c29e85010d023f124abccdb076e05746698b5d1af62d3c6b6862b0bfe255a66dcb5d1af62d3c6b186e50a5604bc6088c791ada3dcc39a83bb05770f6c15d4b5d825e30446b6896da06e3dca0aecd6d18f212340978c11007a2d747b9815d0e6a25b43a08d631c1e0ec400f821719b504be37281511eda01942648d7519a6344c6bd8c7901662d3c8778d6300320ec40974d138dca3db46ba8d6d0a1a13246698073091a1cb406a913b088212d43fb8e09106631e266dce09091a01cc69087990e420b642c4924c96bb104463c4b459f5e4b445d7496d8dca2d0c5a3811f026635ec2958f7919b63e92372cb411ada1b946088d1318f223de2088ebe8dcb23dc2ff8d6d0dca44ec6fb8d1b12af36044ab8d6291ef3a446b686e51f3203546898d7511ee0f6c89d8d63088225b463c48f79a261b947cc8e43234e146c7cc80d52276110448288f71d6611d43a58fbb113a358c0a98d9118f12d067488d74940b4b1c8ac46e59ada344c5a18b4718f201b420884011d2244ec6ba84410896114407786e512da358c00f90691af6071c4ec8cd292db2d3c2108d7b1c16473c3fb46e59ada3a446ba8401077a44ec2208d8112da2d3c6bd86e50fee382a4b6cd811ada358c2ff89578aca0f6c8fe46e58e8210342438b5d18f117962278b648a030fdc1f983f90a12141423583ba871700540694319807600dc01380b485770fc41f78501169e358a097cd131f32390c06a810b03d6013c097869b041635fa097c401091a2d145a0812f0f4212ea097c28300e601043ff87f70ff61e043d78e090e423d1418f83211f5e064c2d3835105760e2c0978e1285130b1c14443178bca38f218ac3690dc90c261a88e50860f0c1c1808317062a25b2183c30712ae0c64502430786120c1c4b149fd862e0c244fe4d4585e61b5a68ec3f507ee1a2257ac6f113810c2e17d831306162812536c12714da2bd45204d1b80523eec01b846f19bb118c9354c83a3ae421481a4c7da06a421481c4af9805200e2093c6c515f101c6093807090bb082442e48f18a36351203ac48700e921b620e886c8993019426444a3880e23c203cc4a300f1306e2fc914096c3167c5b04b09805e2c225cbc049172d2d4e0718f2c917b01047d1438988460e220bcc17900151b6e03980e3221105e67488d9b02f2347436d8b4f034210345a988bc96bf31f47df4b538db62d3c0d08487081a05e468e913b088203bc70587f70e822d4c2108da719062d760958b7b0ba201825a9cd1d18fa320a45ecebf183505e67488d9b16a60684286840d0db605e48af8c1a82f300a40d08401140e1cb403290ef19ba05a40bc8c83026622f25a9c6db083e2d7c5ae8d1b1836100440c8fa51bee0eec016853b08a2112c7e2849f07f62d4c2a04d1b9d22366c36d8b5f16ba3dcc39a87410a5620647d280191906104402e811f1ef2336e1f8849f0776259c1de46db9d22366c68d8c1b1bee100489d844b08a211046c48b5f16ba0f6c66d8d5300ce320c7cc8e43003e154429d89070ab2369c6a88a070e6245fc66e823104b62ae42f486db0341354606a8d9b16be2d7468e811720d2071c0d04cdb9b120f6c7488d9b1a36306c200913b08961144220840b16be2d7411c842b0fba3c143b28d511a3a03bc28d8e0b096a06842468cdd038e336c6414d5196be2d740328a07016643bc4848cdd007606e401286011f5e047c78d46a988be1aa268dcd891d2242cc6cd4cdb9112369a640cb4f0341306600f86d1084617b42f382170aa63a22466c54b11992dee20d803f0e821e64003903496b70ec48c64b5988463b623efd0eb0e7a110475490f887670e8c92341a19d2236640d08c190766368407c8b5b16b20ffc1de854d07763f140058c8108221f7c6d1915f2596142c28c8d87009e00a421085f30d421b3487387148767068460c8e911b32002c640841116f61cdc3ee918b1a3602cc4208d871f7601ac6a881f70fbe368c2108029085a1464027850b0e7a1cac75b85a516b62d641ea83d30072154c2b1856108c2119c0e48ec70482085c78383b308a23f148738e530cfe1c621d9c3bf0906151c1d94b7b9d2236640d08f731831) (ReplayFast.packedGroup 6 0x44ec6fb84410a8e12cc89382bf0b0d233662588cd154b1044285891b19661464286842b198632f43ed8b4f0e821efc65b8dfd1b2244c4660811f08aa41f2547cf4d084d2a2610591d0936b2f7448d8cb31fe21cdc3ee8841196e2d3c74889b5197929de28382071969277e10e882110563aa41a7881b0f2a1f8c43682430de645624dad15d1975246e65c8c4b0822246c1ed8cb71d222d3c65d8cbd0a1a19d48af8bdc923732e462584110856416c5ee87dd0e6e3dcc466ce9119751aee21185f31e490da601f927480a30da433c90b71c9e1af402886ba91530b44741485786ce3d8204cc3670131211e0da8038898b131429b463b812602aa165c63b05960a32051c0a322411f661978f2e8f8b150473785c88e1b103c5c1462f8882277a30bc5cf0dce1b1c7378a4f14d615d42bc8a6f0cce27122aec411081e2f62248c10101a10d262c5841d0fb109f61418a20849309b45b741b182b6068e13e81e1034601ac7f08e9104922b245c68b6f172203e47b98ab90e6a1cec57587411c5e364408f8ec103622e8c94b800a849301ac8bf81e10c42183c02485a50aa207f41de83f302aa233c124927684fb07840d1806b016600d400c8fe122fe3a4429580cb1b4e12441a488a904fa246a1a4c3490aba2e5c60a8b9e84fb09f439a86171ee62e3230bcf6f009109f60aa874104fa0124208805d03fa047c4678257031909f63a0803d171a2dbc24683b1082e383c6c4879883473a4413c827d005e2c245648b8d211a1cd43a0861717222d3c5b790311b22068c57546178e8218bc81a449181be03e457842a38da23c520f0c1e120b62a5a13dc6c7258907860178f95154a01242d281550c42183c2a883db0a96291a0adc26d164e0ec46d18b3f10ae07ac150829f04f609e413e815b0e86366c55f82371b22047c0f483f307f2034c5708b2f077a151c7488c811669056e74e87371b462cfc42b81eb02aa0a8414f827904ee08dc2488b3b008e2a241038b1f02b6480c472830511e5056e032802f165d05560f0815b02a907861a4815503d609ec13c88cd02aa2e5c4238a8f005e09e40f58277072e0a8c19e870d0bee185c30786210aa209ec0fe8aaf03c2085c12789b514ee1f14552c26d15252a3e0fe8a96908f07f40fd8a8e85470e5c30e860f04f209dc19e833b021e1ae20aac84702aa0a8c5528a97069205145cb4aa58546080c151827b04f22336721825503c1211e0248155108e09b44668a771526152c4348e9320a5233645488cd12370f6c56148cd809209ec13c80470e7a1cd4754874120a6151c1de83f31d8a006485e821703d1055615181550c42183c5cf802f00921694035891b04b61544466491b82aa2e7c01782a300d63e7c01747bb8a222eba272c21d083a0a4a1a7c40f0b16208440d924910561e543a0821d10da2d34030824323320d3c00084e5075219cc8aa466b881e162c9248741043a21b45a6806104864664335834f000213941d49154854705542fe815505420a7c11b849082ab0a8c552891b02aa157455f415584f209ec0aa87ba923736845cb826d0c4218743078b2716de019c2fb802f171215447b68d970a962ddc35c8b4b0d2e246a3ddd0a10aba2cba151caa504da384c3dd85a500922dbc00f841705463832709caa51592211e42380489c1b073c1494aa59c1a384c54b8a77054642845498aa522461f8a552cb4f1d222a948ae8a9c9c270a8c7684e0d8aba368a6d3caeb15ce0f6c4544da384f609e45978abf04da2c9c0aa90a09b4316942fa8d9b80922cba3ddc6210c1e1eea6ccc10b1f31364e20882929b13162410b927691eb239c17c88f486d73d2421640a189f60dac05086e10c3611a2218c54f086100de0138036937334344dc8d0a9b0f24040f243ad84c23e5c1d64d5586b6094c1d64d4fa3be353c5f380d717f1353e0778e689a974a2c9444cc5a38a33ea0e0ccc5032e07040f04d0583de07c461c4cc5832e005a636c0e301be30f2532c3ff0781262637a86eb1311298e00a81e8937314442868d0890232044532498b81f62f324bec3ef07e214124bdc6ef131525e64bc897b0dd225f2468c9b911a203e495e48d1937223424e0cef3001526f693583d308420eba2bfc6530caa1c522bbc9bd0aee15d42bf89ba937b15dc5348579138120464088c6d149126e607b80e11ce126d64da85710afa15ec4de49b5936a15d42bc89b8936b26d42bf8a6294cb291c530857514c931b62bd8a689807300c4dd8571135d300e2b9857d149123760ff869b11b906d60dc81b495fb06dc57e47f58fea36246014b2387b6210483d91308feb1fd46828d8716462c7c7b68d4f1f32132406a8cc500e631b4059913b006a00ec22084510896009c6a5859d1aaa068456b800a9aab05d4200852b084612040ec83fb09ee390256bc48d106614347cd472995ae1ca26a5c7f51a0a2c746a58c6d1aaa05740054c819f8e4b52590c3d324d610842314b1d816600a487747f58fea3a446a747f580161fd46364a818b3e25a23faca811a960f6c5408d4b003e03bc208851b1b0e2c8458e90491d46320c3ee87db18063c143a087bf1c1e36448bc91311b1a0d540d989052276110425a848908b611d43fa889d01521e7a540cd871f76029464080ef0a36121c0958a8102c2300c3b8913b1e0a3e426c3c00b1b0e1f6c3df87410fba))) (q (q (ReplayFast.packedGroup 6 0x359c63a851b227611043f087f5020a33342468121096a433c7d047e1a27611046b38c750822146c96b8e2f0fc210b27dfd0851ad9397683c8f2e850b0a148128e5c90bf0b1c801485b9aaa2ef242ac85b10aa212c42f866105221b2a2c2c54b0b0a21021e6c40b079a210231bc63708a20efa7dec6651ed53eb67ee88e09ecf105c8bc8d911c1e04a47b34cc5998a1c7a7cbc7b31646428404a8f969f5300a47714c7986ae31e27d3c2e903d13e8e17481011f3740cc0f44f9786aa3d9a56bc1fb15ad3e4610b8b429f1703c40ff804a9ef3162c4ef85ac9eef432c0de4f2581e63c927b0c117022a013419e43c7878a0f1c8ba43cda0f60f327aac33325e13d4e86581469ce7308c6c68bd296d70af4736809103f202ac5b58e730eb53c6678c800a86c704146f8433986c607a2197c339065d3d460fa8110895712ac3ce4f4f9ab215646b54f4d858619827a4c1b717793bce2cc8ef28a67043c2994b89841e46ca292c525171126f601489bc93fb0c4c4fe4d8988423622429c52310a51c3e31a870e8ac710842b149c9880e272279dd25d2321306620b8c189e6314449754497892e3eb2498c3f3126138060fc8e009e5f103c88b47f387621fca796c0f523cd391e0f691268fd704cc0de464b8c960b0c055875b0fd6425c3cb4d558532391a130c261059a35542f84f25825640b25adc48d16b50cbe19781e69e2f01cc20b801f12a13c5609087b29c8b146c7224f1380120692785c32b1cf910c61ff84309e1321647bb4f0197ca038c616494b928e4a644a545a187e616821c5c59905d208241c581e69de70ba410490c89dbb104c00f812b00ba3a3681d8f3a9aaf121c6ab4e859d1a03b47424edb8386397c2f34ed981f23f022bbc6570aed355e2878fc088a7114c6ab4ed78af227b22bbc6530aed3b2602781f3025d300e65a8a6187fe0ef2523cc03148e26dc2bc8a6084af097412b803a8acf0a943698566838b00a40e2856894c7298c0684eb3a27637dc22085471d9212ea71cc1f7043a38e274fc2350b3e07a40f182e304290756033831903ae07547b592ce9d372bdc1ff904308a2112c1de83f520da0bcc1c58d449af735ec7564e939d3a3c1428c869324c23ea2169c86106b90266169809884c30b341308e9a869f0d3c9014e8da3963a1407d8bf89d1319fc3604033852e0a6414a829d053600ca742ce8501d603bc60b4e85a3962fca739c091069a1e5a387c70f115139c62df8f54874f0b3412b83a69cd30b3412b83a49ccf46ac2e246398c7222a2729c0df17cd394600a8ef48387179c0e185ec9c9f38847a94e4b837e005a722c411118210b241fc6930a3220fa71bc51d251938ce1bc80f11c6d38a618289469c47196490d436b8a320dac79b4e1b9ff24572709c48d01d207ec76484b8813306dc04c4da78d4e368e10485c89b4310448d2483f907e2bc26cdca5b14ba1bdc51b45338a6646ea6c4c5611da533162ed8718998710342898af1a19a3ba21c6d1a10859037e74880d501be03e407581bd00862344677838d19962bc467d83ff077a3b440f781cf0a8e085c701819104124742578cccb03ee3ba439e87371d6e1f744208ce518a6104421680b3169e142c57c81c90482091c10e836f19fa39f421085631d4e07621c6c0f901be035407581bd00862344677806b071a331438983db1fc233921c6caf115e61cc4107838d121533063a0858b0f32001c5a644d18a621adc22684d087a3196432b83d08933126480f4cbf8412246a65ec5f5217132ee14d8297029932e616982d5090132de3578209097d32d66ca8b4094d30f0c2ac856514d132ce1f585aa9903121c3498f0098970414106850680ab101402a4c119c36078a5eec34b057d2176080885c97471b1c76d85d907d6154c274845524d52e2624a91be96ef104402e908520912d2e782879d213612e259fc48706d12cee0df910c966b14342439082965f1a4c7648d7e964f14ac6084b1f8a1a121c89a4ae183ee490256fc4ed042e1b142f64add87b63e2a56bc1f10fe92afe7b885c88d3b0bbc115869c8f671ecc6c845058b32101c1fd449f893e1b3c68e850482230444557c1ed02f11c1e3838742822307ac0f78bfd18ce432c0de84010a0e03540888d3b00e644ec2208d3308222b5c6a08b4f1a521684552c3b114ef007c5a9491b83c607940cc82eb1f89233610e90a08db314348af41bd919a07ac48d8cb303de07c40f68bdd197e32d48928cb919761b641ed8cb70052206465e850d037a457236cc91b196623340f581ef17ba32e40f88cbf189610440f68cb5224a32ec552842b037b1f7478288cd03d6449465d8eb101aa1664203891b15be2b7489d8df70882112c25a84bd20da1214243868b05d6400465e85c90d1207940f385e30db206f411b48cd919a32e24dac297046d158e016856307a9233648d8cb3136a23341ed8df7227632dc2a384411d222d3c65d8cbd081a1434243842d0fba3c143bd84b5224e035453b48cd936a100448d8cb3039e233421787e31d6e1cac1208c4b043a33045578e23196d2abe48d8cb3039e233421787e31d6e09044da87db18960874660859f042e1efc2008adf15ba36342a98aaf197a108c4b48e211df6082c8e8849d00b638a2557c9b5123632cc466842f039e1f8c75b82411d2232ec123834b0e561f743bd8f05090e) (ReplayFast.packedGroup 6 0x1cac123882997ba161a393c11117fa1c9c2c9811107fe2a14414820917922a3e01783bb14ef428410b891a905304441ed8bf3105201b4464c3ff077a23242dd89088e4f04445f88bff07fe1c9a50bc28312bd285610b8292939323c469f48ff97fe05745e448cda2ce4612414c1f903da2fc23e3c5f71c69044674881108f5b1dec0d541d3a20e3fa2088c1d31f0a0442397d13b20fa237a319c5f711fd074e03381d28b23167c5a945399082152c90f41d39d22044608881d31a0e316c68583b10816007c39790cc83a7044429c85910c66074c6928d290822167c10390cb037a07c42a581cf001a2d4c00281a70ef21df4704878f1f5e015c120400d801a0fa43e341d383a6007c1d884110e5f167c384c20721962d4c0de41d3a19606f4200859f040e433c28380d503a518ce62f8c631eee102c1ed82070b3e100421587dd0eca348416c81e7033202b22c8c5390e1216443198d2b1a522c046fb8547169518ce7bb87090b2246c4103848d003e0ec401f88410fba1e742c48b528b23317c6348c671eee0ec47e386328a730bdc01782131be2035408281bd0e5e164c25187ad0a722c1462f8d2d0822146421687dd0fb63c1432490f31ff914e624685cf0b4a20a41ed840b10820ec424680410fba1f6c3b2879d0f7e34847d78d8d06a219dc29c8f830b2120a62058c6b07b614643d08a8e8f5b164c203802f1a4a2c4c63190cf1a7e0f6c3d6842f0a26300c69c47ad8fba1f6c3b287411f1a383c16c82171eb1074e42090a10fba085c3b281d31f191cbe6f88105037a084c203802f0e121cbc5828d2b18be087470d8d271bee44ec2a68d95200a3f141fd86a7190e0bac83385fe8e5f1c248d881bd080e0ec42cc8a7718d21c9e1ed90a7039e1f8c39592cd24451c264668d2483a70b647ac4111968e044468381d31a1e342c26fc3db0fea1a6c205842b0fba3a7456b8f7483a7342c62d8d07003e1fd420383db15ba34448158d0d215644ea088cb4713921cbc26f8aff08221004017811103a62c1468a8f510d3637dc89d85470c860dac2d98d2d1d521f8c8ae842d1a4e142c250920b038d074e1ed8411080210ac3ee8e9d03a63d4434d92cd0b65074e208842b0fb61d046c887bf226202546c6864f0fba1dec782801f2176086c10c83b1007e100457d90250342121c2868b3508ae07c42c6858f227637dc220854709661a64414872703a60a040d6411182f234a442081110fba44ec6fb84410a8e421226fcaff1a4a346469d8f5107b63464208840108561f743ed8e9d0e821efc8128d91226234e427384df227611446fb828f0a8e0a0c2d98a13142a285c38487ac95ff317c6318c5d18ce3d4488e869b08023c1474e8ecf0b660fac2a390250a8a3194220850d09651cbe3978fd9160234ac68a8aff1a493f6639788cd20e60f6c7a891b108561f743ed8e9d0e8237f47ec8d46a10b1dec3a780fb1a2541ce00f9098969707c47bc472f98be318c62e8c690e5e319a57fd0c91a5127265a3840720e640ac4e48d151a4a317c693803f0822121c286915d0fba1f8c75b81ed039e091c1bd8d2d041601642f980d5111a2d2a4e4c4072056272442087dd0fb61dec3a08d911c1e047c10b8a890322421457f4eef8f422c7a57fc02f15fe3a6a4e4cc6318ba3194243850d07b621043ee87e31e0a1dec75b90b10b26073c777824718d617cc4e48547035a0c3418784b8a10b07b484b5073a10a42dc6958d15043a37dc2a381ed039e41cc72350b7a10a007c84c90b710821f743ed877b0e82383c10b8a89039e4aaa84ccadd1a3d421662f8c5d18d20f6c858828321092d1e0de90991f6a2d1c6838c5b07b6167c00f90a10f660f3410b81330aa625a46864b479f6a06f487d848d168e34548618d28968f06f48818b4707b603a4205842b21f2167c205842b0fba1f6c74e87410f7e383c6c682170aa625a46a081f51fb12d1e0de9103003e167c3d983db21420f345a3821721ad440e2468c5d2186319a87dcfb5037a3494631801f0f660f6c85083cd0266085c2a98a811a7143e632487daa1e732d469350e39e0a32d47fe50d78aa625a260cc5930be6306286ac9e3009a25d2867c485091e0fec2118d38a1333ed484c90cd9a0e34440ae8c5aa13346c484c8b011a5634546928d2918be432690381f513bd42660de80410762233424690c902ba317484c8c66a193123468f8d47218703a40fa8816a16f2b740f68d1e919b318c4668d3c9f6b045c02c4e8b86ce3a2c11b48859f6a2212858c1ed18b942b60fa8ff98a96073c7fc50ab888203ec58f50a99d22349240bc69b1d651cbe9038825102e1cba84dc4870a1a12e2397c55907b6073c3975097839e4832848c74f0ef6169a842c1cf214e2b743ee80052539420e2ac89cea0fb11441474abf8b322afa83dc1fd03f62fca83cc65724c9415e1069124a08f4b0c5fc48bd80e622f2819c6d11db5409e1fc8ef8a0471254848501f86f6091a80acadd1a79401e1058ffd8a8a110420385070b9603549724f5b81fa3d6a4adc283051e256a2d7c69b0b5e3b2c9154ff98b6606b418782469ddf48841bd8eee9fef120c77f848084eb16640f4427384e609d43904fed8c8e0b1c14641bb8376397a7f2cf4523e93f76099841b01ce40b277fc6431dfd2136246884c9c271a6c7094fd98a9648623f0c50701aa)) (q (ReplayFast.packedGroup 6 0x10ac088849f10821f6c3a088e10fba1d941f68675044e21043f18eb70fba3a742d28c9f03e20f2c0e785851bfe090465185530b12085c4b4449f878610ac0178111044e127c5798cfb18a6007c641888919f2300c67e449f878610ac0888f150cea00bc2008227194216641058059039e045c3978ca3093e1cac91185470b8e172c35785fe893f1004017872f04161664568876b0fc60fb4918842f193e329428586af2276112c2e5849f20d91cbe5688cb7194a48c43ee876507da300c64f442b80ca1cb4085822708561cbc66c442b80ca1cb40858401085641643d1442b80e61f9c0328e4303d61cb408580d50802089c3978c7f16aa102c21587db0f7e1d0411c85a51a7e383c0e98d8d1b3a085c57d81a08fcf0194721872d0216082c3dbc72f02f10a8e54182a2844f089c33a8f95044d1c8e16c8b5e844f0f0c11387230f6e333c42087db0f7e137c1039165189a044400f8c83217636344348ccd042e154c5408cd08f6f089c3918ae302b6102c1e18599041639240328c4d0222007c641851b20fe2b7466687dd21c63342391c22708160f0c391811100ca36643d1c72f0fe91c8e28d907f0fba0f267828e20844f1c8c1e488410fc63adc3ee877b1d3a0f0c0e787a30222146c07787b718ae0f2c0f8854b0a721a646ff858523ba091c12081ad0d1e1634327855b08860d2c13782270f121f523dbc0ef0a3621043ed87bf0fba0ec401f801f11122ddc59190a11b1a320c1398651042e154c2ab8b5d03e2152c29c869923ba1a3c22187e68f4721043ee874f0ef610040e790330fc61cac75b815100ca36645578179048e09042a588290a71169e28d81108793100442087dd0eca3ebc69083510762102c020867701c62cf403987db0f7e1f8c75b877b0e9e3c141e181cf204e0b743d287a30fde1edc2d381110a3647cc1f68443088a44fc1e4864f0aae1f5a2d3c74f0ef61004813815100ca36645578179048e169c7bb91c09577085c0c88b428e4740ec2d2804910821f8c39587dd1e0a0f0c0e78fe70222146c0778c6b0a8e488c03e8abb18b232d47778c5480fb073c42087e50eee1f743bd83b1007e007c8508217151206440d381a90e4608ec03e8166a07721043ee8f0507863f9c088851b1c4140ce07d81ed05063c4c813c1ed0506169a554c10b15511cbe141872ea02b042c6f84645851e1144322854483a7007c0e94c19983204ba803c51b0c5d2abe0f88aae9ffb073c8c74fd9890a0fea5aecb5d1502340a7c6d07f0fb61d045bb90bb190645e4094882d0fe308943c487f09f07108c8194ec39d86427a7bbce9d1e6e0acc7494f5188024092694c4a124f518be659862f25ad32ce34d8cb31a5113fe1e784ff0ba53b9624d8ee49dfb166410492829dcb042477944cf880a125429184cf16ca3ee47af4ea39d6e46525d8cbb1025e0df43fa45e58d661792745c529025d10d60fd869b01ea10d2728c20105d245b2716cd911c1e047c10b8e279ca2034a70dcf5903ce08d41198e1a9c4b40940d04e218f4247ca428c69b0a36462c3ee8f051d3a214270dc0b524dd352e3ee87e51e0a1d3c3bb84bd011a0c3c0b34d49a19605e269fd2cd1ef134b686581a09a27108c77d8e211c591a8e0f68d12835700240d5449f8b46432c103891b05d61a8c745849e9a5707ec9024d298d363bf2689c0ed1a25349e21191131dc9349610b8e9a96a3108c33d8b509a2b03d471b4c6b8b32401a62fc4070b32389a62dc01f190646d42118c3697630de45d84c018d9a2fd63509074979311046d44b59a0763cb25a8c423222238941fd4b47888241a259ac19717792c160f682830d2e0c82547c2d923f11c9e34591e2857f1f6c3a087dd0eca37c40828ca319fa007c73a4041808241aa088ce9102221c9c5fa8b05057e317c6928a8f1a5207f46d58da10b1214642868d2d1a4e08b45ac4a8f8e4e2a3c6924b058e4e34ac088872717ea051469490a90e4e2a3e0888bf5057e317c1ff8411160a00bc1de8af70a9a40147e2915f0a3234b42fc86a125350afe74882be950b078c53fc32b1de90afe3938a7f1a56317c683841102222fd45428d290b3e07bc6928ff11da2073c2a58af10e7a085c10d850d1d523adc3c0872b1a4e16cc1238ff912d20afc2a98582950b1c9c0888bf514fe34ac6928b05005e2bdc1ff844108960ef40a4906d1a4e2a0e2118e2094ff1c9c0888bf51a0e2e1462f49758bea2cd247fc2ed1a391f1e8138b588e4f044439387c711fe102c74889750b4229fc1ed87131a762a0c7b980f90e6a3a8c8da850d08463502541c22d1a7617dc92d8d4903d607e428c81791fe6455c6a54a7fa15e319a4bac1110e4e23fc1ff85f515ee0ef4321844b0a9a08141168ff516be06fc95147c79792007c1ed8a7f15062a1447f85cf047200bc4ba8bfd0b4221042a590bb079a1f743f1855303661dec3958f9703a2161c32f82b9180206b43e381eb20f60fbc54749759d222a141ff85f515ee0ef4321844b0a9a18944ba8b35841e2c4e35390b892eb2fcc147811d1d0a4aa2464c9e31192083c9788e8512e923fe74888ff1626007c8599014962742cc6314b018d9a1c6a57fc2eb03cd2bee2a98a808713047c10b83888e4f1c9c57d8e912166342a57dcb510e4f04443938bc91d222fc40f88bf907b62104850854b039e14e43f1869b1d6e) (q (ReplayFast.packedGroup 6 0x15648bd858b15ba488c58b85d3004600840e88c788867057403e84331d223022219c15d00fa10cc26bce91187110ce0e783db1082152c0f885390fba1f8c74e877b1d6e1cac7fc85ad035a091c2c3858f0c520ad437b881e8853100c2c985f5045a08147fd91d1197a22e431e81bf033206721f3c40b0e861f043ee8428868f14d4844429180d610ca0d9c53509ad0676116868116a2358a0aec40b07b61dcc0ae83c30c0606cc0ce829100fa0f6c7488713009208c68bf81d715e60094009822d04623d745408dfb04b64992118d271046106760ae860307ce054400f82911d220f6c389804907862bcc059806b22fe2c9c012889d1c7e1094483864f0ab606743c28af70882112c7f6846911be240c15b80930c761d6c3cb8347150205245dd478595e6004c0088deb17823f745408d0302761a720cecaf3002637945d98af720862a0410285990456246c91b819c8c070a4474883db0e2601240ae807d08160f0c3018111211e328c6508ad115ee0ffc228844b077a03ac8368975023a256c63f460387b605743898e910522180c024807d078601ac219917f03ae2bcc012806b016649bc56c85a1150208bc95882308c0701246568ca3164e2bdc6548441029113065b08178886717d411682051eba1a0413381bf071e0e8c71a85e908461a1437042919d220a44859815d09822bdc219859308160f6c3b9871300922cdc83b81eb03f229dc3fa44c188160f6c3b98713216635c2219c40b07b61dcc2608d7285233a448d18ae2836704441ed801f19061c4c01e840b076221048508b23079a1f6c0d986510aae1d041398f6722f20a4411287870f0a1fbc22d860308661f443cc415d87b60f0c85387dd0e6e0574756811082bb0f6c8538add0fba1cdc022801902ba20b45718af380d63a02571cff11ee631ca383c7071b212aee03980e1011508c6118838f016601ac77a82af05de046c0c34a81847206c43984a139e1e49bc34e4a0789323a62178c20505e2361a444c49b0a65023614180f7011921a6874901a905b476406f42df8d360b7c6d2482980e6038c782874f0eca12ec043808b1f5e348415b809101560a0c7438308835f1cd4211801f0e821efc02f8d91042e047c2f581af1ec91fc677887e7a5b2034a3dbc7351ee51aee2c986ba8f4707bc399c5191b411cbe24689d700e60b646a94661894a1e8a13ac2d9032209d22c2c4a50b2630021c4c01f0e821efc02f83891b21137e28c842d0fba0dac7c48e9286ff306460542bf832e490c94742bb9a8a189203ece9100f90a060a9808680fb0f6c03e426f890e14347a5915c844f1e040d6407da0b6089c03e826f078631cc0e78401099204441408ca106c631fc0f68283231e03b43c6877b1e264242140c8410a961f743bd90cb1c8e31fa137c22704de0a0462580670b9a1eda140c26f080201f4113840b0786281c088907f0fba1d3c3bd8281044e0d8c20583c30802281c088907f0fba3c1428d82bb0fea03d4141913b08a211041478e0b1c6e284c7458c748577089c1b1840b07861004503811120fe1f8c3958eb70fba3c1428d81cf231e03bc77781a120560aec642428188020a0463b42bba446151c6354281839e0a02137c401044e0f0c26481110112416426f40898a96146c42087e30e563adc3ee877b1d3a07c40e78f3701de14e46ff8585048e06b42c391dd0d321a3c2c6864f06fe09bc22187330cc101f6044840100fa0aec3f385cd07861cbc0888089080201f415d87e7003e2b746b98841039e1f8c15f8eb7231e36723f3cde5111241646b842bb80fa0224397822705761f9c2e68227011201f415d84010fe11f9e20083c302221fc48158d6f1082073c3f18eb70fcd1fc68128dde85770f0c39782bb022101f604483c30e5e044400f822708162ddc83f8c8315ba1f6c3df8d8d2262154c327855b00fa08e462587f10b9a05e23f8c7db0e82383c09488690fe244fa03ec3c302221f8c75b87dd1e0a007c56e882900fa2a046be407d839e463c6a480ef0a3631ac2a3807c90530f0c08887e30fb61d0470782171d6e007c56e8829105a2a0689d844110d20d8c3fa48698fb600fc00f83b104e603bc3a0851b1a9602a47b3482d950235da414c3c3022210040e787e7a31e03fa044c3c30e5e007c1e6855b164621043ee877b0e9e04443d98125025242ec3ed8add19061f9c11c80888fcf10041e1872f10821f8c75b801f079a2b7408882270fce20a491481cf22a6432c6ce482987861cbc00f83cd0ab621043f18eb70fba1dec3a78e9d02221ecc0928129164642ec3ed8add1906089c41481f1011120a66ff85890c5635bc7fc80fe8fcf21043ee8e9d1e0a0f0c0888227200e146c3f380d5020a1fd40f8854b0f4247723f3c3c3022216947cc850703d61f9c2fe80ef21a91f9e42087dd1d3a3c148038401003e320c11380ffa1963892034c0ff00d23e6226fd0cb09bd1e8e1798e2c8e5f13241134281a19640cc0bc41a9839e40ca044c6510e82007c01f83b10a9609cc1128f670f0e02a414081d10fde06a4004882d0111027e04f8532844f3a44113449f83da0a0c841442b8b32307c55f42278786089c21581110cea127c66588410fb61d044708c72893f0f0c2158111044e127c39788410fc63adc3ee877b1d3a07c42a581cf1bfe463c0d382410b122aec66c472f8786) (ReplayFast.packedGroup 6 0x10cc25186cd0d42002c76d83790506391c68e877f05b23bac18d443398c2325464b851101de327429b838112ee27a451b8f55122110be6308c95192e14442f985bb193a14dc4d1838113ba0eb616683ac87cf41bc1fd43cd80162ec49098d08824700840918c99079717341dcc02117a1048e0108c9918e200845e881eb0a0e03547218c9515922b3403281ed18c2002c86584a318a2327428e83811806325c1f681230ec50dfe1528e5f16310d561fe902485730fe41c4415d83ee012c39d8e2f0e7a3aa40ae82de850b03f43fa4231880628ca111c6990a9216aa0e8c50d24c505767c4922481a306ec0e28038812b040417680ce80fb16641424021844600840688231012a12a4530854d15ee0ffc2fa801f0b4a01241ed807d21420f3448482170aa601ac2f488c90caa07ac7e286791979025615c823101a2008453085470b260ffc00f822309521694024815d07b601f4591884121420f3422a87e30fb6085c2a9855b0e561d046c8811f012a0d541bf83b900da242448285f30a6e13c40e843b994c2151c57b80b30772161c0e78a8d196a302a1dcc15108aa196c32584811196227429585350b72061462189370dee24ca1bfc22310821f8c3958b2308aa00840ae83db00fa0f0c28585190a36044405984810cb6161c0e7837e8573008411880d1003e0f6c1e18c8302220a4406883db0446427c3ed87411b22047c00f8fe900421694024815d00fa298457b854d08822c7c15c80d5151a2f7c7e284a501f6033c17687f48573088c01f83db1d8614341f38f05090e008457b8441096619b45308547213e1f6c3df8d8d0aae44c422b86510e82383c10b8d91023e007c7f487e30e562b742d2804902ba01f40e785870fa6189c3eb8a731d3629ea118c0210446034400f8add0b4a01240ae83db00fa102c1e18ab315ee08c462082b9181e2c9c088904916ee23043ed811f17da1d046928e0e8573088c00f8add02ba01f455980210b4a012480283ff039e210485087dd042e1d3c3bd9033197e3072118c07d1566169402483c309b22ae4212904317d90346111802102ba0f6c03e83c3046203442d2804914f2300c5ea40d187fe169402480d114f2298457b854d08823f1458f89751315034684f87e30e561f743bd8f05090e143457b8441163e12cc34580d514c215342a38af70b2616940248a7917963f140e78e4701de038c2c38bcd02222f1c05990430b0a0bb42528bdb0d12034406786f70bbe3c3c0b78171146d0a161049156846300840ae807d078629842b28bd900422bdc2208a610a8e088c1ed855915ba429c52480030fba1f8c2dd85b90e9e1cac4f08a4b244608c40cf84b1011508c61ed855915ba488c5218019039211d401c4225a0da0ee2111c2230042089400f85a5009205741ed807d078608c40888c831d222a846018c36846301f40ae801f0b4a01241ed8e911542298457b8c030a9a30dc7e28231085e1f6c3a08fe90cc22f9a118c50b0a2630f42f986a10d9a242438d816f11690896111801f02ba01f456e86028447057403e80899d222f4a010c433004202220e8c4230a120fe42f8408980fa05740448bd7003e2b74622840b0786210459187dd0fc61f6c22a876510161d046c8811f03a2044428d886f24fe2fac61f84a11a52108c2848c470d8a4ba426041d182ba01f45eb801f15ba311402484a9046102260ae807d155601241ed83c3181a073c42087e30fb61cac3a087bf17ae007c6fe90a1164636446c68c45042e11542a9859f12d230fc93f84e71fd204445f580b30cc2008c2a385870cb6120423f8535076e023c3008e63050a293a011c3bf05ea3f12010c4330042088c15c801f07b642ec044854b10821f7401187db0f7e36342ad87b306aa08943c387ef10962c8c04a8651007e1d043f1872b0ef63c1420583b10a3649fc7c6845b0c0a12247cb879d0966074434985a90b0e44f40d642b9857210cc0108089078604440d884a900fa08c215cc4330042088c00f83db2176085c3d9811f0a9621043ee808900461f6c3a087e30e561dec3b2815d00fa102c1e184d703a216842c382b90cbe06b462481eb03f63b040f28c1d02220ba44378bec8447152c42087dd0112008c0ae807d07862f643b284a9036208c4116859f0222146c21a8bcd04022d840f288fd178d008e42087db0f7e1f8c41a87dd1d3a0f6c205855922f6162c56e84e324d24b7458b85d300461a3c1ab86cb10ce088a010c4330112152c42087db0f7e1f8c395815d07b601f40108a871516303c2cf8bcb007e007c3d990bb164636341aa82170aa6155c2ad822512d23e5c3c48c0b03a23b0c22b85870b1e19743ea408990821f8c3958eb70fba1dec74e854b07b6073c0f880891ff2161c120853917ba091a010c15d00fa0f2c5438a8b0041135e42087db0f7e08e40ae83db00fa2ab45588bd91b1a156c7cb443382ba01f426b8433047205741ed807d078621042a587e30fb61cac3a087bf0b02180c7488a9d15362a7c118859f17a639cc0888c5b0ab63d9c2fb81d1187a197c2c346039d2230ea2c0c8410fc61cac41a87dd1d3a1f6c2a583db081615642c58add20a649a42c084e30ba600040fd86270ce61ba442a869e89c721043ed87bf0fc620d41ed840b0ab2162c56e90130ba6138c00040218a9621043ed87bf0fc61cac41a83db0816)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192c3288e910412169402483ff11d2196c54a8b790f462e2a32dc5e314c208242c992d31c3519460e78e9102223a1408e88af114617cc1d68bb11155192e2088c051d7e18f67488d5a8c532de47228ae88927169402485f5045a081434090791fea06fc71a85e91f9a1a142f1906c874b10446ad8493198d0a6614c83a489e30ffc53085e312ea41b20cecfe7033910d621a8db48967085c391442f823e447a1e5ceb71f950a6e14180f709e10676748819c852b07e431e419d879600a440c819d07960ffc1dd80291dc60ef42a6842107a2158c2c9846f15f2076414d8295052e0b1c166846b07ce3bfc0a7818902361a9c2c98f810d0e082419e43cb824606742c983cb1ab230845b78b7303de073c023873d0f0229842f1854720da380c72381910a92002a1e5c123033a0ffc2c985a500920f2c6458c231ab62de42088ff103de073c76887730e7a085c3c083bd0a8e12cc0d682831b090f2e2d28049085e02cc530852b0a9e15340688e23079510be2d28049024606747998629085e29842f18af70a8e41b422086471fe21cdc3ee8b830c961a9c8ae8dc30be60e6c29a8b008c973fc439b87dd0e7a1e048ae8e470341191e0a48d5c8c7b07bc3fa442f8246067431485a500920ffc0a88c25180a073c243915d0fba298457b844108ae20a4609842f17c518a654a8b2b158a2df4313c1ef0a1a3682302cfbb1f0e158c70c419d834601ac7f1819c8bc7112c57b419d8bea0ffc2c9822d040a3d7402d8cbd04ce06fc0cc819d0e0217a22efc0b321a1171e0eb885f1fae29922c3c0f90ab516161ff828f0c8e16062a783c08ab70a0c8978e011fca1ce22abc2831c8e1d4c045454984122bfa29cc1b503b11426378898489e33c4c04544d781f60dec34b8f1f0f622c1226ac51723c9130620b801f09ad12de3248eba81d303a45f2449d88060a3c32386b309a910ce09587ea8523007c6bd41239d22048a13ac141106d09862878c348247048c01082611aca1734616827519de32541e19031052109d6010812304c2359464a801f0b9a30b41e183ff2056372c13a8d7505230a44697427583f22d84005412384c2048c219849d07860a441308123086606c400f803f076212dc8ef80450e6a1ce43a08e091c1e085c2608275037913063a08021206213c45778c02896f098409184330362007c20b802101f23dcc8168735023e1d047078217096e35ec5868e9a896f1d04707821707fe40ac0108b931d35127600f803f00420ec47b987350e721d0470784b7093a332225bc2171c1209d60398d2104ea1c9224ecb3303620ffc8158d67090e12742878a61025e2bdc2a685851f8910ce091843300420f0c2e684b705222fda25bc0210b9a0ffc00f841701de27645f2902b185e2d1c57b443384c2048c2d28433004212dc7f38d08896f008420b801f0982002c07d83ff13b233248158d67090e144409590350e861d1c782874f0ef61dd4530913b02c6151c2208283096e022c18981aa89e3007c010903511c233c226bc1211109130680a83631a12276466441238982169409184d70b26008400581f901fa010c141820500b60a3c462894700d6047226bc26103620ffc2d281230b26008426085f51712083c85c85c7193a2b3434580f91ee61cec7178f1f196a325a260c261004231c224ed0ed0773110457b4261804209840e783b91c922e3c5c6849d003e130400581ed050601946018df71a5e372c2a390351c3e06b2260c021202a0d8c2608d2f19de1da43a388e089832e3c5c6901506c634bc6778c0307da372a1dcc49d04720ee4130802103de130400580f709ad130601081cf171e2e3400f8417007e164c1d882090526085c0f1891b22ae06445328cef0a8e01cc39442618982016472484c307fe127400f841700420ec41e18a612276019422581cf04c2002c08b84f108ae1d0a278c3ff2056007c010866120da2c3481a8b9284c329842a68e4900ca44ec02c84c304160ffc2c984a306c613c47e2891b0d4e0bac11a82330b92079c2b480b50bc6004c01c82611fda3d82278cb5315dd138e0f185c703224152260c49d04720ee42c980210982002c0f980fd09af012c39e878114c2151c72344c18412073c0f78ff10e6a1d04707821703c60644701854714c112ce104890b03c6064400981bf032e380c05a857b0ae200e40ba89ee89631d0c3bd8e46894b0e0428e8a36893b0ffc24e85a5024600845308af70a8e153c2a6844b15922b343128ff10e7a1e04723800b04122c4a24ec3ff0be605542d281230b26008453083bb0b7632545668c9d03de3b4421a82171236002a22dc2ab0532009c03d90c08867048c1dcc3ff004230b454b8c07153210cc1dc800b039e10d461a84570e86383c6c88217023e1aec6178ab91d362f9222bc74f0ef640ca21ac1cf01f6407c1bd8f2116090ee62198021180e164c00f84170762073c1048a15077110ce0108c07086607b4005443383d600841ff8c2d152e301c54c8593003e0ec44748c35039e0ee410b8e0f0e923adc122836f07022fdc1de83bb180615347e28c2f0d4e0bac55c834102022f92217c10120de3bca1e5c3ff168232d4541849d241d0ee6616915717ca3c0424688bc8247008464c83cb0772048c0108c711fce008464a8acd1592164c1e18c6101de37dc89d8c030a8e15347e281cf085e) (ReplayFast.packedGroup 6 0x1f4a46fc3ef239d236e0758e5c91ab297c1af8e6f11a70c3c6cd48cb9cde0a5c53e8304919307bc4fa48c5a1a6123c67747b38f66002a45ec7c513e922e660e8c3b0d2e22d607d826e915703f4137485b8d8e1b9c42d8217202a229242dc6e701fe4054005837b115646f442d8a40915727ec1af89f6914b101c105859918be17245af867f1cd5228e52f835f146d227664f85190719224e6bc8c411bc21e8c654488588061adc087820f23a63eaa134c06b04d224923d9c6970f65219e425800a90ab3f448de8b5e84d301ac373835f0dba39bc8de86090ca2199c134484b81fa1a5c6ab46cb82fa141231fc9ad15ea2712282c9e902f728640cf89b2812b02541098c8723a6141204ac0ff10960d7c420868502f606140b781810c7e19cc53086cb0a9a388c83780951fed210631b88a8854b03fc4208a6d0dc60a9414b81d91f3d210607f830f1081212e41b88470ca60ffc2f186372022368a423c0ff14da1b8c2a086dd054a0a5c34181d920021d8421248418cf611cc57b483787fe083c5dc482d9956143465246fb8b2620b437d86f314dd20b62c98a410dde28f235ec101019d0ca633f83290d791bc63788c2e8cf3373c2878dd48a132604284897082ff05fc491430f8dc61b7414b86091d0505fe47d830f11c905ee0bd817f0cf120a6294920a89830fd45df40dd81ba1302311c51d25d110ae201842a88a7188c22947d38c361f4a380c6e70e0103a632a80e8903f17dc927481188163cca2a4c5a30a91179620185e48497092c7a4441988322e8a26dc40d09b51fbe01f8cc08fd7173c5344617a4ee246a30ac4d90c2d107e601841e88a7185422947d583e638ca266c3f909991f4e3088d448fa303fc4b447c1804e211a1a4c03f06911ed66db8ce50c92322a04ec48110220274725434383420d0c00547b381fa3f02305c60b0c321af23cbc1a1001629d46c244c7898e14da3c4c06d12211c8e06f87228f0f0444691478587260e8405991008eff02d433291008ee702cc24047639ab231bc1d28d06850b30141428d5a8e47308c0718be28c8f356460286471ab50c161bd8304887b10f4051426b915246ac13540a3814611a21a0c3410e021c8c9598d308eb710cc94a8c608ea7108401483d90ac6224a393c6a705ce0cf2339ca5b0ce629721e8c4210ac600ae1e8802a86830d046eb8d368e47145c2878d2e8e03147c47885131a711bc65f28c2d0db62f42365c6cb01be3c02365c6bb0a32144c7308e528d7731b406f8bee8d3f1a7c28785191acd1a7e6b785131ac905964dc851502c919e633c89108d0b248449286e9124519ee52f8a5d0dda28da33cc9250dd6248a015c02b1a9a0ac2339c6e914bd197e32f88fa8cc33d5c005465f92421bc4492465d918e495c469465b915622cc18988a48ca3248c49086f711f50c2e185804e860b289c5068305147d192e0238c348c7f25e44c4897b130d0f6632c83d88c530dec51b42ff85fe286c51642ff85fe0c3c1828a2485ff27fc17f8a0889f73e3c8e184fb038517d63da8a2105f228ba1c2c38511ea0bfc18788da81cb039400540e98c7e395a072c0e501d230b2130cc2d04c230ba2dec5bd0cf639aa2f9c30712aa38a44a445c78da214b438e459394be296c3788a36861703dc07d8c3c86030c2c4ed89fd141e0c04514430b86de0c2c4ed43438a2a143468c43419bc62722162c34306820b1472a45778412002a262c45509d10eb610483ff12360eea1aec4110e82200c56f911e833b0b1c0ec415fa06e3fc208cc06d0c0903fe74880ff033a046413683ac8233131407f802902323b140af411981fe0ffc1dd80291dc6067408c846f06ba002c07f842107a200a477183ff077a15341dd819d1f762be403685c704b2097c0d18cbd11aa19fc77f44c58b2603fc210802907fe3b14262900086bb3a440ce80ff06ba169402483ac89e3073c8c78eed231513ae208812b0a2a13aa1d6c593080e3e0421084c51f6a10841e883ac898b0ef41e8906e897f000c81644a383de3682249ca4d225a317221ac0f30a3610a62068ff286bb03fc0148ee308ce10841e88d890b4a01240ce83ff07760ef47e2864308de3eec57c806d049a0bc442c415f81fe067421083d100523b8c1ff83bb09e211bc0368fba824732ec1ae40ff833a048c07f8b6f16e6057c1d6819d01fe057c10584070b9a002c0918d5903da2dbc5308e910bc636b425f843482bf048c6918b7316de322461084291ab201b40af865b0015057e0f781cf02460de4078804b0e7a1cd439d8eb70e821dd480f823f1b6a085c35d8daf025640d40af8019014a00d2214c12316de17d4214822d040a36b47fa80f3211a06fc39d8e351c5e108c64387271b5d03fe091864b00b2035407f8ac50b4a012489d8e91180611046458a75191903fe325819d024603fc1b19197022216940248629075b128c10584070b2644ec53085e3123641b411a82330a921a9c17580b50026172401c83ad257d03fe0ce84930c96048c328805901aa082c20381110b4a01242c9913b14c23a442f18441022e18ac25f83ab176213146f189dd03da361453a80fe897f17cc25f86a120da0a7415681d90aed1946595805901aa1694024913b1d22300c2208d5b14ea3572325c493033a04442d28049024601b43258c6f158a2f3c0e781ef1c66196c63d464b8222)) (q (ReplayFast.packedGroup 6 0x7c42a585b3104238240c08d3102f6432c678916f192d033e6ea8dcb1ace374c06781a10d36073c2a589c314ce217c13e417b82f6359a067cdd31b96359c0678181955205ee61780d18a96073c0f88ee91c063b4439a80090322085c7048ef505b20ba480e8cf0819f374c2a58d67039e07c46e58d31019e30bc079919b1c063b4439a80090322085c7048ef505d20b647e18cf0819f359c20081cf1ba607c42d08df7015a325c6c4853f1b5e105c00f8f91052502560b9809107fe1b9c07f853702a2033c36380951cde2984059854d0a9e0eec527893d08e611ac5378a57058618ec3af87cb07ba18541e180d0812b02441ff86e701fe060404a800b02f61b8c7e8854106be0a5c2e19003060a17d49048d64812b03fc37381730a6e05ec371829f012905ee37381730a6e0ffc1dd847302f5060606781730dce14dc07f818106be0c3c1ca41818dce14dc0c0817a819f1b9c0b9850b012203fc6e784870306033c34580ff1db230ca0c1c6e702e603fc0488dcf173e14dc0c18d6b012a1b9c0b985370a160244005869706f628fc0c2825e8307024407f8fd5106e219c61941739d2203fc37381730122060c36382fd0d3e0d040ce8e6f0b82216c37388c904c1067634f832707fe1b9c07f820900160dec36e835f14e2166437a85c311e229ba0c1c0ff02e602446b58dcf0cf2121c0c1819d1866067c2df8df6833f060c07f8d6b0dce390c28380651a6a23a419a84a4833b1a2c07f86791b9e07bc59c418381fe09720b9c5cd1d2203fc37381730d8e0bf4134834082e703fc0b980911866373c33c848701fe373c3458183228634d20c1c06b122105ce11c81b101220ffc37380ff030608447ea85c902e6145c1a08b0d099905ce2e2854f07fe1b9c3e28173115219ca0c1c239036203fc0c186c7033e0bf410986550339084e3738a710df21bd4520830d14dd067e0c186c701220ffc37380ff05fa098441b800b03f2067a0c1c0ff01222e8411c81b10306067622683ff2292456a0c1c09101fe30cc6e78679090e0c9c10787b283031b1c373842882b330a41c68d608123056437381810122033e6fb85bf1c86141c0be84c68123060437382d1030203fc37381591cde024406786c7124a05f40c18985127a161403f8a22819f02440c081590d16033c29880ff04a20a541354091830203fc37381591cde033c1ff86b70d4e084c3638925085202440c2817d03061424520893d00fe288c19b88bd047608f44fd863f036e0672109c0210b4a012407f82650cb2195c9358b86830303fc37381591cde033c28982fd12221b1c0c080650516144c1098df113d20cd41a641818a26033c0c08788851723a41d586291a21060674880ff0a26033c0ac86e71cde244417e86c703021a2c206826b052a46920c0c5a500921a9c0c0865304cb178c8368a6083031bec19a8331030225dc50c807f1271056607f851302b21b1c17e80cf0dce0b4437380ff085205ec1af884684bf1b9c1528f9f1aaa406212ec6e704bd056628986e701fe056416880ff0a2609740ac82650a621b9c07f828b02f646f4452428b88e644ea132c0ff0a2609740ac832703d614c4128425d9d22144c37380ff04ba14dc12fca5d05fa05cc374884114b509762d280490dce02520bdca6d030a1a120acc3ff0dce297417e81730dd2296c31c85811151033e067851301fe0564363817b05f9067e10288bc82f71b9c1684159819e099437380ff02f639bc1688513122205640cf86e71072396450c82d7089a24e40418a5282b3144c48885a500921b9c0ac819f8df6097412f89e913660a2c0cf41598c1639dc3458653107218d472c870f0c4a286416b8a370cfe24e451582f91a3e05646ce417b81fe033c28986e702f60b46748853682f71b9c17e81730d8a19cc168817b07050c3631c88a90a9e456a067c0cf0d8e11e217ec6e711a902460c28a4102fa26143738091061a0bf45118a310c820ca223cc0ff04d110a6187883908f211cc511893d010629521cac3ff0dce03fc53683950d0505ce3738172872b3f8c21240cf840a033a128c40d0a2603fc8d288b882f71b9c488825d02e7234c33d40cf84ca144c2d2804901fe033c29883ff0dce1f1419386b313d224447fd854d02e60e3c145913702f505ce48886e70b26194c41c8e791e521b2c7be40cf81fe09947ea83ff0dce1f14193868b04d63fec1ff8513064e1b9c128854f0b7a39ac0b983f50cfe033a135cc3b116a3072067c42901aa033c66f41738dce05c40b9826b0cbd094637389111ff639ac33f8b5f04a209342c988390a090c9e1ff8bb884cb3a4413283ff0dce03fc10787c50a6e144c488820f13d21b9c1a6839504a20e0c339832716bd0e0e4548e590a9e17121a6c5130dce19ec2c98e79107205ea0cfc19f143105660ac826e84cb03fc442823905ee0ffc373820f0f8a0e5c363851304ca2494048ca4102a2060c0b8893d133e0af41a680911cb60e0a442c40d0a2603fc0108fd5110a3f8c614488581fe0084442915f1fc636ea478c54f1151232e0778d6e9147100c35b820f230e474c73d46dd8dce1b72132c6e71146297c1b78e6f237a366c73382648dbb29043718fd10a82232a341c5410dba1a0c1fd44198fc61f6c41a8803083118a63148d1e8fdb07bc750445d8fda1172474c3ab176228da3e9d253002a) (ReplayFast.packedGroup 6 0x327416a8cf681370efc2a3801101663a4406781f1013605f423d84830c6e154430f853f014505f62858535186a37440e78487008e43b439e8083044d026e1df801101663a4449a803108f6120c0ce8f930f8224ec0ba8579125900c629a8c351ba203e444f817d1255004600880310576033c04d81ca857710041dd83bd0c0a346a0e5c4011d220ef42a38c611a5e106c24380af1a6a07c419a40af8802072a04dc011080200c41dd83bd019e02bc04d8af908de49ac29d80ac813700442008031077a00a45908011080200c428383bb019e11b47488401077611041de8547005202b4193853b1ef604ac04d8995133a15d44cc40af88020eec22583bd0c8600a4136804d06522be4057846f137a49ac77180170cae14ec71e82bb00f50ca60f58e9108020eec22083bd0a8e07240568d890a7649ac769846b08120c9c0959065043a373c077851112ed0c9e1938c94854b152c6fa4031819e004489d8df7006200dc48f82a508ee11b42398f0f007632e43e081d8854b24242ba892080633a4401887871a5e31842438ab9037a432c00581f50d3603ec7594031a27607c4018421182561fe2018c4411d2237dc2a3844b080202b429f853b01460a946d68031039e26bc4d883c5137500c674884411bee151c1528c95025614ec29f86210c26112c22880311ef60844283809b131d0a961948326842307246d68c950826007c14984e5042e373c36b85e9040e385c1b2800b1cd20caa008c21117ee033c0088e91185a14441a7806d054a3eea108ce91069e11040fb8011019e0d7c69b8d2f090e03e402390ed0e76142c71791d505be1a2c005806d1f76233c457847704210d7e1a7844103ee004406782fd01d6011c39a87390e823d140368c951f7640d40529040869f0044036814d87760fbc1df8605121d00460678e91002211041a7835f03e2053417e8ee907c62c2c3c38c610e7a1ce400f8ed1039e0a2c07c8eb70f023d148168219048e00245b5808686bf2fdc6108bd1069b007c6c042fd890e03cc28890ea829b00f477487350e76476c717916b0f0d004674880cf077e0eec1f783f107e601b41a6837f006e17ac86f806d002200940a682fd0fce033201bce5f037600da1a7cc2d1b5a34bc1488c94869b151c74885650fd2242443b8875123e07c41a684871b1e34d46d983c719350d3661681451b9d0cde768828b042e06447d343358fde4b52199c34112210cae095837913250ca609587f900160cac8658003003e36a4671432798c20c9c3ff87f70ff61e047048f4507da1a8c19443318e861d3c3bd86a2865741a406a80f5220a141a194c00b21963142193c59518c10c3e005830d81ee156a182ce0f20120f3a17ec75b022a353c45042f987760efc1f78f931da50b5607384b684bf0b247f68038833b005421e40cf819e06740978d7704be0b5439684c900ca0e7c6cc80d5199a390c6b781a1091a07ac40b42d59aee3a442008d0d18ea0eec22083bd0a8e10446b781650fc2462c0f587dd1196477212fc1b11816097c63a80211aba07f42a58f6f028a368439e8d790a163aa421087610b660b4476982d50d160e84662425f9816097c686427d881e3afa12fc1fd1b560f8c3388e911add06760ce825f00ca36640d088cd04f9097e067819d04be37b45cb8c3f004236fc6538bb70b42073c2518ed108fa142c10b8deb0842362416880b30bda19943668fc50905057607e815c85af1c7c1f790e685a310842cf8d8907a23b4c2b38ebc84bf008405985a104be0984136876103e2152c0c48aa71546310c7bc85351882158c6c481d90cca0e842418fdb0e39062620884a31da23fc4145850b042e1cd4002819103c607a43a0805d042a0cac08f8323031109862088021184a370c29a8ed11fe20a2c10b8735000a06440f181e90e82017410a832b023e43c212fc5a117aa32ac56a8c8d15a614d40148ed10516051410b81911952078c7718d89042a11841cd82519daa3cea0cec19d019e09446a080211b7e329c20080ad1d2236246ef825f1bd50946067819d080237dc2a3825118ca044458a80ad1b1207c47bc8d4284a33a4412882d10a363a4464f8ba71bee151c20080ad1b1207c47bc826085a337dc2a38e912276100405685a11b1214ec29f826124d6281423781eb20422be2152c47512210676067819d187e35047488ddf0a36329c0cfc41122bd06760678e91033a0a941688145033d0b466a1851b1bc10a9615281f1071a3104161c54b14090a961f18dab258106760678e9102320672145c1f7039e428a144d2250f0606b213ec28311c9084e3f182130fb509ae0d58f3c84d308749164261995237842088e4511f234b4680425f8a3608748ac8e450fc633fc75b91951a9109460888811004236dc6df8c8d11f2068472290cb19cd08f668d83ba84270d3c75b88350cd50846199871e833f4b0c61b419d822200846db8c250b4e07dc079919b0ce21cf41f083e31d5243f487541838b16087420e8ae11c7215cc2ea417b8e7a1cec7548e2f1751033e74880cf1b96359c6e9817b0802060c0d09207104a3d143be81a88307374c2c58dcb1ace07c40e7854b20a63aa410390cb1c86223444589a721a61e6c018884283031d2c1a4417b9ba6051461740cf819e37546e58d671ba605ec0d08e4d039e152c4db8289050628720bdc68b1ace))) (q (q (ReplayFast.packedGroup 6 0x2245cb80cf053630e48ae87db0e8214345eb8c4701661d8429a893905a205e407d8a750882020c1df91b714310b466238535016624e455582f70736094451b8c451cda2d8a14dc96d1bce0a6c2518ca085373284285876103920a6c0bc81f3038a379495083e4838b02cc28580291dc6362416884610742199424181c51e750a6e3b081c919422eb41cd825108fa3792128c0291dc6362423082508187110414d40899d22030c0448011019e100489d844b1bee02b4220853f01460bf4088903900421f743f187db1e0a3a743bd8eb7062e0b548568d84862f081c865850701aa382c3da42fd880202b431086131bee28e489d872d099201940598f9f021600d47878fed036a393401281d9052e0b3475388231e36013c37085f51482264c2738a3481873a440448401077a0eec3218011019e030c2a881598a7649ac235846d029b291452c857514b5030e20083bd0a8e0aec032850d0a2a2c3c63180af169634f2044c011019e103404480c3029a044428a903900421f6c3a0880303e201b45e788cf025635b410a88bf02b20bdc0a38e1705d2360c4798c230bde384216ac0ef14e906760368fbb00da06dc0bec17d0f11030e0448011019e1034061814d811200a40368fbb0c0a053468d819c857b3fc439e87811d5207dc0e78ed10a9648fa0cec46f05aa0ef2044c011019e067404482bd05af00847488c22857b033c0088089033a02cc010850d02a210346158bcf0a6a45740f881cf0fc61f6c75b88030482091c10d82bc857f073c2a58be082e330a40f892c881d30ba435e4089833a03a40f8876103923f84206842d0fc63adc120824706961f6c40187410fba1dec74e80b302a216840b8893913d20af410a808905ee08746ff8e6d0c060fac210835c82e3090410b853502e22f6c2a58ff9034e013c0028fa31fd22fba15ec93913d20af410a82f7070e39b43dc8baf0eba18ea074c76101663a440ce840d0a1614346828a9d187a0afc14b83a11972199423084830e3e1c747e98d8901d10b561f783d2857f022401f8e91153a1d840e482d11876162c272821d000e0904832878d09ba1e720cec40d15e206740598e91004214346458ff10e7a20d4155c1831b7609b62cf8188833b1034578850d01663a442d0819d031232920cec5a103ee09b4286850b0ec2072405980470e7a3adc1208247042e0dbc0ce818905550676285802901660672155c0291d2207dc65180470b161cf47668ea91d6e1a2c82982470a8e0dbc1de82d7077d06de28a90468187044428a8af080e31a6c45a4011819e004403881b7018636c46998e911b9a03bc2888c9915723b7415540c39a6632640958e911b9a14440778401077600a41de80ad0a763dec93588b108d625dc0618996855748440bc42a1805210ec21b89bd002d06de03880110e5a132406a810b19e60656005816780e6025e89d8df70882151c2ab4071819e00446ed81b702ce36c46188d33044e073c0f782fd088243dc24380f30a223f0401e908d0e6a476c336873b0eea1cf43c0873903de0bf43168b99172a380c0d68193032a110c04b8071256d059e7488c311a6607bc6e6848701e6144417e908d1f82110439e873b0d161e043ba83bb05f20efc1f783f31da6151c0f781cf1c0606b400481911e1a33cc723808302f2059c174836f03d20c5c38b41b78022376c06781b7044f3a446e641b7836e072e6d881cf186207bc2d08c991fe2007c7ee873d0e6a33cc3c087411c1e364410b811f1f46002c10a92ab03c506de61885a1036d0716074871c836f14d405981cf1fe21cf475b8c99005207bc5cb8241048e11f410b836f1bb206761688f3b0842362477186650bda1184074848282fb11d423883ef077502ae23183be813b20542af409381fa024a04dc0650575024e7188f5a80f718346704031842e4192008c0111d2202cc018872d0992019458e913b1bee43bc0858f9f24de112c2a380270016028c0ba84810a1614d46e88e1319ed00c6049809b1b1200443b080290062112c0f880ab077a0fbc1f883d321ce45dc233801700f602744f189f10af627aa055c5a11b121d840148f7b0a7e14ec9358ed311620fd4810809d842a0ba47318afd0d79026e0f8801101261d840e4802907863a4405980cf0062110404d8e23011e0ef41f78ec51da6439c6f9825f013a27444f589e3125e27c431883dd0f9a3d3204ecfc50896114410a809d05d630d41458e3b0322085c36b409d88963f141cd8ed51601024e06780111d2200c4220809b089602cc0f88093015627ac4f1809d0afa15c44d380c913d902ae04985a1002202cc0678e910062110404d844b042a027405582f5054a032665c91a88157388c0558039038a291a055ccb903b20a840cb81b723fe3f1204ec46d08d2009404e409383e216840188011011e28e429d853f019e3a44220809b089602cc0a880a30ee60b2c06489e713c624bc4e889ed01260adc1e280ab07ba1f2c3af40c9819e3a44220809b0a7e112c05187730c420edc0598e23042a05f47a184251d3e032468b91010cca06741748490819308548d581751b3e0e6c15581b5057e07a40648e7c82fb14ec31080b3094e0ba47318d9f0072345c01382e50efe130411b409b8a1614d461a88d91ba100c600880cf01360efc2a380b31d2207c417c848302fa00c20cecc351ba2) (ReplayFast.packedGroup 6 0x3940b68dcd185a35946d68c95082e0e2439a8ee882db1ef485a816d0996221a0d7c0cd04a22d3c0978ddb1ba236d461a8c9d03ee105c0d7864a81cb167c2118b4f0da2204c05c8395038608d407287bd2046047c1cf8b6f172e06c45648a9703ee037c05740e590261b442958dcd185a35945c68dad192a03941c681f712fa047c0574277882e0e2213ac3f910521672066c25108462d3c2cf80cd24b20cbc0978ddb1b6a30d464e8cf703ee0ec401e8e7f003e1cd43a08233a1261cba066c59f09520944211852b169e033408d881321b636d461a8c9d1d92115420b8e7f003e1cd43a087bf06090336254866104a2108c5a780cd062e085c1198db5186a32747648b108467108c18b82350466002c2cf852b0da209d41f8897d1f72047c1cf827704f2183c30e8b6f15922a5c3608307015d0e7e09f852b1a4e108c27d8ec70cca171a13ac59f1f060ef2066c52b0166128409e8813019a09d473e8f1d1a2d0cbe368839b072a179c44381bf065d0e562cf852b1a4e108c5a786d101720e6c2f381c31cfa171c2b4813f0cca1884747438d8a56349c36882a30742497c158438387121cd218bc59f221e3c1a128c0471fce0942189c2830ab2287a185c0211b750aee208929084a3011c0598e9114c215342a78af708820c4c0978251188630d455b8ab5187a29d406a830b0d763fbc779425181fe0944010831715f2072415d8cb11bd2189c6f7431799262e146e4431395ee110474880b301fe169429a8e23062e10941898383009200848218c230c8e2f3c6128c2917c6087436d43839d2203fc5e88a97180e30cc10e90430de10c4e07f842515ee1104530854f0a9a0ffc2f18e910b4a0c4c02480212086189480886470e461a842e481eb00961cd439b87b50fba45746e08b8519190c5e05985351c462bdc530854f0a9a178c57c802908c60f5c769846708da0fdc76286250d421c7c38a824b1d8e3f4494743139d2203fc212831302b635646b28c711ace410c55c8cc886270c4c18b4377803e07bc1a7c1cf09c90c5e57b844114c2153c2a385e3159240441868ed10016085c1d64313970a03fc2128e91193636cc6e78dd5173e2ae48218cf48577103c1c6847d1059094607f80cf9bba2e1464e40af888e012a023c0470022033c09780af1d2235a40be8d0f062e35c2057ce91015d06766b480211abd02be0678011008e35a46b8896d1819011e748801105760674639801104a2342c0b28047019e00846ad8df70a8e04ac0578d73207231f42c58a050fba1f6c3f28007223207ac74e87771996141c934810501aa1fd41898162833b011c067801104a20aec1a7819d008e0c5c067419d82ca44ec2208df70a8e02bc6888a05033a29d21a7c02118de04445928b2906521fd48658cc70e0644ec0018bc8857709440238011019e2cc45968d091aca31c4194800b05763564638841b090e144489d844101de12d46c087f7000e473c1a784211ad50d5e8e7866e869f31c41a4874b0eda21bc90b432988361444243914f06521fdc2c58b7a865304ac243914f01ea1fdc400874110062dec3bb903522f20184276858f02c6007485f835706ed0aee095803f082614442438d910e861d1c78287f3100e453c276800b0bde432c06e8cc884a3011c008817d025d06760f586e482fb019415d853501663e7c01a926f004e05d4044410b8216177a023c011019e0ca4023817d00423014748819c82fb011c19480cf002201b41288e911f7605940be42518042044474884351ab5011e0678329008e00440d8812f069e0e0c7488c091796121c286803f151a0e6c29a8251112a14f46074383819e0044097804706520d3c1b4c02118090d3e74881b1069e0e6c29a80b31c4609444b681451ae50d3e010840d0db2356a195c1fd1b410ca60238011019e0cac603806d069e3424638850119920424194434f9a1235942888c0701e60d3c7dd8c71014a04ac0b08e651ee50d3e6848c071ab20a44638432b8022011c09780cf19a6301c1958c71090e0e6c59981b10a6a09446b5858b01f23dcc39a929f06d2332408088828657301c6ac81c5882614d40598c71003e03e455c902d1992047c9224047802204bc0678e91008d01c632b83d6808f011c1a7807117e21fd460480f506561fd2038c7f5066a342c8058f8a808f0e0c0d887f5008e01c460440478fea0cd463987f5066a07f40108d5b0052103402390771b421cf40e28ea91ae6414c2a385710af60ef41df84db07de439c44b4383980e1fd46b280fd06ff1a6c0fe804b0e7638bc8ea84410e7a3aa41afcf69077d0d3e3fa8d65180e342424381fd0a22024a19ac69b11550a1601087f51ab60a14195c69b04dd0ca607588ae855f44e48b38944829f0abc0a740a38a2a028a193c021179d060604587ab063d0566220830c81473efc8ac409798fa07c444040898906120421b80a2810706046fe40119d22020c04480cf0022056404b811100420c5c6dc409782b20044044808300421324674807300ca36640bc872d01aa025a18bd13b08820b5217ec02105a336e40af8c2682b3020c04480cf002210340108db90db2309a041c089019e00440418e910576019414d840107760ef40ac80ac81073a44041429b8a1a145469d40838022033c041819d0106004404480cf0536460c69d429b8022057c06740838022)) (q (ReplayFast.packedGroup 6 0x11541f586ed09d1060e208840d17a905be011807f009e0b5c01084df08222f3a03fc04f00463a44059883f198601fc57c8b4f0392327c71c826d1bc101fe7f8873d106a008474880b30556322a027c02303e23a4411a80b3043630b464a8ff10e7a1cd475b88350e561d040c18dcf02de090c6d6804f1c1e3e7c93788cf00fe085c53f424395f2108476981c90aa6091c2a586f70b05013e7048741185a325401e8dad0762007c7078d910b3e085c08f8fa319de40340398dcb0e4214ac0c88a85009d08d6373800b0d2a05d210dc0230dce07c4748869302ea07c42d0854b039e3cdc4108825105638243be873f0f2a069c77482410322085c0f482d905d234845f241b98dce1afc0bc80211e82248a0dac02118dd020610e841880ff227c457807f010223947f6890c82eb1afc10a89f282df3ba405cc73d1d523dd2027c68d0d2a07dc77480df0e7a24ac4bb89531d6e1be44b88243048e05bc191821b0582250c4b5830705b9008e1288023017206d40328d9901363db4059852b22763e7c01a844b1fda37dc71181b902ea120402785a50092076421884f91c81013e02786bf004236f41818dc6836b094405c852d00ca36640da827882f70084645410b80ca042a05cc02304a202e407f817b025e00840598b4f1856324c0b88dc8832b0ea45a6417b804602e42d2804904a20ffc1de854d15ee14b40598e231f8a1b3c35087150e36199423683931ed6140c0b7803482e308747f88e3b0e6a07243a0803900322d3205cc02304a205c415c81710046094401080b9169e301205cc021025e02cc5a78e911ab63dcc39a8e090172358475587f502da0e6c1878cc68173056c05c4171804609440b88b97004206540108e91169e36e47b987350e82323c6e380b3017237145a680190072072423e4171804609440bd81f1169e00846158bcf046a30a454889df02e108d65a78a930173204c36884230a562d3c2cf8f830172070c1de823507e20c144be417b8046094401080b3169e3a4413a8ac31926322c0ae8f7318f605ec39a816d073632447048c4f061f3f1c7d788791cda224213ace91169e07dc010841104ea36f40ae80f91ee6457c027873d0e6a1ce439d92591d5238247a28e2f19da0c2615182b684eb14ac7488b4f004209d4774873d0e6a20d43a081831b761b442cf8f8301720ef410b842f12f909d62088b4f03ee00840ae80f91ee6457c39e87350e721cec7548eb7106a38247a28e2f05460adc13a881315ce05ea13ac02104ea05b40c18cea856f12340398faf1a4212ec043808b06120adc183c7a50eba19f2151c441095e0d7a13ac1f70042362c5a4866b175505ee7b980f90a5602cc7118e91169e07dc21186d110260a8c1cd88870d161aac0bd827507e225f40e186d5060b0e7c7dc42a390261b447b987351c120a8c66a919d12f90a8e211881311a2012c151873d062e0dbc3c942b980422d3c6af42a581ce12fc7154195969e309a011c251004601940ca812f1c920a9213ccf6d00ca09e20cac02300ca39240ca41b580ca101c02980b314c23e7c78785bf036a05d475a81d8832b008c03282b90e5a13246cc80d5032a33da15cc02304a20a960328d990a5a3db413cc0b31f3e00d46fb81b902ea07647268eb4819f038c679402384a2008c067812f180e14b4599815b04ca298436786a10a8e2bdc38d844107360c3a067c251019e30d4296802315322a5c11f86af07361c6c3678264847f002c07f8c33169e298461085850aca0c4a067c02301fe033c11f802304a214b4357839b0afe1c6c36788ad04c908fe011800b046729842a3815915ed089e1ba81cd047d06be20e8415191105b6296813d01664912066c1f71026032e06f80838da214b420b80af0096047c39a82b91079008e0118cd30046020c7488c2c8107008c0668083044e032c5708e390a8e072415240cb9d223252041ce911b9d008e0668251169e008c0978ddb1bba36d461a8c9d0b160ec46d280830016123492c8cf6804703341288b4f004635a46038d6b1ab231c41d880cb24b2332424688bb0691032e6b58d691d56002a011c27901aa0334128852b169e008c92c839b02da30c45e88c211866032c5f2416d835e3dcc39a874102da1cf441a8ea90e6a00f45d5868b0e361b144368c8916b631420d7c03d1bb236cc64d8cf503ee012c1d88417091a03948278734819712341d88082804703341288b4f001608cc005827901aa12a406682510a562d3c0f98e7f02361cf439a81af019604f475487bf1bb22e846d98c9b0d36007c20b817b07de25f486d86cf08aa0f3c2a98f69004509e60668251169e0c1c00582790b120c1411981f31cfe1cf40d78ea91d9e3762183c0cd04a214ac5a79259073639f408f83071ad235ac6ac8c711992162c1d88415065e3642183c2510a560e6c73e811f24b203345a7830718622f446108c3317ca105c5b183b10b160cbe0208742860f0944295839b1cfa047c92c8f730e6a1d047048faf19ea2d8c628427984f20c160668d6b0016301c7558d6884f3002c06682510a562d3c11981f301fa39fc39e81af0f5e3764072869b027a3cac73e82d9242908ce6188bd1184230cc5e19206835f1cd43a0873d1d52481c0b6cc991bfa36c2072ce7f0e6a1d0401e8db3193633d41d8801f0465033606682510a562d3c2cf81af0da2) (ReplayFast.packedGroup 6 0x2c013804f163a0572027c02700163a4401185fd08423b4c2ed81550166024429a8e230ac63ea42338ec7169e1d840ec80f71fe2199439e873b0e32120c7548eb70f02013c717868b088247540ce40278046009c0c6818f01fe298457b85470b7611040e582d70aba00845e78c291826087407d81ed039e155c0018292831f06340138023012214d474880b30bfa063c03284011bee05f401d8e43150639c436883a11075063e16b8021184e0254609418d804e008c005818d01fe29842c285bb0aca063c0e5c0651c85063e610849f186506360598023012214d471181550bfa06340328401227605f47cf803b08a2112c2118e4f1c8213dc65c418d804e002c0aecc311d22025461640278166008c04885351c463a440aa8043004e0634010815d01fe298457b8265052a16142dd85b50b7203a40c786cf039631ec0b88d8a831f2bdc22080ff1d221094821818f11a21e5a074c02101d1072e29a919301fa1cf475b81af0e3211b4281816b129506be05985351c460dbc75c8784831f16141328e912086234408d85f30d0e40020aec023012206340f785fd0086008429a8e91042a063c0ae881311a2046c025894f0e7a1cd439c873b1d5238247a28e2f035e36140bc830919a906be021821503de073c157415d80423a440d08dbf02ba36da0c7c18d0086008474882fd03120cd428684a318f506262d0802100863a4405981891915063600582330319009e05985351c463a44740926f004e00947638f1b031e046c09e813b1f7a02220c6ce91004602442fe8535031a010c330800b03e6012c39e87811d6e3aa43738151042a0674409811b129e25340d785210106203c3e483dc835f1e0475b8ea9215a32620ced0ad1ba5063674880430cc2002c0f9804b0e7a010c748804f090e072c0c2c04b0e7638bc39e8ea905be0a8c7ad4177881644520b7c023005602420afc40d0575021614180f70109056e08182f3029b431c7ff412783e207bc618402b82aa108476985db0bba00aa074cc8b004205c46dd409583ea0a0c0e7854b051100ee01a803b004e0762048c60101fe17fa015c0291dc6196423385631d8e14d4230842107aa36240598ed5198a198c332862500560764173803b06da0b2c0b5833e809f1e0475b8ea9215a3732011ce91009e03a404d80950046049c07f8b4f01220aec34f8c0b22be35ba093c04f004603a41ff809502b62ccc20f815e812b3a4404a804f01d20ffc1de854f01fe008c3738af701362d3c3b080910576224c0e4866708c649ac23581271c76087444e4127986e14640a6409581d2013c011809b1d222d3c0bb8095192d03a60278fe71d2203a4011812702de0084074c12718e203a474881271ab2007c603804f01fe35ac20a8f4f16660ffc0ad8d6501f240b4022811f0e6a1d0470782170b320ef42b28e9b075a046c4bf415f812a359a093c127009e061407f80231d2200847f3815e824f013c07f8023030a3f9c01085a5009202cc7488a610bc6153c0938171152a0b5c80882650e1a1f740e783ff08ae369c60941278042049c6144185831a013c01181851fce2f420c2c3ff03090636748804f00463f9c1ff8177031a06bc10e819d18422a5c54c801f039e0a4c132823f03d616640dcc6a70b9106765c2818d87fe03fc619818583de073c7688ff1042e1cf475b8599203e15dc271417781fe02546178b851ba905d62208b6482bf2f3c6458c910a321fb2093c7a31b7503a67f3804e80ff16641049020809f3a4403f804f01d2008c6b48d710a3231dc208809b22be3032074c04f033a01fe7488023024e01fc027809b169e05d40af8c3903062f5c61f842d090e135c3ed817901d2020462240e9969e30fc5eb85a11b121084056835d07e2047c09980e917d5057e2518ca102be329a0bac5190a26377a093ce91009e01fc04d8c311b9a3fc439a88030e7a3adc0f78c990052008c5a787611ba6072428784870836091c23e8b391bb21bb42628ee280ff3a44011807f009e05d4011807f009e00846138c8f024e36e20bac0651b3206e203fc04f1b623a440278b9b00461b9c6e6817500ca36640bc86bf0d2e0dec03f8a3e82eb013c6188dcd004607bc0ba8c3103de00f41d88c99003e3fc439a87411c1e36446fe8217023e37642cf872f1f4633ca0bac6e702f21a5c0ba416f980a356c63781278a32067a050c5af1d960fac7a58426809f008c02780651eda1b9c6cc86bf0e5a026c7cf8df72356028474b8650814337dc37380651f3e46ac0598e23090201fc53680a1031901fe396817700ca390c6cc913b1f3e1144225926f109e0e9c14f83590dad013e748816f004601fc02780b31fc22d3c34f821b1812060c6058693085a121c3ee87db1e0a200c0e88441077e0eec17c847f07de120c22a8ed3030a13a429d904d024d086e0fe8f6f1b421cdc639901b18e905be03f804f06d2008c03f804f03fa008463787331ab501fe7488023009e301c03f8d650d2607f45a7816e80ff3a440278d59009e31c400f84170762301c7b787350e82017402f811f042e01fa0b7cd651ace1a7c5ab407f809e301c7b7873500463594349803d03fa08d476685891f461cbc664404f80fe3a44059804f004607c40b78af9169e07240c184df186e144c21687dd0fc61f6c74e8eb71006091c289854b140a180c7d48dff0b66)))) (q (q (q (ReplayFast.packedGroup 6 0xab422d407584123bf424c8345053a395202bc0230122009c01e85fd0d5e0ffc1cd80cd004600f42fe8091004e015c01dc52d0d5e0e6c0aa80b314c2388c1328af70b761b3c38c866508da0b2c01d850302d60d1202bc065007a1fa401080b301d2457c2868dc102e2323201ec0270046024407f809f005600f403282f702ee015c6af8d5b03fa3dbc07c915f0e7a1cd439c873b0a1a3aa47048f451c5e35741518813056e331a02bc02100c900f601180270122019407f8075102600845548723007a00840c48db8807b019401080ff03de012c39e8eb70e6a1684011802701221b4405988130b9e00f437382f700fe323c67481cf1da2104424689d7054a091c10b85ef00ae39b443d872e80ff03fc0f7804b0e7a1cac75b85a102a23b4415e82170aa61f4203ac81100421b9c55480b30b4201d46df8261191901d601082d10db20622032c0230122009c554815500ea01946108029010601940138aa900ea05bc610406580ea008c048802702aa01946ac802900fe020e2fe8af704be020a03fc07500ca356401180910056009a032c0230122009c03285fd0d5e0ffc03a839b00fe03360148af704be0ef42dd854d0a6a2d3c065c761067a37cc04dcfd11e7249aa041c6af0736082419e80b30a6a388c175826480ff36cc5c28c8880cb009c0118091013e009c03f80650b3e008c048881301fe2aa4093803d00ea2d3c6d88dad19c63fc46d58ed105161cd41f48217000a1cba03fc0ff00ea008c04880270056322404f8db11b5616246d68ed10516085c00281911fba07a41748ce280eb009c554807500fe008c04885fd0d5e2a641e18155013630bc21285990412281c041409b8d5e0ffc54c80cc81070f0c03f84d9084a009c5548075185a008c04885fd0d5e0ffc54c81550b32082480085cb20de026a03fc0270046024404f8075004e2aa45e8807f185e008c04888130a5a01d40138aa9004603fc6188c07076230b45f2848d0a96167c0e78127003e00fc048839b1e0201cc3948191082e007c1498707042e047c0f48f0b03c501fe0138aa900ea30b460380230122020c04d407580460244065807518e2359c03f85fd004e1abc1ff8b3300460554066c5990412172c6ca83fb04ca0bac3678d1c80ff009c0668d650a5a1b4403f40cd87fa149203fc0ff1ad2105c0fe8e7f0b3e0e0a03ace910046024401380750bfa1abc1ff80cd019e325462880e7193615641e181cf03de1b242cc82090e7a172c3c085470aca069c4d2819100fd033e01180750bfa03341e1837703de373c2cc80e4819b032c0118091004e05b40668d668197008c04880cb1d22033a065ce910046024401380750bfa1abc065839b01a232541bb8dce81a3136446283ff0786166410485cb0aca03446288c9b0ab2073c0f789d7134a0b6495f40d1803e3f741bb8cf480eb009c011809100ea027e1fe809e8197009c011809101960334067cd65038a009a066c027004602440658101073601d42fe86af041247a2065c3fd1111026e26c8023012205f45e88ab917c9020e20980ff099204046188bd1024e073c2a582e9073614d473e811f1b2241943a182170ef6218c77a4075804e008c048807503de0194041881301963252041c52d0da2204c07f81ef0736020c64c925118a2152c364848d13ae3b7c39e82d9023e3aa491d897d0b6602b41dd868b1cc611b42f04083902603fc04180cd019d019607f806480eb009c011809109b203fc17b81ef013623140688c99192a2b1c565925118a2152c36489d71dee211439e873f06a219dc16e858d1d5201d43d285b30d321f5a068c4d9118a07bc209803d0762007c7f8873d0e6a1cfc7548eb70f021d043cc82731fd2364470781cf19de33cc5768137026a086412380750a9616342c785b3035a1a6470a409b81fe14d4080839b1cfa168408f8ff10e6a1d046c88337193101966e980d11b95013e0108c22804f3a4402780270fea008c04880650bfa0ffc57b83bd0b7615342da85b90b0a14d43b08b4f1be60632032c0230122013c07f81550ac600a421083d91dc6119c76387610a6a02cc76985dd0bb6026c0ec866509061c642288e891e0d013e748804f004617f47f380270fea013c03280230bfa0ffc3fa8a610776151c22080211ab6161c6024065804617f41198fe7180d013e74880270046024407f80b30a6a03dc40986d10846013c0a480651bee00ec01b85a11c9a0e8433285e10be105263fa88d10042357c6ad8c05198e07f42468184809f1fd46b28d69009e332434d848d0292019472181eb1d6505263fa8c0703fa061207bc023012205f407b87f5180e35946b48d67009e0dfa07bc0211abe0a146ae40939b4a0fac049404f81aa1cb47ab40279d2202cc0118155012214d47118027163a1d845a7804f031e03fc5308af704ca24c42c285bb0b72118c220926b08da03dc0a48c17034229d406a88d1204200547ff41498a6a057207bc0b301ee06840a48d9d02e231fa07bc53503e603dc88581ae831f009c0598023012214d471181550bfa158c7d4842108ce3b4c76385dd08423b4c2b18e91163a1d8429a80b3042a07643328483198a11447448f58809f009c5a787610166008c04885351c460554005804f01fe298457b89310b0a16ec2dc8463031b49ac236815d81ee0e841258c1081ef1c647e88300809f) (ReplayFast.packedGroup 6 0x31546668117039e08741759189048907461b182f303420bfc3858688832712f44bb868b009a321a082c3ff077a2bdc014847508d6337401c402b969e05f406781930a3600f4015842d00da1f7489d85fd1e0a110402391f30dce14dc47480ef14ea25dc0828cfe830b44ec6fb80291da60f4c2318b68807b05f4067802f007a06140a48d3a830b05f4017814903a200f45a7815f02fa033c0c2918083a300f4114817d019e00bc0a48c38807b05f4017803d02930ffc1de854f0a9a0f7c57b802900e224c410282a104361894935846f0072093413180650cfe052201ec1d1007a2d3c0af817d019e350414d915e83a300f45a7815f1d7d00f6114817d019e00f46228af708822ffc5a782d5188100f65a7822902fa4b0c0af80cf005e00a4038803d17fa2fec4988af707be0ffc22083bd085a1f7478281d10d16052410282630436077a01ecb4f045205f4067803d15ee0f7c22081f305aa2f520f9c3ff077a153c57b8441258600bc014807104ca16dc72287dd0fb63c1409a8be901de12f43458149040a0bcc12a8d86807b30fc01e8bd682fb00a4579800c819f2d3c0af81f30b4a033c0b2842d0fba3c1474e802b00da17f4023817d0dce35cc6b78c731a1614dc363812b132e44a452f417d8b4a17f4023913b088205f46408d7882fb16946fb85fd0a8e4b7402340cf819e2d3c0be8de11a7a328c28a8229065630ea0bec1450b16033c1148b4f0b4a00a461b8bf917a605f4095903918fa1f6c003874121fe447c5f38217043200e47dd82590b4208940f14219986e40e43f28777014a07d40b0854701aa28140f581fb22e6305a067cb4f0432033c02b8c691a86143419540cf95b608a40af85a5258631045ec8bff156204ac0678c1d0b4210b43ed8741223e085c11292b08433051410c422980ce37dc68d913a84332d3c01785a50b42089411481eb04064b0c10c4229805201c480b81e304564b3c05a824d007108960cc917707de02b210dc3af202e3f3a10cc029140a151c1de83bf03ea0fbc22080391f760f4c12c826313c907d6014843883b7466c39b87dd0a3610b41f083e303b507ce2d28239169e07d411c81f3169e057c2d28df70bfa151c02386e70e0214dc21687dd1d3a49a4345825c83e72d3c11c85a503e607d6036802a83e72d3c0af82390b4a37dc89d8547088217f402386e70e0214dc0f98ca31bc234f409588e91ea6265a0f9c36b0d262e0c0f587dd0a0e3c145da41df807211bc93541dba33603cc3ef41d985d23bd20e5c1f11bfd04b60969158838b146c28a8c9e836f417c02f418d8b32381a0c5c64d0c9e1762058cff504aa2afa03bc18d05de1b0c00a8527027a489c081849500ee3fd411480b105620e748b04099a10e0d1c92e82670132062a0cec403033902f60398133017a4b4486e41af83f637fa0d6c5f90a5e228a0cec6ad0bf205220c9c40f2465063e7e8833c831b04f48f541898ba615bc37e40718cb201c20b7c6af02dd061614d8dde82fb06dc61b403d826a00f2015c5fd008e1b9c015417787fe165c802822482e3226c737889882df17e41d940cf81ea033c19441358e8204d20b6c5a722bd05ae208808281731a6c05c804a82bb000c02f4135825604d403a414d82020e5c10082e901ca0cec32086b90b4605320aac121109905262cc929a826b174488f412794ea319207bc45112021544309861681d306640f140e5820247a2068c40f22bd024e0ff8092819f1a4c13740cd802649c2065cc291faa3712064ce4d0a89028634d80fb03f60282016c8191bee3e940168fce818f44ec6fb84011f4a2a0c4b3409f992203fc647409d84061a0482e80c71df5026e1fb83d2810707ec4284075890e2dea032c20516bd015e7b787370fba1cf4754854b228e462a01ec7db0b6d00ee45682090b3201f417481e7002a065c0cc8237177a0aa414b83670716494c1f886b52572172a015c0910a6e0cca013d207043a20ac3ca8750802f03d428880168047073c2a591ee802f04ac7468d6c801b009c011815501220e6c00683fd021e1ac42998075001a008c0488027013e17f2006c00d00460244013803b001a2d3c013803d00ca2aa41b48065002e00840154017804602442fe85a1016614b401c8017019232e456787d0805700f40138aa9169e008c0aa80910bfa073c61381f1179e168429680b31c4601941cd801300323a7c6c98f6b042e19943e88ef503c60cb466240178166008c048802702da22c43e0845f02aa17f42d0852d1c462d3c1cd80391c96005c0ec87d10332077c0ed82c7247900360068029004e008c048839b0a6a1d8401580ff0d5e2bdc530825f0b76118c04d833c8057008c0488027005617f2006c00d01fe00f403280230122009c5548155016614d4711842515ee410c2208021184a308c3918a74801b01940138aa9007a0da401180910bfa173c01e8065004e2aa416b86e705ee05440108c25179e309c8ae803f03e2073c2a587dd0fc600344348e9d0ef63adc395858d0b6606b40d3824704822f7415a819306960e1c2c1809d0f7100f67488023007a17f404880270076008c0488027007a17f435783ff0736015c0148af7077a097c2dd854d0a6a032a02bc057004600f42fe8065004e2aa457b84410042191a02bc0230122009c01e85fd0d5e0ffc1cd815500ae043c03a853280ff)) (q (ReplayFast.packedGroup 6 0xf6010803c826b08142cc805b14c20994540822b05e100f63ee87371ee600341028fd500d616940248a95007a02cc540926f22a1040608092a4824f083c1cb8a6104ca45fc54091b70e4d00f63b2800d17c61c8c0398833007904160008011024e041409a80210b4e04446378c7b22b21f8c75b8ffc826b0414088840f026a0a5433841358222103c8c587e31d6e04140b0811101de103c010918b0fb61d043f18eb70fba1dec3a78f05020a169c2d28049026a16641058c6b0a8e059472382831656099489d82f308820794045821702b905963fa821d16c62d340e7913b00060914220828082c304440108c05182608748ca41058b4e0444207810500423afc5e7915906c61f741e48c4e820b044408283631be2035409ac1110042103c3b1918b043a1f743f187db039e1d3c75b8741048a2d8c5a6815300061e840434127802204442078001024e04d40b0802118f607e433841618002049c09a85cd00220c9a09ac011026a09f408841358022044401085cd0b6e1f6c09a8c251c8a2f8c60980f50b4e173408e84a100422a5460985a500920a0c2c2896112ba229c97184f504aa3a6a093c0110222103c75f80110002044409385cd064d057e13290430d4e23fa093c5cd020b09f401085a500922a542db8e450fb62f8c09a8c250942178c132904302ee1a9c176868901cb13f41c540d18a6a033e03580b31d02388c93785a10e623c9c11583391e4500ae286803c800300440158111001a01ac01080011b8a033c7c28c28819f00840d18f6f0e6e1f748ae8b271b810006010801100560444006806b0002033c7c28c26819f00840688041834614345938dbe800300440158111001a01ac7c28021002200ac088800d034600045e780d10a1a2c9c64640018056000428680210022044400681a3028a00f65938c24800300440158111001a01ac8ac87dd0fb61d04020800103d63a7439b858b004200f407281af019d00068ac87db0e821f7439b8021091a3f1c000887710e63fa486285fb0a5a3092072c00d072e02040a6810105d243d43459173067616ac10b8547223e0f0408f82c91e2101068ac87dd02223a74901869b0d161cdc2c5840f004201ac0678201010221c4020803c819f3dbc6094081872e0804072403d9ede2f8a015c02b0022008401e8d61192237142088e4511f233ac6c590cb109230a201ec0210056146c008803d1abe323c8ac821d0fba1f8c3ed87370e9e3adc3a08b63169a0064001908d184e03bc89d8441010e02940a980390392091201ec0210056146c00891590b161f7474e8081007a072c637403d8a3645643ee8e9d1e0a18bc20080cf21961fd40f8803c819f146c8ac840f11821f7401083a515ca028c7bb8212814707c41d24081881e00840158011010231bc4248bce81030544015806d0a36103c00885fd22be00fc28d88770a7a12242459159081e23042c587e3106a49243ed87410fba3a740108c0515222f8c47c826916c6088c60985550252181c17487a705b623ca015c02b0022008464888f720b630a2015d05b005500f628d82c280570044207851b004200ac8af8bce8057103c28d915f1c8a00845f18c270b16103c28d842d0fb61d043ee874f1d3a34ac2a58dff18264b742d581eb05d230ac345839901de0cf413f802b042e42f40018001095a022a015c5a122ad004601583ff077a153c2a6854707be2bdc014807102fa00bc4988011007a01b415086250102342c6318d3d043a073c0938d1903da0904272878d000a3e72040c02b07fe0ef42a7854d02fa00bc014807115ee0f7c01e806d054218944988b4f002202046f08d731946145409581cf00b2049c06a8d9d0f22463a040c02b07fe0ef42a7854d02fa00bc014807115ee0f7c01e806d054218940828931169e004404080cf0a2a028c0e7820b024e31fc1bc81ed13ba268c12582cd1821049e1058af7005201c4353825f0259033e2208c9f039e087410580cf1d6e463c12281a106de1a9c175825f0679033e02c80d507fe0ef42a38749169a2d8c001812119f20d8c2ab81a0810300ac1ff83bd0a9e15340be802f005201c457b83df007a01b4150862512622d3c00891b918e605946b7812b01021dbc02c820b01aa0584052803908c640849358015032e115429c91f1052e32ec66582371d3502063a0911f042e01641058b5f01aa0bcc3248cca805705f45a7803d0022033c6f28d711a76377c6508d6d0bfa1d0402387db1e5d0046015801115ee11041ef817d007a2d3c03680811a86354453a4081805600441ef817d007a01b46a8802b00220ffc1de854f0a9a05f4017802900e22bdc1ef803d00da0a843128b4f030a151c22081051262049c53a8d0d043a073c105808106821a8412f812d0686155c0f680031b2504b62a482eb0c2e065c5de833c8103110453a83f500da057c216812d0fba1f8c0f68f051d6e06840c984b50d4e17fc24681d0802305f401e8b4f019e35046878d47053617f48ac80110102319a015c02b15ee11041ef817d007a2d3c03681df02be146c21687dd0fc63c1475b91f301de29d46bc8d01039e0d8c8c781a083bf0ffc1de854f0a9a05f4017802900e22bdc1ef803d00da0a843128b4f030a0fd40af8105088224c428d842d0fba1f8c7828eb723e6016406a8a75097a064c34585ff03a3082c02c825f03a2) (ReplayFast.packedGroup 6 0x1f7489d8df70882151c019851b0952008401482072196141c05180d523b900c60148033004218f4208800101fe465c10390cb19ca44ec0f881211bee03dc0e78030809f012417b803300421044014800d000201b460282d70a3605848c587dd1e0a3a743bd82e901de07c41da86931856013c04b8c24809f173c3688529122e17bc4764049804201242008033082200a4027851b077a0eec2a38441085a1f7456b80ef23b9013e20080330042013c7488d851b6e07ec81c8c7d077a1f7400285470f59013e01980010052008431e84010b3e40942798ce51b0a036c0b34049882200a400080ff00920b5a019c029001a0444015c00108423b4c2b08029001a03fc30280ad080201b2014c00101fe02e401581790066008464780291dc62b64027402b800203fc01980b9005601c46338021191e05ac079912d0e6e1f745a7915d194d01c605c800101fe00cc56c81a302ba01ac7f08001017200cc2e7809f0172000407f803307b6102c0b5802b02f203f456c84a90086068c89687370fba42746578041a2fe06cc7608f7f023500ce0198041005201c40008ee3009f068c050804e8067010400080ff006600ac208816b095202e49578ebf082212a407f8b4f1a820a6c7f94041805610440b5816d006700ac0b584a90172010c0d1800101fe01ac0208029084201c47c38fbb0e6200cc1c780a1050e4a840bc8105070a0bbc1b2811b1e06096c32d4041800203fc05c802b004205ac020819e82d702e400080ff02fa05ec05c802b000203fc0b58e910b4234ec82880b9000203fc01480711dc6108420881a3222e379c02785f70da63f7a0bece91194105ee0358fe102d7008400080b901fe3a446dc40b9800202e493880130142068c0bd816b017200ac0be8057022105ee7718071009d05ae00080b924e20644050802b034605fc0b58e9102f505ae00080b924e20644050802b034605ac0bfc54b03fa380c0e4875282d700ac0108001017249c40cb80130322028410081a3037e05ac088854b03fa1c4c7018da103923b5c28f80390bee2e2c05a416b800205ac05cc18302fe3a4401581fd0172076c62e869b03fa152c22c849281733f8c05c417f8306000405c802b034603fc74881fd18fe36ac0bf83e318c629347f98b4f0389060e01580b900523a440fe81831b422bcc5a78342830702e400080ff1d2200ac0fe81a302fe060a027c467009d060e01480711dc6158c2a58f6f1b421cf42858ea9169e119c2d9834107221a2c2fb8f3a82ff3a44014807100d61cc47dd8f87071e2334082817f04b6197205cc02b004207f40c2818318f603f405c4183805600040fe8185034603fc2088671030604420c2c02b030a0444010800103fa3a446458da10a2a147c6db86331b7906160c2806b0002068c07f8e9101663a048bf8ad124de00940eb87311e4e08bc0678f5d1dea14d412d8365194a1afc0658a6c830b00ac00081a301fe07f40c1cda10a16033a027c8590ea500ae02780011f52119c015802900e2068c0c180a110b1060e027802b0002068c0508752809f3a44015803d0306013c0888001064e2d840b04183805605f6000816b80d602cc0b2d26f24e10586722802117c5057639880a184020b8c340408382563cc2015d05b00563a4400080ff010630e45fe8bd7082200846138421169e0d5c61f408380563a44000816101062f345f9815d082210845a7918b0342473c3ed4083800200ac7488161014205ac5a7818301061a6c5fd8165104e38bc742909a82d704441ed816b179d02860008e91005605840508b4f03064b0c34d84270fba3c1474e81650a9632ca0b2d07b1ee902862d380a082c32f4c60b8bf9009e07ec2a58b4f1f5230dc22a914d20720fac3ed880309d505760108c12805701ac7f0802a820b39340fa402ba0b63a4400080ff0042068c6118c270056304c54a806b0a96384c5f18731016604ec50940cb8c6e199a000ce910001030e0fb81da809300340888c05182623e46134011801a05b2000c01100020c2c008800102f601240008011018600846c281450209030e008800101860084006905b1845030e0248011000204440108d850186308c0658105846636e2065c0f103fe4b82061c0010092004408880211b0a439482d8d5b043a07b48ca81cf0f1a0a4c3bd80052419012601080c3002200046dd80491b7200340d18b79024d0126554804881870004008817b0616004400090e50042030c0658d5b020a2e146114105822200840658d5b043a2de401783631be2339406a812100e62d8c3a187490e821d9441a87db1f4202ec1f5848505b23cbc2eb8a610bc609940bb8dbd0d8a153476a86888197044401085cd18460ffc2cc8b8911b636f2061c011000200846dc80c31ab600845ba81f113be4b22061c011004236e401e8049828a308a01ec067087d00060008011007a0124082800d00420ffc2d28d8b019644bc0fc873d0e721e047a2917f0776072406141058b4a057408884110042362c08284f11ac1041608880210822173475f8c2880930004082803d0042004400685a5170e012409a4105807a00042d28011020a0576010809e820b00440888021020a23dc614410580420d8c7228cea807b00440008105001a00f401085a500922b1409a403d820a00340008011007a103c2d28049085a142c0598e230269))) (q (q (ReplayFast.packedGroup 6 0xeec1f882f0808f03fc05a804705220912023c047010502d6475844107760fbc2b6408391d61444243812b083609f41378f731af611142218fc10e6a001c00d868f10062cfc3dd858d08b9011e20d801f1e49011601b8e9101d6010c07f81f5042607ac1498d7b008a001400c801f0e6a059c3a08fa90ac6418410b808308de02d41dd804707e20fcc08e82ef14c5020e01c81c92149011e02183bb07e64b6c08c403d93a6239c9788962806f00dc07f8d89007a1004056403d9f52115474880ff04ce077c140821901de106c0958511168a098c1338219083604ac3dd88051e0a382c22083bb07e6453c005880d0e96020c83080a5042e3eec96d806c806f3a44023913b088200dc01e878703b606f455c81b4807b00f415581d31b02000c00f8da902f9074e0b680d7030900f60b381eb03a6060a01bc03722761144225832901fe00f43c381c5047e094458481b50762007c2ce82f8807b110407f803d048609141a68212807b37dc2a384412196002c01e8315012a071a01ec2d10962088a01bcdf7080203fc0d1803d00ce002c0568e4d006e184c0ea881f05ce0ada023ce9101fe05ac00f833304ce086407781df1b0245d41878abd0882115429b80a50dce11fc3888046866705ac00f81df1d22086413391751b022af422a8441014a0eec23d847f07de14dc38887051e050cbe5ac8d90865b03c48be42fd90d60fac17e430b90061d0459f85890615029e23280a6855b0eac15688c686571e1c0b3854302090ca620b8f3480470de434d8022864f0e0401143238a521b4438c431790c2215a008c59f045a080c008431581ea0844834801f02c10b9e18082e70425070e59f81c286273f6406b422f9c1e085c17f41c390420bf206bc07301ae048438340a78da217dc21185ed038608bc1c88665014d0c3e8ba90711ec641a2185c41b025614442438adf20c10c2600f8417030601cc06b812121023a543a181910eca41140f3430783d60fb40c14305807e12340908fb683a701cc06b81d2856f14dc1a0891483570adc0d5430380ce0862180c6950d3607ca13bc59f04ee1cd217fc07313ae1d5c39042fd8d2616aa17cc0950e12002a178c2e91c4d0bb624d83fa85cf1a5c12042df830640c40b342dd833e40c40bc42db91ba3e2496b42d786c246b214cc8c70532230a15bc121056d0b5610b811f05790b460b3927f03d506e610781b8829308e40d88148853f002c14f912c859b047c16c89288597432c00540bf9c1245a405f42c99f2a0032058c2050161008e0f88022844f07b411342bf86f60afa0adc5a302b505ce26c8172858f186c22942c3832e405a0c6c40703190b061ff83e6857f03ec58240818102002a15ed2db07f2394215dc71d062a1c7a05fc7411c12018c25980be85670004896800a835710cc0ed408583f244bc39e87390f023d1404682b30356021215cc20508550a665de835b05310ade0958184856b22dc3fe88d6855f08746fe905f162d00a60e7821d03e200a211ec23d077900060008660855b00041e642ab8002434a154c0011e9d0a960008f1885470004780424980020922150c00113810a7e0009266853b00045cc429b8002376214bc00115dd0a560008b9a852700045c7400b8002002a144c001152d0a160008c3285030004618427f80022e4213ec00116e109e60008d3484eb00045cf427380022e52137c00116d909b60008b0684d30004585426780022fda131c00117c909860008c3484bf00045d2425d80022e8212dc001172509460008b0c848f00045664245800236c2121c0011ba509060008dda847f00046994235800235a2119c00107b908a60008d6a844700046b2421b80022cca10cc0011859084e0008dcc83eb00045c641f3800237420f5c0011b95077e0008c2e83b7000469841d7800237520e8c0011b9d072e0008ddc838f00046b341c5800234220dfc0011a6d06d60008d2e835f000462841a1800233ca0cfc00119e9064e0008aea830b00046784183800233ba0bfc00119ed05f60008ce282f700046644179800236ca0b6c0011b5d05ae0008c2082cf00046d6416180023562088c00116e504160008db481ef000460340db80022a62061c001193502e60008c608147000464b40a18002325204fc001159102660008bd0812f000464c40718002327202bc00118e100a62728241000a00a43c6404f85b2085c032404980020034684403386f20912018c2051fea093c55f402f8bf2421a015c3a3013100a63bd82be8043273c4af804d11c5004670e8b3b0d0100060108029002200042e7802b013d00a6015802f005200340888031018600840088e91191500c6014802f001a044402b8029004218f2017c029001a0444024802100661004008802f00022b14748913b1bee322c22086430896146c077859d14ea32340e38031189e14ec8f987d103e2073c1e587fe8093004401481b4806700840088bce80630044014800d00422b140178d130001004601580290062008400080ff1d2236e40198c2708220042019c031000203fc014800d022200845c0802f08023a4489d8df71b721104321844b01de29d42ce8dbf0c5639146744031805600cc7488031082201242518ff10e6a1d0439e8eb703ee0a2c0e78005048e055c02e4049804200a40088d5a806300ac01984110092013c018851b085a) (ReplayFast.packedGroup 6 0x11c00880ff006e090c044d1d904260a5411c81b1016601ac7cf8a811e1e3dfc1728ec10016212c1204037802200dc29a83a30bee497411c81b100d601a201bc0111fc6011c00880ff016601ac7cf926f1e1e032c044850b006e0244049800a812347640a6403780d63e7c11c81b123b20a4c01b8a808107108c250813d1dce14ac0538a80808f0044023800c80d33e7c7bf8f22808f004403480db03c202cc0358f9f150249bc78780379efe1a72008c047006e2d3c748808300221e1c0e981668023020c7488047002203fc01f83b1003e024411f81b5038a06f40fb80e7091a012c39a8741045d02460418e910022011c07f8037012240c40d0817b0a8607dc0bf919b0a521b4413b40918426088c0c1810503ee3eb2041ce91006e2d3c023801101fe128404180910f0e058412280f3065607dc0258ef90e7a047c754828b0a96451c002902c812300dc25080470086004403680ff012208fc0e281f71ede1cd43a08e0f1b22085c08f82f11df20272048c01f082e011c04180370942010c008806d01fe03cc04881ef0d9240b439a811f0e823be4707821705e2027610a82ac8123011c008808301e6007c20b8037094203fc21181b1046a086c0b68ead07e640b439e87350e76047c754880b0e8238bc77c8e0f012204bc10b91b50bda147434982fd0d8a15ec37e4083806e12847488b4f008e03fc0da821302ce3dbc39e87350f5e1d047078d91042e047c1788082808f011c04e826704a200dc58480c70f0e007c20b83b10022071407f823f0b420be204ec0ff008e004401b8b4f013a02d4124817d02c205ac12281110242100489d8df71506112c2288fc50b3a14ec0e78faf0fa207c41e5876a816b027402380b5003e105c06e80cd13b2064a06ec9d9052d033607f8417003e037489d84510896110401b8401150637dc00884231f8a167429d853f07f61f442428217019903764ec81a0819b007c20b805f0e863c1425480cd040e002c15290d8819b0ec420b803f003e017c3a1879d1e0a141c0f380d505b212ec06e85a91c1a05ea05ac01f082e027402389d904c5027601b8b4f013a09240b58111080205b204ec09d1ea200da04ec0ff008e004414080f7013a008c005409d806e011c00880f700da036c144816d01fe0a042e782f701de0ba40f8809d08820edc2a5891911de011404885ef0da2247204ec01101ee03fc1408037008e01b40f880db051205b41f9801f082e2d3c1df809d014e0c640e481bb142a1f42053c4a10285027607f82810a5209843498326808f011c74881b4808f00dc2118b4f1d22059c10c829303ea100489d8f51089611440c1859d06250046023809d037a00dc05a81b5091a004407f823f007e2d3c3c383b1003e08b47b781fd05fe1cd204ec047006e08e40d8801106aa06d407f823f04a205b41f980a7037e1a4c5b0800b01fa07fc025873d0e763aa471783b4808f00440218037013a033400582a101e2011c5a781d2808f004401b809d019a002c02182a101e203fc8188047034103c607f811903fe012c39a8741169e3a440b388e10305033604e8011006e03fc07881a12062033412240f1806e004404e80f1169e055c0e9c15502f9055e0088037013a03c4023c0f302ae047c7b7903101e61cf439a873b1d521d047178e0f042e1f1c0bf86df0882011c1df4157803e105c81641199d22084a082c0d501b2060c1fe896e81e32d3c74882de813b00dc5b0800b0022027407984a9008603fc11c81b1169e03c4122811103fe05b48cd83f30e7a1cec05387af0eea04148be82cd1e5903c601b8b610016004404e80f3008603fc11c81b1015e0a540b683f3014e090434b8118815f03cc254804303fe1a6c8cd80af0e7a1cec08f87af1c5e24a416c831d02ae0b6a041c00b01fe084c0ff84a1008624a477c8082813b004401b8b61001603c402180ff047206c45a78e9102ce084c14981ff02da012c05783f30e7a047c05387af1252020e0f982d90659004601b82390362108c041825104ce031c3c383b1082e007c04e81bd03a606d4008820d0b21074e2008a8301fe08e40d8844d16ca44ac82b84cf0d523d7a041c08303a60754254867483ab074c041803703aa098a066c0cd1031075609080ff05023ebc70487f70c664b7c130409d8802108c04e41d3a0b603fc1408083006e08e40d880db02da0fcc05382610d2603bc5a7816b16c20462053c0a71a5105b631583bb1506166a08cc4a9023a002c35f88b3065e0df408f897312523bc41ac9137059e345a041c083015902d64ab8036815b3a4433a8218810700dc07f8e91043210042d0862a808f151c17e4045a3ee1b7a01bc03701fe01140ed823f008e06ac0de81fd1ded011e02280371d2206d407c80ff047e3dcc39e87350e763aa4717804702321e1a023c0ff047e1d046c88e0f023e085c05a80ff05e20ba41f88e63015901167488037008a06ac0238185109a07aa023c043028e045407581ab114201b443e80470a2223ac4a084410a6e0eec2fb83ef06161eda023d03f0305011601b80eb01fe011402382431ee61cf439d8ea91c5e020c08cc0b500862d8408c4083808a00dc07580471ee61cec717873d1d5203fc1218083016b002c0ff869b0769020e7b987350e8205b470782171b22047c13f825b0106114417883f11fde0ef429f81d88107)) (q (ReplayFast.packedGroup 6 0x24e01c800b050600dc2038599124e004404980218b9a29842c2856505520082049c03900160a0c01b820b002208742c281cf138e272c12589a0807300dc20e820b0b32432c059801109b2024c00c801f007212340908fa10ed21d1c0308b63042e2a240cc81970cd217340b04039807205f2049d0cb083a004406e80910b9a130c89d809304c902ce02381bd169e2a943c3406f8b3200dc105801104ba09d4023827909521734758822901aa44ec5308265088202742a3900f0016045c0f683790aae0a0c17989cb00de07045de81e480bf27640bd403780be00d45a7816b003e011c13380ef00220a1420e84a913b2098c05e8037050212a401a841d04ce007c4ec8263016603bc15780f7018e085c15e800b12521a6c16c828303f60602063c01f083a06dc58b4037894200d45a7816b00220a1453085650ab20e2c01b40bd806a0044142841d008e099c5a7816b003e276413180ef01b60a2425480bd05022984821856509fa15640af8037823a00da05ec035169e05ac08f8d910e863c140088285083a011c133801f13b2098c250805f01de1b7c1308529017a0ef41f7858b0e8a1f0c3a488350ab213fa05ec035169e05ac08f8d910e863c14023826701de017c36f82610a520044142858b0e9220d474e841d003e276413180bd0762036c144803f0a8e15942ac82af24d22c5c07b869b0956085c0058a5108a23cfc96d405f806a2d3c0b58011050a00fc22083bf15ee151c140805f023e031c6c8405f806a11045a7816b00220a1457b8281077e151c01f805f018f1d0c74e87f3095a49a202fc035169e05ac1d8804704ce0044142841d15ee0a042c5830504c60efc00f80ef095202bc02f8217057a002c08e8e4d201e0a0c34d89628167128403787f0815f004401a828501ee37f4053cb4f02d502360058ad70d3603ec14185b1104a3d143be8cda811303cc60a4087890e2e72042c21720c101d628b827a80bb1124973403b8bca404201ccb4f030900d603a80110112010c02e801f006a00e43c340359d22017400f807500220224021803502ce00e61ef814900d900d602e807515ee110453085470b3203ac0018019000a00440448043211a0554700873900163d141048085010e455c01d80a50072093401a405d811a01d41ff808900ba09445848a610bc609942a38af702ee11041868b8500160714009c2090122152494282c30372004c12a92ce80bb3a44046805d00ea023420e902f0112010c0428075041222b42cc808d083a0ffc00882e922ae00ec0f38217002a066402f83bd00b61d0c39b8f7305260b04929815f029213f42124085841222b408a829714c2099435382eb0589017603a859901d610741ff80890086002c08e829f03f20a0c042873d0e6a1ebc3a08e091cea2d3402e805f023e054c10b831b05b201947cd817a811b01d4008808904f209d412e8a611d22151c57b81d108820554475830d033e075c005904320de03940af407580ea022411f80c71d5a1cd43a080a9046a05540d0808d03f2029c00540a980220a6c10e80ae811b01d4008829b011208fc0638ead0e7a107439a874122f21ce47a287af0f0205540d08273053a03e42548043014e002c08e8283011a029405480af0442087c3cf87cf0166007c6c88f25023e054c1218f47125102ce12282331f762be412c894c815f41847078243169e0912053c01104020ba42d092db03ce085c1128e0f048902361358f89011901d606380a70022022413c8155033e3ab439a874104ba09d402180af00ea01b40658179082e007c7078d911e4a085c08f81d705d202cc2508e6301a63f1400a90e10775032e0088b4f047a237c0eb4075815e004404482791d5a1cd43a080cb03ae418403a82170b124b6a065c0af0022022413c8ead0e6a1d045a780cb02f102be008808904f23ab439d8e2f0016453c0eb8b4f05ba02bc0bc40a7814e031a065ce0f05aa3642063c11900223a440a281d0817b112c97340b587fe02cc5bf86248167182430c82f30fa5027645682090b32112c04880931f8a41b417a819905ad024e104859908a21a9c2a4812d032e26d41464091841216641ff86170775022604480ff001a08e40d8809304ba0ffc53081270776151c0484093801a01ac04480ff01260f7c023842500d602cc9378f9f1d22298411c81b1040a04d47fa92e30c22388c12791d30a6a39aa049c089001a083c1cb8ee1016608e40d8806b008e29840938f9f0caa0a4c711825b236e05bc07c850b090e097c05e8101052d022604e8089001a010c7488c1501aa037c00080930299029e07c8c148113003411c81b1052a01ac59380b31502090c93785a101120684702822b2399027604e801105350276008800d04ea2c9c74881d703a2152c0fe80f9165e03440e5409182b2002a01bc00b0b0a285a012c279240e08fa008c011008e03fc0128243006e06840088091050240343b480b3001a01ac748926f0e7649c4159409185920042012c0250022011e00681a3164d00967488047008600dc00880910016046c0ff88d1001603fc059800d00d62bcc9378093004a1afc180895504ae053c0c3409383660032048c01101660034035816481070804340404780220034008804703c214ac07f80ce808f00447f18e91006e00447ca821904c6077c55c816a806f004400680110106) (q (ReplayFast.packedGroup 6 0x8741bc8aaf20c5009e12a825324d9009601a81df05ee03dc133837902560ad2010c00d00d9006e0f58019969e059a00bc36719ae08da003c09d0775000e1718f3f03cd000600b806f006a000c140858b006e077c0008133016e107425482a31f5e0dcc3b480071f65005e01a8003006e077c0008133016e0a24037841d002212a41518faf0ed21d943a38805010e098400282050bf20064133806b002d006605b84a902a2051c08a8942802f17e41d18535005e00ac08d8c1b02de1abc8db818e800b00d400280f6800300d40018019050200dc0ef800104ce144424380170e863c1407783b90969005e01a800300320a0400b803703be0004133812b04c6036c144806f083a35b407b85f900c2364410b816b0b32081416180651fea0bbc784846713790066037858b006a000c01b81df0002099c0958263090e107401f801b069240f47e4874b0fee11546b6914f01ee002c81a80611b22006410b816b01364b6a00dc035000600441d8816b000e00dc0ef8abd22ea3604052845508822be4055926a802f005c0378003006a00dc00081df04ce0984363812b083a021c404880d0e96006c40582630c4601f4005401b806a099c04281de802f01bc0018035050200dc0ef801104c217ec363869302e200d400182810d2600dc0ef850f00de1b1c2c58487083a00fc3cd81c3106a202c0c44001800600d4131806f002e085c10e80f7000600d401b81df00de00fc00082810b16006c41091db1fc605aa000c003006a00dc0ef80db051201bc00884a90b3201f4102802100ca3fd4005885504c20664363805b000202d41478283018a259200bc003006a098c03780170b160a0400680db051204d200ec16b0ad615644fc824f137d005e0018037002e007400680218b3200d429a80db0512004410283a30bf20b0c010822b0576199415881391d81008610285f907463ec200ec06f000600d4140800d006e077c20e803f003620843a091af2079006e2a585ad24d207ec3458080802f00d4001803703be01bc20e82610d8e006c14086930bae005c417401b806a000c01b81df04c2143c03786c7090e1074008803f0bae20bc4188835100e2074043811f10ba002c34b919f0dfe03dc10288550036223c3cd401b806a000c01b81df1e0a0c4494b4003a0b6000a00bce9d0a9649a2002cb63001a10ca001c003001a071400b85a5005a071c095821b03620084005806f083a12a41058059022e0014030821713062d7a002c5990a22121c07d821b03621d1c3ba880709aa13b45308265025e1b148378bf48007005c0068021001601bc10e85a5004a09b4134802d01f60a0c0ed8005004e1de43be87410f1e2d345b182270006007400d8137054d009e20381a8800b0a0c0f6806f0eaa1d343c08741169a00145b3402580de0874012877d0f1e4652012c28306f203d40f6806f043a10748ca90630f1a1e2c0908129024a1ea43a0881b06420c6c5a6818b0d2209c41708005003a1e940d281cd0eb1005e0068021001600f400b8aaf1042209c3a08eeb1c5e00a440d874100de08742c5869b004e21b4136826901f60a0c15f802506420c7c1ba837106a60654432403d8042002c11a864515ae1a6c037858b050603ec00684a9007a0324220854b011900a6054823e804b1d0420e803f0051005e0378011240e009400b802d0485011e43f900f0b9500a6243903d0972001c2708062804300a40378021043a01248658047037a00b436d81da808f432c014806f0042087480a81a1008e1b6c1214049a19600a4016815100de00840d58b630e861d94014802d02a206ac15580111f42068414b809d227500a6010802900dd0086865804900de10740bd848d00e64a1c3b68021046a0d24003805e804305ec10d8021038e1b6c10b809080df004401a82850126067c8658011012a0a6c01a8285001601bc13c80931582067a037c011012a0a6c03781d7006a0a14095851101ea02cc114837903da458c3b8876f0f521d04830821704162a3c5af40b38022025414d80350b9a0a1204ac01100de075c01a8285012a09e4059905b045102560088093033e00d414290cb00163e5404a822880df0044049806f033d02ce0088093033e00d414282110595024e008807301c6024c0eb88331c121dbc3b587810266106c01a8285080202cc14d85cd077a0034114854704f2073c28889510db6058c002823b034d02ce008807301c6024c0eb88331c121fdc3b38f45006a0a146bf81cb22761104705808b04f20a0c085800a81270044246804704f22d3c06b817880df00440238279006e432c005802d0d36169425481fb050637dc89d86450a8e110403782031c9a274a037c00b050607ec07a869b045202341bc83eb06421ec425d40399e7e03a4312402d807200dc008802c807300841228021008e08fc01b80392196002c200913b077a416c2208547046a0cc405440398042011c11f8f1703410086023803700de00e42548fb5008e00dc037803900161664203892700421e1c2e6801f038a07b41a74021806e01bc01c800b080e16644938011050600840f680930b9a086c2cc820b098629841328585055215941798a0b03ce2cd40f240938b9a002c0f6821b080e166449384c305f60aa453082650b0a15941798a00804300e40058283006e03d42038599124e004404983790041) (ReplayFast.packedGroup 6 0x801100ae003405c8007012e000c00580230029000e0008007012e004402b800d0172000c04c8ff1039e38ec6d5828b0e6a085c1f585890012064470481e905b20ba40d780d90181000e0008df71226001c04b801100ae003405c8247013e01ec0f88e91227611442d080a10882023c29f80ef008a01c486582070c2e000c0f380050a0e01fc18b82370fb20c9491d846d0645001e000801100ae073c0008011001a003c003800b00ae02643ea80b8801f000402c8e490416101c0088057001a02e4003800b06f2091c04f802b03da003c1d5859904ca3a4435081170b92410c179870b1a39001e00080ff0022091c1ff800680230004123809f20b60264008809707fe29842a383bb08820c3400582650b2e0ffc00940118002004400ace9101410046000905b013207f400880f300961cf439d8ea91c5e0054005869b229e028c00b80c30c6601c468a886b08820fac92a83be802f000482d80990112004200ac00120b602640fe801101e6012c39d8e2f0e6a382439e8ea90a96305417e80c300e200045b080830c6606bc15582d92116028a008c001017200440008071002a025c74880010b9a026404f80a1002e002c4258b270145005e0008247013e049a00ac00100e2091c04f8e91014200546cb809903fa39fc39e8ea924e60574061401580160004050800103f61a4c2a585b310561cfc58d80168023000405c8e910002004400a80179f2a026200ac001048e027c021804080230004008809701420e8c0358247013e365c04c81fd1cfe1cd47048ec10a6a047c0348faf035d004600083a30b9a01ac123809f0a6a06cc09380690235001600080a3140606ba000ce91002e00540028011000207ac0e88b4f055e059a00bce91000200d410c80010446000401a83031f09005600b84d90022000401a80191d2207440da801521960c1c3b48747015a35b41114015801600140fd80011d2200640da812b0022074400b841b002a416c111401586f2005200cc0171eda006c00c8017083600140088001044607440c1858b0266365c58e800b02ce03841d88372803708e400640198992005e00080351d22086200ac21d20c5003e076828312b201344e54005800200d400c82190502100c002802d000a00d40088285001e03dc00a80af0e923adc133821d00350016007800d002200d414281df001e005c00287430eca098c1f68266803746540054017806a077c0088285001e03dc10e80210002086424d801504ce35b43a48eb71dca002c0f68379004a00cc14c81dd002e072458180d2802b0034007c001006a086400d8267001e00540ef813323b2098a00ac001006a086400d8267051201dc01a800f023e000410c885302d60ec400d82671d4a002c141801f0bca100c06d8289007e098c039801d002a06440cc8721058e18943a686a502ea2aea00ec599040a0b0c29884030572078c058822b2289003e01a802f04c2000410c801b04ce14c420180db00220a1414480270bca3a94147800b0506007c2cc8205001e0b0c825816b076200a403b8263006e06440cd82b903c6079c0188f711356085c6fc89a90dd6007201bc011006a0a1420e803f00e6038439287450ece018c02780ba805326344e6813f028213f415889d5073a1bcc4e5401f806a007c0534027806a077c00082190036099c298840301b60044142828904c21b1c0b98599040a0b0c42a80370052040c5e2909502b604ec3598449004e00e201bc03503be098c2478011050a098436380010432006c1338531083a081442a80291d4e1344005828700e603841418833017e25943b2874d02d2201404584ef088204c2014c599040a0b0c298840301b60a24014810f072e4a1491a402980160a0c02389908037004401a828502a2006c0b5802904c604840178261040a1664161803703be051c42a86c70ad615644cd4037806a00bc130802904c604840a880010432125401b800b06fa0a840058001006a0864089849d05062564169893e806f000401a8219080600b635b802c805f00d4000819d043100a600d8001006a086420180db0512004401486b709a604241188523092e113c212901105d900a60058001006a086424d801b02d6036c008828505121664102819d1d5e0b0c130842506fa179402e856b005240a47f540298512036c02e85230bca06741308205080600a4016c44d16c900a62ac86a5029600e451d8a5900a222a453586ef0fd5006e0a88001006a086420180db00220a2400d800b005200b40ef812b0b320bb4102819d10aa09841be803503be004414282610d8e002c141802f201e21fc7f5402f9422048c4c8402d80f2100c01d8926805300d4000821904c6003c01a8001043200a40ce8260805300d40ef8011050a107403a401b800200d410c80db051206b413080290036098a014c03500023b9410c401b802200d4142841d00ea2d3c0ef4019805217340008e911fce06d400881d1044600646b68dfd003500667488001044600440e8821d1fce06d43a187490eca3adc1058599232a002c1b1830706120062015d00f10fe0632014c011053600a41018207046a002c10e800d047e02a475187488053000410980290342041c28340298002084c202919700a601540008213021a08fc090800b00220a6c20e8067046a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33682 : (runProg 6 (evenMask 217) (s33682,get4 s33682 0) p33682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 50] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h52 h56 h68 h71 h74 h82 h85 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u108 (R u98 (R u68 Z1859 68) 98) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s33682 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3749,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1123 85),Z5593,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6945,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨(R u10 Z472 10),Z4171,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u18 (R u10 Z1321 10) 18),Z6042,(R u18 (R u10 Z1321 10) 18),(R u18 (R u10 Z1321 10) 18)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z7123 u71 71),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z700,(R Z4858 u8 8),Z700,Z700⟩,⟨Z1505,Z6313,Z1505,Z1505⟩,⟨Z2430,Z7390,Z2430,Z2430⟩,Z3294⟩,⟨⟨Z820,(R Z5187 u56 56),Z820,Z820⟩,⟨Z1626,Z6592,Z1626,Z1626⟩,⟨(R (R u52 Z2668 52) u56 56),Z7687,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1168,(R Z5648 u56 56),Z1168,Z1168⟩,⟨(R u101 Z1996 101),(R Z7001 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z557 91),(R Z4751 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1384 91),Z6080,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2317 101),(R Z7160 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3186⟩,⟨⟨Z726,(R (R Z4898 u8 8) u56 56),Z726,Z726⟩,⟨Z1526,Z6451,Z1526,Z1526⟩,⟨(R Z2460 u44 44),Z7443,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3317⟩,⟨⟨(R u18 Z898 18),Z5314,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1651,(R Z6624 u104 104),Z1651,Z1651⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7724,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3589⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3840,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5749 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2117,Z7029,Z2117,Z2117⟩,(R u121 Z2979 121)⟩,⟨⟨Z643,(R (R Z4795 u8 8) u56 56),Z643,Z643⟩,⟨(R u27 Z1402 27),(R Z6126 u71 71),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2362,Z7305,Z2362,Z2362⟩,Z3209⟩,⟨⟨Z760,Z5066,Z760,Z760⟩,⟨Z1550,Z6489,Z1550,Z1550⟩,⟨(R u121 Z2525 121),Z7480,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3382⟩,⟨⟨(R u91 Z979 91),(R Z5412 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z6704,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨Z2799,Z7789,Z2799,Z2799⟩,Z3644⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3881,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1245,(R Z5853 u56 56),Z1245,Z1245⟩,⟨(R u108 Z2198 108),(R (R Z7074 u71 71) u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u10 Z677 10),(R Z4831 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1473 u21 21),Z6246,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2392,Z7352,Z2392,Z2392⟩,Z3260⟩,⟨⟨(R Z799 u8 8),(R Z5123 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1590 91),Z6525,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2632,Z7658,Z2632,Z2632⟩,Z3437⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z5468 u100 100),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z6921,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2841,Z7835,Z2841,Z2841⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3755,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1130 85),Z5601,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1958,Z6976,Z1958,Z1958⟩,(R u121 Z2931 121)⟩,⟨⟨(R u10 (R Z483 u2 2) 10),Z4319,(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨(R Z1355 u82 82),Z6054,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u37 Z2281 37),(R (R Z7137 u71 71) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3155⟩,⟨⟨Z707,(R (R (R Z4864 u8 8) u56 56) u100 100),Z707,Z707⟩,⟨Z1509,(R Z6318 u104 104),Z1509,Z1509⟩,⟨Z2434,(R Z7426 u104 104),Z2434,Z2434⟩,Z3298⟩,⟨⟨Z826,Z5191,Z826,Z826⟩,⟨Z1630,Z6598,Z1630,Z1630⟩,⟨Z2700,Z7702,Z2700,Z2700⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3816,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u85 Z1175 85),Z5661,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7007,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u10 Z577 10),(R Z4756 u8 8),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1389 91),Z6090,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,(R Z7165 u71 71),Z2329,Z2329⟩,Z3196⟩,⟨⟨Z732,(R Z4903 u8 8),Z732,Z732⟩,⟨Z1533,Z6459,Z1533,Z1533⟩,⟨(R u108 Z2467 108),Z7458,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3325⟩,⟨⟨(R u18 (R Z907 u2 2) 18),Z5345,(R u18 (R Z907 u2 2) 18),(R u18 (R Z907 u2 2) 18)⟩,⟨Z1655,Z6654,Z1655,Z1655⟩,⟨Z2762,Z7731,Z2762,Z2762⟩,Z3599⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3859,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1228,(R (R Z5779 u56 56) u100 100),Z1228,Z1228⟩,⟨(R u108 Z2144 108),Z7036,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z2998⟩,⟨⟨Z656,(R (R Z4803 u8 8) u100 100),Z656,Z656⟩,⟨(R u91 Z1423 91),(R (R Z6138 u71 71) u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2374,(R Z7335 u104 104),Z2374,Z2374⟩,Z3233⟩,⟨⟨Z773,Z5090,Z773,Z773⟩,⟨(R u27 Z1554 27),Z6497,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2552 52),Z7487,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3388⟩,⟨⟨Z989,Z5431,Z989,Z989⟩,⟨Z1786,(R Z6886 u71 71),Z1786,Z1786⟩,⟨Z2803,Z7796,Z2803,Z2803⟩,Z3654⟩⟩,⟨⟨⟨Z393,Z3886,Z393,Z393⟩,⟨Z1252,(R Z5863 u56 56),Z1252,Z1252⟩,⟨Z2222,(R Z7080 u71 71),Z2222,Z2222⟩,Z3105⟩,⟨⟨Z681,(R Z4838 u8 8),Z681,Z681⟩,⟨(R u85 Z1481 85),Z6260,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2403,Z7367,Z2403,Z2403⟩,Z3265⟩,⟨⟨Z804,Z5131,Z804,Z804⟩,⟨(R u91 Z1597 91),Z6531,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2644 u116 116),(R Z7664 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3446⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z5490 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1883 37),Z6927,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2854,Z7842,Z2854,Z2854⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1137,Z5607,Z1137,Z1137⟩,⟨(R u37 Z1962 37),Z6981,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u27 Z518 27),(R Z4539 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1363 27),Z6065,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2294 37),(R Z7143 u71 71),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3168⟩,⟨⟨Z717,(R (R Z4885 u8 8) u56 56),Z717,Z717⟩,⟨Z1514,Z6326,Z1514,Z1514⟩,⟨Z2439,Z7432,Z2439,Z2439⟩,Z3307⟩,⟨⟨Z830,Z5246,Z830,Z830⟩,⟨Z1641,(R Z6610 u104 104),Z1641,Z1641⟩,⟨(R Z2722 u21 21),(R Z7707 u104 104),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3822,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1183,(R Z5704 u56 56),Z1183,Z1183⟩,⟨(R u57 Z2067 57),(R Z7013 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z608 68),(R Z4765 u8 8),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1393 91),Z6095,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,(R Z7172 u71 71),Z2345,Z2345⟩,Z3200⟩,⟨⟨Z738,(R Z4981 u100 100),Z738,Z738⟩,⟨Z1539,(R Z6463 u104 104),Z1539,Z1539⟩,⟨(R u108 Z2474 108),(R Z7463 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3339⟩,⟨⟨(R u27 Z947 27),(R Z5393 u56 56),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6666,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2778 u38 38),(R Z7773 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3604⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3866,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1235,Z5797,Z1235,Z1235⟩,⟨(R u108 (R u98 Z2157 98) 108),(R (R Z7060 u71 71) u104 104),(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z669 u69 69),(R Z4810 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1427 91),(R Z6148 u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2378,Z7341,Z2378,Z2378⟩,Z3245⟩,⟨⟨Z777,Z5096,Z777,Z777⟩,⟨(R u27 Z1565 27),(R Z6503 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2589 u82 82) u116 116),Z7638,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3415⟩,⟨⟨(R u52 (R u18 Z1004 18) 52),(R Z5439 u56 56),(R u52 (R u18 Z1004 18) 52),(R u52 (R u18 Z1004 18) 52)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z6893 u71 71) u104 104),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2821,(R Z7807 u104 104),Z2821,Z2821⟩,Z3661⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),(R Z3991 u8 8),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5871 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2256 108),(R (R Z7110 u71 71) u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u57 Z3116 57)⟩,⟨⟨Z685,(R Z4844 u8 8),Z685,Z685⟩,⟨(R u85 Z1488 85),Z6270,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2411,(R Z7372 u104 104),Z2411,Z2411⟩,Z3271⟩,⟨⟨Z812,(R Z5144 u56 56),Z812,Z812⟩,⟨Z1608,(R Z6571 u104 104),Z1608,Z1608⟩,⟨(R u52 Z2650 52),Z7675,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3470⟩,⟨⟨(R u18 Z1108 18),(R Z5503 u56 56),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1891 101),Z6934,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2858,Z3721⟩⟩⟩,⟨⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨Z1154,(R Z5634 u56 56),Z1154,Z1154⟩,⟨(R u37 Z1972 37),Z6987,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z544 91),(R Z4715 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),(R Z6072 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),(R (R Z7149 u71 71) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3175⟩,⟨⟨Z721,(R (R Z4890 u8 8) u56 56),Z721,Z721⟩,⟨Z1520,Z6341,Z1520,Z1520⟩,⟨Z2449,Z7438,Z2449,Z2449⟩,Z3313⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5303 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1647,(R Z6619 u104 104),Z1647,Z1647⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7718,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3574⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),Z3833,(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,⟨Z1201,Z5736,Z1201,Z1201⟩,⟨(R u121 Z2096 121),Z7024,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2975 121)⟩,⟨⟨Z634,(R Z4771 u8 8),Z634,Z634⟩,⟨(R u27 Z1398 27),(R Z6106 u71 71),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2353 u38 38),(R Z7299 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3205⟩,⟨⟨Z751,(R Z5038 u56 56),Z751,Z751⟩,⟨Z1546,Z6474,Z1546,Z1546⟩,⟨(R u57 Z2499 57),Z7474,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3375⟩,⟨⟨(R u91 Z970 91),Z5405,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),Z6681,(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,⟨Z2790,Z7784,Z2790,Z2790⟩,Z3616⟩⟩,⟨⟨⟨Z318,Z3875,Z318,Z318⟩,⟨Z1239,(R Z5843 u56 56),Z1239,Z1239⟩,⟨Z2188,(R Z7066 u71 71),Z2188,Z2188⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z673,(R (R Z4816 u8 8) u100 100),Z673,Z673⟩,⟨Z1447,(R Z6160 u71 71),Z1447,Z1447⟩,⟨Z2382,Z7347,Z2382,Z2382⟩,Z3253⟩,⟨⟨Z789,Z5116,Z789,Z789⟩,⟨(R u91 Z1580 91),Z6514,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2600 52),(R Z7652 u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3425⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5447,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z1817 u97 97),(R Z6899 u71 71),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2831 u56 56),(R Z7815 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z4107 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6032 u71 71),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2268 108),(R Z7117 u71 71),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z689 10),(R Z4852 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1501,Z6302,Z1501,Z1501⟩,⟨Z2426,Z7383,Z2426,Z2426⟩,Z3280⟩,⟨⟨Z816,Z5175,Z816,Z816⟩,⟨Z1620,Z6580,Z1620,Z1620⟩,⟨(R u52 Z2657 52),Z7680,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3488⟩,⟨⟨(R u18 Z1112 18),Z5580,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u101 Z1901 101),Z6940,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2900,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3750,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1124 85),(R Z5594 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1939 101),Z6971,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u10 Z475 10),(R Z4175 u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u18 (R u10 Z1324 10) 18),Z6043,(R u18 (R u10 Z1324 10) 18),(R u18 (R u10 Z1324 10) 18)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z7125 u71 71),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z701,(R (R Z4860 u8 8) u100 100),Z701,Z701⟩,⟨Z1506,Z6314,Z1506,Z1506⟩,⟨Z2431,Z7395,Z2431,Z2431⟩,Z3295⟩,⟨⟨Z821,(R Z5188 u56 56),Z821,Z821⟩,⟨Z1627,Z6593,Z1627,Z1627⟩,⟨(R (R u52 Z2669 52) u56 56),(R Z7697 u104 104),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1169 u21 21),(R Z5649 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1998 101),Z7003,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z558 91),(R Z4752 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1385 91),Z6081,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),(R Z7161 u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3188⟩,⟨⟨Z728,(R (R Z4899 u8 8) u56 56),Z728,Z728⟩,⟨Z1528,Z6452,Z1528,Z1528⟩,⟨(R u108 Z2462 108),(R Z7453 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3319⟩,⟨⟨(R u18 Z901 18),Z5320,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1652,(R Z6626 u104 104),Z1652,Z1652⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7725,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3591⟩⟩,⟨⟨⟨Z247,Z3841,Z247,Z247⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5769 u100 100),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u10 Z2124 10),Z7030,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z2980 121)⟩,⟨⟨Z645,(R Z4799 u8 8),Z645,Z645⟩,⟨(R u27 Z1404 27),(R Z6134 u71 71),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2365,Z7306,Z2365,Z2365⟩,Z3210⟩,⟨⟨Z766,(R Z5069 u56 56),Z766,Z766⟩,⟨Z1551,Z6490,Z1551,Z1551⟩,⟨(R u121 Z2529 121),Z7481,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3384⟩,⟨⟨(R u91 Z980 91),(R Z5413 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1765,Z6706,Z1765,Z1765⟩,⟨Z2800,Z7790,Z2800,Z2800⟩,Z3645⟩⟩,⟨⟨⟨Z326,Z3882,Z326,Z326⟩,⟨Z1246,Z5854,Z1246,Z1246⟩,⟨(R u108 Z2201 108),(R Z7076 u71 71),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u10 Z678 10),(R Z4833 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u85 Z1475 85),Z6248,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2394,(R Z7362 u104 104),Z2394,Z2394⟩,Z3262⟩,⟨⟨(R Z801 u8 8),Z5125,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1591 91),Z6526,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2639,Z7659,Z2639,Z2639⟩,Z3441⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R (R Z5469 u56 56) u100 100),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z6923,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2842,Z7836,Z2842,Z2842⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1131 85),Z5603,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1959 37),Z6977,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u10 (R Z484 u2 2) 10),(R Z4353 u56 56),(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R Z1356 u74 74),Z6055,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2284 37),(R Z7139 u71 71),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3158⟩,⟨⟨Z711,(R (R Z4867 u8 8) u100 100),Z711,Z711⟩,⟨Z1511,(R Z6319 u104 104),Z1511,Z1511⟩,⟨Z2435,Z7428,Z2435,Z2435⟩,Z3299⟩,⟨⟨Z827,Z5192,Z827,Z827⟩,⟨Z1631,Z6600,Z1631,Z1631⟩,⟨(R u37 Z2703 37),Z7703,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1176 85),(R Z5689 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7008,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4757 u8 8),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1390 91),Z6092,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2332,(R Z7166 u71 71),Z2332,Z2332⟩,Z3197⟩,⟨⟨Z733,(R Z4917 u56 56),Z733,Z733⟩,⟨Z1534,Z6460,Z1534,Z1534⟩,⟨(R u108 Z2468 108),Z7459,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3326⟩,⟨⟨(R u18 (R Z908 u2 2) 18),Z5350,(R u18 (R Z908 u2 2) 18),(R u18 (R Z908 u2 2) 18)⟩,⟨Z1656,Z6662,Z1656,Z1656⟩,⟨(R (R Z2774 u38 38) u56 56),Z7732,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3601⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z3860,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1232,(R Z5781 u100 100),Z1232,Z1232⟩,⟨(R u108 (R u98 Z2145 98) 108),(R Z7053 u71 71),(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z665 u69 69),(R Z4806 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1424 91),(R (R Z6139 u71 71) u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2375,Z7337,Z2375,Z2375⟩,Z3234⟩,⟨⟨(R Z774 u71 71),Z5091,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u27 Z1558 27),Z6498,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 (R u18 Z2554 18) 52),Z7634,(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩,Z3390⟩,⟨⟨(R u18 Z990 18),Z5432,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1787,(R Z6889 u71 71),Z1787,Z1787⟩,⟨Z2804,(R Z7803 u104 104),Z2804,Z2804⟩,Z3656⟩⟩,⟨⟨⟨(R u68 Z396 68),Z3888,(R u68 Z396 68),(R u68 Z396 68)⟩,⟨Z1253,(R Z5865 u56 56),Z1253,Z1253⟩,⟨(R u108 Z2250 108),(R Z7081 u71 71),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u10 Z682 10),(R (R Z4839 u8 8) u100 100),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u85 Z1482 85),(R Z6262 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2404,Z7368,Z2404,Z2404⟩,Z3267⟩,⟨⟨Z805,(R Z5134 u56 56),Z805,Z805⟩,⟨(R u91 Z1598 91),Z6532,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2645 u116 116),(R Z7665 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3447⟩,⟨⟨Z1095,(R Z5495 u56 56),Z1095,Z1095⟩,⟨(R u37 Z1885 37),Z6929,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2855,Z7846,Z2855,Z2855⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1141,(R Z5610 u100 100),Z1141,Z1141⟩,⟨(R u37 Z1969 37),Z6983,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u27 Z522 27),(R Z4563 u100 100),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1377 27),Z6066,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2296 37),(R Z7144 u71 71),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3172⟩,⟨⟨(R Z718 u74 74),(R Z4886 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1515,Z6328,Z1515,Z1515⟩,⟨Z2443,Z7433,Z2443,Z2443⟩,Z3308⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R Z5264 u56 56),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1642,(R Z6612 u104 104),Z1642,Z1642⟩,⟨(R u101 Z2729 101),(R Z7709 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z3823,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R u85 Z1187 85),(R Z5710 u100 100),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u57 Z2076 57),(R Z7014 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u108 (R u68 Z609 68) 108),(R Z4766 u8 8),(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1394,Z6096,Z1394,Z1394⟩,⟨(R Z2350 u38 38),Z7295,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3201⟩,⟨⟨Z739,(R Z5002 u100 100),Z739,Z739⟩,⟨Z1540,(R Z6464 u104 104),Z1540,Z1540⟩,⟨Z2477,(R Z7465 u104 104),Z2477,Z2477⟩,Z3341⟩,⟨⟨(R u27 Z954 27),(R Z5399 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6668,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7774 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3868,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1236,(R Z5798 u56 56),Z1236,Z1236⟩,⟨(R u98 Z2160 98),(R Z7062 u71 71),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z670 u69 69),(R Z4811 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1428 91),(R Z6150 u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2379,Z7342,Z2379,Z2379⟩,Z3246⟩,⟨⟨Z783,(R Z5098 u56 56),Z783,Z783⟩,⟨(R u27 Z1566 27),(R Z6504 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,Z7640,Z2594,Z2594⟩,Z3417⟩,⟨⟨(R u52 Z1007 52),Z5441,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6895 u71 71),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R Z2827 u56 56),(R Z7809 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3663⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4023 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5878,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2261 108),(R Z7112 u71 71),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z686,(R (R Z4845 u8 8) u56 56),Z686,Z686⟩,⟨(R u85 Z1493 85),Z6272,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2416,(R Z7374 u104 104),Z2416,Z2416⟩,Z3274⟩,⟨⟨Z813,Z5146,Z813,Z813⟩,⟨Z1614,(R Z6572 u104 104),Z1614,Z1614⟩,⟨(R u52 Z2651 52),Z7676,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3471⟩,⟨⟨Z1109,(R Z5504 u56 56),Z1109,Z1109⟩,⟨(R u101 Z1892 101),Z6935,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2887,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3803,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1156,Z5636,Z1156,Z1156⟩,⟨(R u37 Z1973 37),Z6989,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z550 91),(R Z4719 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1381 91),Z6077,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),(R (R Z7150 u71 71) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3178⟩,⟨⟨(R Z722 u74 74),(R Z4892 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1521,Z6342,Z1521,Z1521⟩,⟨Z2450,Z7439,Z2450,Z2450⟩,Z3314⟩,⟨⟨(R u18 Z884 18),Z5306,(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z1648,(R Z6620 u104 104),Z1648,Z1648⟩,⟨(R u101 Z2738 101),Z7720,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3575⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u100 100),Z3835,(R (R u68 (R Z193 u66 66) 68) u100 100),(R (R u68 (R Z193 u66 66) 68) u100 100)⟩,⟨Z1203,(R Z5743 u56 56),Z1203,Z1203⟩,⟨(R u121 Z2100 121),Z7025,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2976 121)⟩,⟨⟨Z639,(R (R Z4774 u8 8) u100 100),Z639,Z639⟩,⟨(R u27 Z1399 27),(R Z6108 u71 71),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2354 u38 38),Z7301,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3206⟩,⟨⟨Z753,(R Z5047 u56 56),Z753,Z753⟩,⟨Z1547,Z6482,Z1547,Z1547⟩,⟨(R u121 Z2516 121),Z7476,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3376⟩,⟨⟨(R u91 Z971 91),(R Z5408 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),Z6684,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100)⟩,⟨Z2792,Z7785,Z2792,Z2792⟩,Z3619⟩⟩,⟨⟨⟨Z320,Z3876,Z320,Z320⟩,⟨Z1240,(R Z5847 u56 56),Z1240,Z1240⟩,⟨(R Z2193 u44 44),(R Z7070 u71 71),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3052⟩,⟨⟨Z674,(R Z4826 u8 8),Z674,Z674⟩,⟨(R Z1468 u21 21),(R Z6161 u71 71),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2385,Z7348,Z2385,Z2385⟩,Z3257⟩,⟨⟨Z793,(R Z5117 u100 100),Z793,Z793⟩,⟨(R u91 Z1584 91),Z6516,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2604 52),Z7654,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3432⟩,⟨⟨(R u85 Z1069 85),Z5452,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u52 Z1824 52),(R Z6900 u71 71),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2837,(R Z7816 u104 104),Z2837,Z2837⟩,Z3689⟩⟩,⟨⟨⟨(R Z455 u74 74),Z4119,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6037,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z7119 u71 71),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u10 Z690 10),(R (R Z4855 u8 8) u56 56),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1502,Z6305,Z1502,Z1502⟩,⟨Z2427,Z7385,Z2427,Z2427⟩,Z3283⟩,⟨⟨Z817,Z5176,Z817,Z817⟩,⟨Z1621,Z6582,Z1621,Z1621⟩,⟨(R u52 Z2661 52),Z7681,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3489⟩,⟨⟨(R u18 Z1113 18),(R Z5583 u56 56),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z6941,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R (R Z2906 u104 104) u116 116),Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3752,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1125 85),Z5596,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1940 101),Z6973,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z4187,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u18 (R u10 Z1327 10) 18),Z6044,(R u18 (R u10 Z1327 10) 18),(R u18 (R u10 Z1327 10) 18)⟩,⟨Z2276,(R Z7126 u71 71),Z2276,Z2276⟩,(R u121 Z3144 121)⟩,⟨⟨Z705,(R (R Z4861 u8 8) u100 100),Z705,Z705⟩,⟨Z1507,Z6316,Z1507,Z1507⟩,⟨Z2432,Z7423,Z2432,Z2432⟩,Z3296⟩,⟨⟨Z823,(R Z5189 u56 56),Z823,Z823⟩,⟨Z1628,Z6594,Z1628,Z1628⟩,⟨(R (R u52 Z2670 52) u56 56),Z7699,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3813,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1170 u21 21),Z5656,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2009 u71 71) u104 104),Z7004,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,(R u121 Z2945 121)⟩,⟨⟨Z565,(R Z4753 u8 8),Z565,Z565⟩,⟨(R u91 Z1387 91),Z6082,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),(R Z7162 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3192⟩,⟨⟨Z729,(R (R Z4900 u8 8) u56 56),Z729,Z729⟩,⟨Z1529,Z6457,Z1529,Z1529⟩,⟨Z2464,Z7455,Z2464,Z2464⟩,Z3321⟩,⟨⟨(R u18 (R Z904 u2 2) 18),Z5322,(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨Z1653,(R Z6628 u104 104),Z1653,Z1653⟩,⟨Z2753,Z7726,Z2753,Z2753⟩,Z3593⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3854,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z5770 u56 56) u100 100),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u10 Z2136 10),Z7034,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u121 Z2981 121)⟩,⟨⟨Z647,(R Z4800 u8 8),Z647,Z647⟩,⟨(R u91 Z1421 91),(R Z6136 u71 71),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2368,Z7332,Z2368,Z2368⟩,Z3211⟩,⟨⟨(R Z771 u71 71),Z5073,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1552,Z6491,Z1552,Z1552⟩,⟨(R Z2537 u97 97),Z7482,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3385⟩,⟨⟨(R u91 Z982 91),(R Z5414 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1773,Z6709,Z1773,Z1773⟩,⟨Z2801,Z7794,Z2801,Z2801⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z390 68),Z3883,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1249,(R Z5857 u56 56),Z1249,Z1249⟩,⟨(R u108 Z2203 108),(R Z7077 u71 71),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z679,(R (R Z4834 u8 8) u56 56),Z679,Z679⟩,⟨Z1476,Z6257,Z1476,Z1476⟩,⟨Z2398,Z7364,Z2398,Z2398⟩,Z3263⟩,⟨⟨(R Z802 u8 8),Z5126,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1592 91),Z6529,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2641 u116 116),(R Z7661 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3443⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z5477 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1881 37),(R Z6924 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2850,Z7840,Z2850,Z2850⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1135,(R Z5604 u56 56),Z1135,Z1135⟩,⟨(R u37 Z1960 37),Z6979,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u10 (R Z485 u2 2) 10),(R Z4355 u56 56),(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R (R Z1357 u74 74) u82 82),Z6056,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u37 Z2285 37),(R Z7140 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3160⟩,⟨⟨Z712,(R (R Z4872 u8 8) u56 56),Z712,Z712⟩,⟨Z1512,(R Z6320 u104 104),Z1512,Z1512⟩,⟨Z2437,Z7429,Z2437,Z2437⟩,Z3301⟩,⟨⟨Z828,Z5209,Z828,Z828⟩,⟨Z1635,(R Z6606 u104 104),Z1635,Z1635⟩,⟨(R u37 Z2706 37),Z7704,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1178 85),Z5691,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z7010 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z596 68),(R Z4761 u8 8),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1391 91),Z6093,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2335,(R Z7170 u71 71),Z2335,Z2335⟩,Z3198⟩,⟨⟨Z734,(R Z4948 u56 56),Z734,Z734⟩,⟨Z1535,(R Z6461 u104 104),Z1535,Z1535⟩,⟨Z2471,Z7460,Z2471,Z2471⟩,Z3327⟩,⟨⟨(R u18 (R Z909 u2 2) 18),(R Z5369 u56 56),(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨Z1657,Z6664,Z1657,Z1657⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7770 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3602⟩⟩,⟨⟨⟨Z287,Z3861,Z287,Z287⟩,⟨Z1233,(R (R Z5783 u56 56) u100 100),Z1233,Z1233⟩,⟨(R u108 (R u98 Z2154 98) 108),(R Z7056 u71 71),(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z666 u69 69),(R Z4807 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1425 91),(R (R Z6140 u71 71) u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2376,Z7338,Z2376,Z2376⟩,Z3239⟩,⟨⟨(R Z775 u71 71),(R Z5092 u100 100),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u27 Z1559 27),(R Z6501 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2573 98),(R Z7635 u104 104),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3412⟩,⟨⟨(R u18 Z1000 18),Z5436,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1788,(R Z6890 u71 71),Z1788,Z1788⟩,⟨Z2805,(R Z7805 u104 104),Z2805,Z2805⟩,Z3658⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u104 104),Z3890,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1254,(R Z5869 u56 56),Z1254,Z1254⟩,⟨(R u108 Z2252 108),(R Z7107 u71 71),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u10 Z683 10),(R Z4842 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1483,(R Z6263 u104 104),Z1483,Z1483⟩,⟨Z2406,Z7369,Z2406,Z2406⟩,Z3268⟩,⟨⟨Z806,Z5136,Z806,Z806⟩,⟨Z1603,(R Z6569 u104 104),Z1603,Z1603⟩,⟨Z2646,(R Z7666 u104 104),Z2646,Z2646⟩,Z3449⟩,⟨⟨(R u18 Z1106 18),(R Z5499 u56 56),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6930,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2856,Z7847,Z2856,Z2856⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1147 u82 82),(R (R Z5613 u56 56) u100 100),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1970 37),(R Z6984 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u27 Z531 27),(R Z4659 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),Z6068,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2304 101),(R (R Z7146 u71 71) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3173⟩,⟨⟨(R Z719 u74 74),(R Z4887 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1517,Z6329,Z1517,Z1517⟩,⟨Z2444,Z7435,Z2444,Z2444⟩,Z3311⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R (R Z5273 u56 56) u100 100),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1643,(R Z6617 u104 104),Z1643,Z1643⟩,⟨(R u101 Z2732 101),(R Z7710 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3551⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u100 100),Z3824,(R (R u68 (R Z189 u66 66) 68) u100 100),(R (R u68 (R Z189 u66 66) 68) u100 100)⟩,⟨(R u85 Z1189 85),(R Z5728 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2086,(R Z7015 u104 104),Z2086,Z2086⟩,(R u121 Z2973 121)⟩,⟨⟨(R u108 (R u68 Z611 68) 108),(R Z4767 u8 8),(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u27 Z1395 27),Z6098,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2351 u38 38),Z7296,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3202⟩,⟨⟨Z742,(R (R Z5017 u56 56) u100 100),Z742,Z742⟩,⟨Z1542,Z6470,Z1542,Z1542⟩,⟨(R u108 Z2480 108),(R Z7466 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3372⟩,⟨⟨(R u91 Z964 91),Z5403,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6678,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2780,(R Z7775 u104 104),Z2780,Z2780⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3873,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1237,(R Z5813 u56 56),Z1237,Z1237⟩,⟨Z2170,(R Z7063 u71 71),Z2170,Z2170⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z671,(R Z4812 u8 8),Z671,Z671⟩,⟨(R u91 Z1429 91),(R Z6152 u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2380,Z7344,Z2380,Z2380⟩,Z3247⟩,⟨⟨Z784,Z5100,Z784,Z784⟩,⟨(R u27 Z1570 27),Z6509,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2595 52),Z7641,(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3418⟩,⟨⟨(R u68 Z1021 68),Z5442,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6896 u71 71),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R Z2829 u56 56),(R Z7810 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3666⟩⟩,⟨⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4033 u8 8) u56 56),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5907,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2262 108),(R Z7113 u71 71),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z687,(R Z4847 u8 8),Z687,Z687⟩,⟨Z1496,Z6282,Z1496,Z1496⟩,⟨Z2417,(R Z7375 u104 104),Z2417,Z2417⟩,Z3276⟩,⟨⟨Z814,(R (R Z5153 u56 56) u100 100),Z814,Z814⟩,⟨Z1617,Z6577,Z1617,Z1617⟩,⟨(R u52 Z2655 52),Z7677,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3472⟩,⟨⟨Z1110,(R Z5505 u56 56),Z1110,Z1110⟩,⟨(R u101 Z1895 101),Z6937,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2889,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3805,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1158,(R Z5639 u56 56),Z1158,Z1158⟩,⟨(R u37 Z1974 37),Z6990,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4741 u8 8) u100 100),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1382 91),Z6078,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2313 101),(R (R Z7151 u71 71) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3180⟩,⟨⟨(R Z723 u74 74),(R Z4893 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1524,Z6449,Z1524,Z1524⟩,⟨Z2451,Z7441,Z2451,Z2451⟩,Z3315⟩,⟨⟨(R u18 Z885 18),(R Z5307 u56 56),(R u18 Z885 18),(R u18 Z885 18)⟩,⟨Z1649,(R Z6621 u104 104),Z1649,Z1649⟩,⟨(R u101 Z2740 101),Z7721,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3578⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3837,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1212,(R Z5747 u56 56),Z1212,Z1212⟩,⟨(R u121 Z2106 121),Z7026,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2977 121)⟩,⟨⟨Z640,(R Z4777 u8 8),Z640,Z640⟩,⟨(R u27 Z1400 27),(R Z6110 u71 71),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2355 u38 38),Z7302,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3207⟩,⟨⟨Z754,(R Z5053 u56 56),Z754,Z754⟩,⟨Z1548,Z6485,Z1548,Z1548⟩,⟨(R u121 Z2519 121),Z7477,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3378⟩,⟨⟨(R u91 Z973 91),Z5409,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),Z6701,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100)⟩,⟨Z2796,Z7786,Z2796,Z2796⟩,Z3620⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3879,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1241,(R Z5848 u56 56),Z1241,Z1241⟩,⟨(R Z2194 u44 44),(R Z7071 u71 71),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u52 Z3067 52)⟩,⟨⟨Z675,(R Z4827 u8 8),Z675,Z675⟩,⟨(R Z1469 u21 21),Z6234,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2386,Z7350,Z2386,Z2386⟩,Z3258⟩,⟨⟨Z796,Z5120,Z796,Z796⟩,⟨(R u91 Z1585 91),Z6522,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2606,Z7655,Z2606,Z2606⟩,Z3434⟩,⟨⟨(R u85 Z1070 85),Z5457,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z1840 u4 4) u34 34) u44 44),Z6917,(R (R (R Z1840 u4 4) u34 34) u44 44),(R (R (R Z1840 u4 4) u34 34) u44 44)⟩,⟨Z2839,(R Z7817 u104 104),Z2839,Z2839⟩,Z3690⟩⟩,⟨⟨⟨(R u10 Z462 10),Z4123,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6038,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2272 108),(R (R Z7120 u71 71) u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z691,(R Z4856 u8 8),Z691,Z691⟩,⟨Z1503,Z6306,Z1503,Z1503⟩,⟨Z2428,Z7386,Z2428,Z2428⟩,(R Z3285 u56 56)⟩,⟨⟨Z818,Z5177,Z818,Z818⟩,⟨Z1622,Z6584,Z1622,Z1622⟩,⟨(R u52 Z2663 52),Z7685,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3491⟩,⟨⟨(R u18 Z1114 18),Z5587,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6943,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R (R Z2908 u104 104) u116 116),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3754,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1129 85),(R Z5598 u100 100),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1941 101),(R Z6974 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u10 (R Z481 u2 2) 10),(R Z4239 u56 56),(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R (R Z1354 u74 74) u82 82),Z6053,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u37 Z2278 37),(R Z7127 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3150 121)⟩,⟨⟨Z706,(R (R Z4863 u8 8) u100 100),Z706,Z706⟩,⟨Z1508,(R Z6317 u104 104),Z1508,Z1508⟩,⟨Z2433,Z7425,Z2433,Z2433⟩,Z3297⟩,⟨⟨Z824,Z5190,Z824,Z824⟩,⟨Z1629,Z6596,Z1629,Z1629⟩,⟨(R (R u52 Z2673 52) u56 56),Z7700,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3814,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1174 u21 21),(R Z5659 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R Z2032 u38 38) u56 56),Z7006,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u10 Z566 10),(R Z4755 u8 8),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u91 Z1388 91),Z6084,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,(R Z7164 u71 71),Z2325,Z2325⟩,Z3193⟩,⟨⟨Z731,(R Z4901 u8 8),Z731,Z731⟩,⟨Z1530,Z6458,Z1530,Z1530⟩,⟨Z2465,Z7456,Z2465,Z2465⟩,Z3323⟩,⟨⟨(R u18 (R Z906 u2 2) 18),(R Z5323 u56 56),(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨Z1654,Z6653,Z1654,Z1654⟩,⟨Z2758,Z7730,Z2758,Z2758⟩,Z3596⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3858,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5775 u56 56) u100 100),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R Z2138 u34 34) u44 44),Z7035,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z654,(R Z4802 u8 8),Z654,Z654⟩,⟨(R u91 Z1422 91),(R (R Z6137 u71 71) u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2371,Z7334,Z2371,Z2371⟩,Z3219⟩,⟨⟨(R Z772 u71 71),Z5089,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1553,Z6492,Z1553,Z1553⟩,⟨Z2541,Z7486,Z2541,Z2541⟩,Z3386⟩,⟨⟨Z985,Z5418,Z985,Z985⟩,⟨Z1775,(R Z6885 u71 71),Z1775,Z1775⟩,⟨Z2802,Z7795,Z2802,Z2802⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z391 68),Z3884,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1251,(R Z5858 u56 56),Z1251,Z1251⟩,⟨(R u108 Z2205 108),(R Z7079 u71 71),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z680,(R Z4836 u8 8),Z680,Z680⟩,⟨Z1477,Z6258,Z1477,Z1477⟩,⟨Z2401,Z7365,Z2401,Z2401⟩,Z3264⟩,⟨⟨(R Z803 u8 8),Z5127,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1596 91),Z6530,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2642 u116 116),(R Z7662 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3445⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R Z5484 u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1882 37),Z6926,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2853,Z7841,Z2853,Z2853⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3760,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1136,Z5606,Z1136,Z1136⟩,⟨(R u37 Z1961 37),Z6980,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2934 121)⟩,⟨⟨Z512,Z4367,Z512,Z512⟩,⟨(R (R Z1358 u74 74) u82 82),Z6058,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u37 Z2291 37),(R Z7142 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3166⟩,⟨⟨Z713,(R Z4883 u8 8),Z713,Z713⟩,⟨Z1513,Z6325,Z1513,Z1513⟩,⟨Z2438,Z7431,Z2438,Z2438⟩,Z3303⟩,⟨⟨Z829,(R Z5218 u56 56),Z829,Z829⟩,⟨Z1640,(R Z6608 u104 104),Z1640,Z1640⟩,⟨(R u37 Z2708 37),(R Z7706 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3820,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1181,(R Z5703 u56 56),Z1181,Z1181⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z7011 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R (R Z4764 u8 8) u56 56),(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u91 Z1392 91),Z6094,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2341,(R Z7171 u71 71),Z2341,Z2341⟩,Z3199⟩,⟨⟨Z735,(R Z4962 u56 56),Z735,Z735⟩,⟨Z1536,(R Z6462 u104 104),Z1536,Z1536⟩,⟨(R u108 Z2473 108),(R Z7462 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3337⟩,⟨⟨(R u27 Z945 27),(R (R Z5378 u56 56) u100 100),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1658,Z6665,Z1658,Z1658⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7771 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3603⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3863,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1234,(R (R Z5785 u56 56) u100 100),Z1234,Z1234⟩,⟨(R u108 Z2155 108),(R Z7059 u71 71),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z668 u69 69),(R (R Z4809 u8 8) u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1426 91),(R Z6146 u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2377,Z7340,Z2377,Z2377⟩,Z3240⟩,⟨⟨(R Z776 u71 71),Z5095,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1560 27),(R Z6502 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u98 Z2584 98),Z7637,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3413⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),Z5438,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨Z1791,(R Z6892 u71 71),Z1791,Z1791⟩,⟨Z2806,(R Z7806 u104 104),Z2806,Z2806⟩,Z3660⟩⟩,⟨⟨⟨Z406,Z3891,Z406,Z406⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5870 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2253 108),(R Z7109 u71 71),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z684 10),(R Z4843 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u85 Z1487 85),(R Z6264 u104 104),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2408,(R Z7371 u104 104),Z2408,Z2408⟩,Z3270⟩,⟨⟨Z811,Z5141,Z811,Z811⟩,⟨Z1606,(R Z6570 u104 104),Z1606,Z1606⟩,⟨(R u52 Z2649 52),Z7673,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3469⟩,⟨⟨(R u18 Z1107 18),Z5500,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u101 Z1889 101),Z6931,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2857,Z7848,Z2857,Z2857⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3795,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z1148,(R Z5616 u100 100),Z1148,Z1148⟩,⟨(R u37 Z1971 37),Z6986,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2938 121)⟩,⟨⟨Z534,(R Z4711 u56 56),Z534,Z534⟩,⟨(R u91 Z1379 91),(R Z6070 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),(R (R Z7147 u71 71) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3174⟩,⟨⟨(R Z720 u74 74),(R Z4888 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1518,Z6338,Z1518,Z1518⟩,⟨Z2445,(R Z7436 u104 104),Z2445,Z2445⟩,Z3312⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5294 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1646,(R Z6618 u104 104),Z1646,Z1646⟩,⟨(R u101 Z2734 101),(R Z7711 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3572⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u100 100),Z3830,(R (R u68 (R Z190 u66 66) 68) u100 100),(R (R u68 (R Z190 u66 66) 68) u100 100)⟩,⟨(R Z1199 u71 71),(R Z5734 u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u121 Z2093 121),Z7022,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2974 121)⟩,⟨⟨Z618,(R Z4770 u8 8),Z618,Z618⟩,⟨(R u27 Z1397 27),Z6100,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2352,Z7298,Z2352,Z2352⟩,Z3204⟩,⟨⟨Z744,(R Z5019 u100 100),Z744,Z744⟩,⟨Z1544,Z6472,Z1544,Z1544⟩,⟨(R Z2485 u104 104),(R Z7467 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3373⟩,⟨⟨(R u91 Z967 91),(R Z5404 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1755 98),Z6680,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2784,Z7782,Z2784,Z2784⟩,Z3615⟩⟩,⟨⟨⟨Z317,Z3874,Z317,Z317⟩,⟨Z1238,(R Z5834 u56 56),Z1238,Z1238⟩,⟨Z2181,(R Z7065 u71 71),Z2181,Z2181⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u10 Z672 10),(R Z4815 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1430 91),(R Z6158 u71 71),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2381,(R Z7345 u104 104),Z2381,Z2381⟩,Z3251⟩,⟨⟨Z787,Z5115,Z787,Z787⟩,⟨(R u27 Z1571 27),Z6510,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2597 52),Z7642,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3420⟩,⟨⟨(R u68 Z1032 68),Z5443,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6898 u71 71),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z2830 u56 56),(R Z7811 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z4035 u8 8) u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6030 u71 71),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2265 108),(R Z7115 u71 71),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u10 Z688 10),(R (R Z4849 u8 8) u100 100),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1500,Z6285,Z1500,Z1500⟩,⟨Z2421,(R Z7376 u104 104),Z2421,Z2421⟩,Z3277⟩,⟨⟨Z815,(R Z5174 u56 56),Z815,Z815⟩,⟨Z1618,Z6578,Z1618,Z1618⟩,⟨(R u52 Z2656 52),Z7679,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3475⟩,⟨⟨Z1111,(R Z5538 u56 56),Z1111,Z1111⟩,⟨(R u101 Z1896 101),(R Z6938 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2894,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3809,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1167,(R Z5643 u56 56),Z1167,Z1167⟩,⟨(R u101 Z1995 101),Z6991,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4747 u8 8) u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1383 91),Z6079,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2316 101),(R Z7158 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3181⟩,⟨⟨Z724,(R (R Z4894 u8 8) u56 56),Z724,Z724⟩,⟨Z1525,Z6450,Z1525,Z1525⟩,⟨Z2455,Z7442,Z2455,Z2455⟩,Z3316⟩,⟨⟨(R u18 Z894 18),(R Z5309 u56 56),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1650,(R Z6622 u104 104),Z1650,Z1650⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7722,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3579⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3839,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1222 u8 8),(R Z5748 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2112 u97 97),Z7028,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2978 121)⟩,⟨⟨Z642,(R (R Z4780 u8 8) u56 56),Z642,Z642⟩,⟨(R u27 Z1401 27),(R Z6122 u71 71),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2361,Z7304,Z2361,Z2361⟩,Z3208⟩,⟨⟨Z757,Z5060,Z757,Z757⟩,⟨Z1549,Z6486,Z1549,Z1549⟩,⟨(R u121 Z2523 121),Z7478,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3380⟩,⟨⟨(R u91 Z977 91),Z5411,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),Z6702,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100)⟩,⟨Z2797,Z7788,Z2797,Z2797⟩,Z3642⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3880,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1244,(R Z5849 u56 56),Z1244,Z1244⟩,⟨(R u108 Z2197 108),(R Z7073 u71 71),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u52 Z3070 52)⟩,⟨⟨(R u10 Z676 10),(R (R Z4828 u8 8) u100 100),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1470,Z6236,Z1470,Z1470⟩,⟨Z2389,Z7351,Z2389,Z2389⟩,Z3259⟩,⟨⟨(R Z798 u8 8),Z5122,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1586 91),Z6524,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2620,Z7657,Z2620,Z2620⟩,Z3436⟩,⟨⟨(R u85 Z1079 85),Z5462,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1878 37),Z6920,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2840,Z7834,Z2840,Z2840⟩,Z3691⟩⟩,⟨⟨⟨(R u10 Z471 10),Z4147,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1307,Z6041,Z1307,Z1307⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z7122 u71 71),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z699,(R Z4857 u8 8),Z699,Z699⟩,⟨Z1504,Z6308,Z1504,Z1504⟩,⟨Z2429,Z7389,Z2429,Z2429⟩,(R Z3288 u56 56)⟩,⟨⟨Z819,(R Z5183 u56 56),Z819,Z819⟩,⟨Z1623,Z6590,Z1623,Z1623⟩,⟨(R u52 Z2667 52),Z7686,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3493⟩,⟨⟨Z1115,Z5591,Z1115,Z1115⟩,⟨(R u101 (R u98 Z1937 98) 101),Z6944,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,(R (R Z2910 u104 104) u116 116),Z3747⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33682 ok33682)
