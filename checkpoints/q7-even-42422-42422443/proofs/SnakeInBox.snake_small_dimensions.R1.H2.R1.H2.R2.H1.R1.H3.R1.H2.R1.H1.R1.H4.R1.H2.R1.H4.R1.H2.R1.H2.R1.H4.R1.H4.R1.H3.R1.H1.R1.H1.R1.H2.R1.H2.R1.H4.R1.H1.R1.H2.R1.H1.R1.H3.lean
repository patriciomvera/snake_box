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
private def s14334 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 107762475499546) (lf 1204359) (lf 1204359)) (lf 68723839311901) (lf 16846282987) (lf 1135023663659057236)) (node (node (lf 10805780629) (lf 13154779184) (lf 10805780629) (lf 10805780629)) (lf 954875284611965122) (lf 8121131093) (lf 9297942731852075089960)) (node (lf 1008911880453079192) (lf 16040714383) (lf 16175079617) (lf 135802840678432)) (node (lf 106114751766697) (lf 12839492372788973043740) (lf 3424615) (lf 103364026269756))) (node (node (node (lf 109961364447366) (lf 120959433605212) (lf 109961364447366) (lf 109961364447366)) (lf 106115557073053) (lf 69826572574823) (lf 12483657786)) (node (node (lf 1286173) (lf 108864268189756) (lf 1286173) (lf 1286173)) (lf 13490512069) (lf 2023655) (lf 1135023662652391508)) (node (lf 15503515783) (lf 14430134419) (lf 3522841) (lf 2023620)) (node (lf 516153) (lf 15101304993) (lf 3449251) (lf 1071944681640542240))) (node (node (node (lf 1216014783430770703) (lf 882808891392884762) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 8523341871) (lf 62129856716849) (lf 123159664394326)) (node (node (lf 121508719730829) (lf 8781641079862801956934) (lf 121508719730829) (lf 121508719730829)) (lf 1679555) (lf 16846250171) (lf 13154803852)) (node (lf 130304812884109) (lf 14430036119) (lf 3391797) (lf 103364026236988)) (node (lf 2023575) (lf 1099008066820260036) (lf 13087522846) (lf 1062963870664851536))) (node (node (node (lf 954862087519273109) (lf 1071964474192019488) (lf 954862087519273109) (lf 954862087519273109)) (lf 11806208974138999439392) (lf 1007715) (lf 1135001674567352348)) (node (lf 855771350710796430) (lf 14832738501) (lf 9335178535360133824700) (lf 84672327868442)) (node (lf 131403384938639) (lf 6241869907) (lf 3211601) (lf 107764757102652)) (node (lf 864792845361676440) (lf 16175128745) (lf 1597560) (lf 96766553096206)))) (node (node (node (node (lf 873787397950750854) (lf 891800697082265632) (lf 873787397950750854) (lf 873787397950750854)) (lf 11658900736126696718364) (lf 13429788193594314408036) (lf 138551552344184)) (node (node (lf 12416393353) (lf 108863462883376) (lf 12416393353) (lf 12416393353)) (lf 1630279) (lf 16980549861) (lf 1135009372222488634)) (node (lf 6778429481) (lf 1513271052884099144) (lf 139654084690112) (lf 16577200160)) (node (lf 483379) (lf 9298167940976811344076) (lf 3309933) (lf 792718206208180250))) (node (node (node (lf 1155211) (lf 936857584076980294) (lf 1155211) (lf 1155211)) (lf 139100905971869) (lf 110620845065368920025317422) (lf 1409144)) (node (node (lf 51131384602653) (lf 1071971073677705296) (lf 51131384602653) (lf 51131384602653)) (lf 13490512009) (lf 206716307161144) (lf 9372081028500401651824)) (node (lf 11879653543) (lf 14832804051) (lf 3440927) (lf 13960110160)) (node (lf 1564857) (lf 6913040483) (lf 3187075) (lf 11812306992))) (node (node (node (lf 10403094675) (lf 7674737332057157451802) (lf 10403094675) (lf 10403094675)) (lf 12953575583) (lf 16175194349) (lf 15033368672)) (node (node (lf 34636831121423) (lf 120960238452816) (lf 34636831121423) (lf 34636831121423)) (lf 1695939) (lf 68726792364093) (lf 1146931)) (node (lf 1062952877965025420) (lf 14430150809) (lf 3277117) (lf 107762475401242)) (node (lf 8120639541) (lf 13208400238163494748198) (lf 13087653934) (lf 15973056622))) (node (node (node (lf 10671562903) (lf 8781541979780278698016) (lf 10671562903) (lf 10671562903)) (lf 12953575585) (lf 2023669) (lf 9297996768450533867548)) (node (lf 35736342732825) (lf 14832738445) (lf 17114816751) (lf 135800424661024)) (node (lf 1071961176731410574) (lf 14832853147) (lf 3359063) (lf 129755526529132)) (node (lf 138001394393243) (lf 16174882985) (lf 107213927809064) (lf 13154500622)))) (node (node (node (node (lf 13355786375) (lf 1071944682177413152) (lf 13355786375) (lf 13355786375)) (lf 103916399665325) (lf 139104396091621) (lf 123155772080156)) (node (node (lf 10404369013426501156891) (lf 8781641067768174051376) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1468229558850879559) (lf 16443547829) (lf 1144052855360962684)) (node (lf 6912598055) (lf 1080987069898670284) (lf 3383707) (lf 12013928496)) (node (lf 1466515) (lf 9298154428528259072156) (lf 3441009) (lf 1062934183850901530))) (node (node (node (lf 112160656171146) (lf 14765162588) (lf 112160656171146) (lf 112160656171146)) (lf 1564735) (lf 9372026984762366017710) (lf 131953475846196)) (node (node (lf 121506572230797) (lf 15839297644) (lf 121506572230797) (lf 121506572230797)) (lf 13490495625) (lf 8523833403) (lf 98416626565146)) (node (lf 11879653513) (lf 16443482325) (lf 3162411) (lf 16577839214)) (node (lf 1564851) (lf 1876069) (lf 3441021) (lf 120959433539676))) (node (node (node (lf 99516071190675) (lf 8707854079378573721626) (lf 99516071190675) (lf 99516071190675)) (lf 17114325179) (lf 16175194321) (lf 16107110512)) (node (node (lf 105014166282395) (lf 130856648556636) (lf 105014166282395) (lf 105014166282395)) (lf 1925315) (lf 16980599021) (lf 129754385711212)) (node (lf 4228259887) (lf 15101239449) (lf 3547567) (lf 792721504474628128)) (node (lf 8120639529) (lf 16040911047) (lf 13423370312) (lf 891794099609845774))) (node (node (node (lf 10671546503) (lf 8707854082677108604960) (lf 10671546503) (lf 10671546503)) (lf 12953526433) (lf 2023651) (lf 9371954881531346681884)) (node (lf 10625756967207516209176) (lf 7449747535) (lf 17114833121) (lf 114361222987856)) (node (lf 62125695688745) (lf 1810525) (lf 3277149) (lf 13959757904)) (node (lf 1126003273486450842) (lf 131956697792680) (lf 125357413204068) (lf 8117459183229922230286)))) (node (node (node (node (lf 13355901063) (lf 1071953478270435376) (lf 13355901063) (lf 13355901063)) (lf 139100906021021) (lf 9298240007368016167116) (lf 131951999451166)) (node (node (lf 8043492070650799079562) (lf 13154877500) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 8486466154191170060422) (lf 1040503) (lf 9298239979323086733370)) (node (lf 15503532199) (lf 14430150867) (lf 3260687) (lf 1062952878165819452)) (node (lf 846777897163571348) (lf 193520556802080) (lf 3252619) (lf 891800696545394720))) (node (node (node (lf 1171471) (lf 87971265249306) (lf 1171471) (lf 1171471)) (lf 8523358271) (lf 9372022478413690945710) (lf 131954818023496)) (node (node (lf 103914654638221) (lf 114362497499206) (lf 103914654638221) (lf 103914654638221)) (lf 876623) (lf 16980598971) (lf 2023560)) (node (lf 163834346553390) (lf 134705007206597) (lf 3178801) (lf 9530572814)) (node (lf 1564823) (lf 15369789637) (lf 3441023) (lf 13288702022))) (node (node (node (lf 117110136348821) (lf 882808891795537952) (lf 117110136348821) (lf 117110136348821)) (lf 11806208975238779568176) (lf 1974481) (lf 783720903631814684)) (node (lf 720663361889681550) (lf 8634058124478226382986) (lf 16980549853) (lf 107761669398542)) (node (lf 7449468943) (lf 117661972889752) (lf 3195211) (lf 10738532384)) (node (lf 12416622745) (lf 9076870067985174806694) (lf 15033983072) (lf 882793497424560142))) (node (node (node (lf 88520954929301) (lf 8781713116566119088160) (lf 88520954929301) (lf 88520954929301)) (lf 1630403) (lf 9224480056518695862450) (lf 9372026939125384740892)) (node (lf 123708011454617) (lf 7449731087) (lf 17114603713) (lf 135805524934764)) (node (lf 1369155863667154990) (lf 68725987057693) (lf 3440993) (lf 15973023854)) (node (lf 68723570860085) (lf 16040960235) (lf 138551552737404) (lf 114358739402766))))) (node (node (node (node (node (lf 1597575) (lf 10335977498) (lf 1597575) (lf 1597575)) (lf 68723570810909) (lf 1941613) (lf 1135023667417153620)) (node (node (lf 10268876937) (lf 1062957276011003952) (lf 10268876937) (lf 10268876937)) (lf 1026932878649893058) (lf 8121131061) (lf 9298113868637915480104)) (node (lf 1008911880453062808) (lf 1712209) (lf 139654890127584) (lf 936847139521822752)) (node (lf 8855301943827497320616) (lf 12839492374438441811996) (lf 3178861) (lf 114359142547536))) (node (node (node (lf 109962438189190) (lf 1605780) (lf 109962438189190) (lf 109962438189190)) (lf 139101174472861) (lf 62129856897071) (lf 14228488276)) (node (node (lf 33537319477275) (lf 114361826410556) (lf 33537319477275) (lf 33537319477275)) (lf 110514274869385) (lf 2023639) (lf 9372081013107238862932)) (node (lf 1384489) (lf 8043744303020015894674) (lf 3162395) (lf 130855038017646)) (node (lf 516135) (lf 1843409) (lf 3473785) (lf 107763951829040))) (node (node (node (lf 927828394254614662) (lf 990899680496549914) (lf 927828394254614662) (lf 927828394254614662)) (lf 8523341855) (lf 62129722499121) (lf 131955757547606)) (node (node (lf 8117414157133615939732) (lf 129755660517446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1794253) (lf 9372081034554964132026) (lf 108863664783430)) (node (lf 103365905588364) (lf 1108003719927611542) (lf 3359031) (lf 13154549896)) (node (lf 9076653869361316282518) (lf 1892455) (lf 13087604776) (lf 1071971069919608912))) (node (node (node (lf 2080579607) (lf 8117459193125526880288) (lf 2080579607) (lf 2080579607)) (lf 12953575613) (lf 1007699) (lf 1144008873822109724)) (node (lf 1318945) (lf 15906480325) (lf 14093884496544902529086) (lf 98416626663450)) (node (lf 855780697969049742) (lf 6241869851) (lf 3293521) (lf 12617580604)) (node (lf 1531963) (lf 15503794345) (lf 16913031292) (lf 8781442890692871716878)))) (node (node (node (node (lf 9597689991) (lf 990879888884596768) (lf 9597689991) (lf 9597689991)) (lf 106115557187765) (lf 1639371844329750628) (lf 131951596797976)) (node (node (lf 6789122479188201341064) (lf 8781541988576371720240) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 56630687899719) (lf 16980549845) (lf 1035944474071318612)) (node (lf 1368103) (lf 1513271053890756686) (lf 138554573062336) (lf 1112518861070893088)) (node (lf 1482931) (lf 8265136760400524181660) (lf 3285391) (lf 846761401736724506))) (node (node (node (lf 1171595) (lf 13288767558) (lf 1171595) (lf 1171595)) (lf 139100905906333) (lf 140203907735727) (lf 16912842876)) (node (node (lf 88521223397517) (lf 14765555804) (lf 88521223397517) (lf 88521223397517)) (lf 114912455598217) (lf 2056315) (lf 12013633672)) (node (lf 11342766217) (lf 14295916741) (lf 3178785) (lf 16577593424)) (node (lf 1515687) (lf 15369789603) (lf 3219847) (lf 891816089708183612))) (node (node (node (lf 10403111059) (lf 108861986488346) (lf 10403111059) (lf 10403111059)) (lf 17114341567) (lf 16175194349) (lf 138553498501216)) (node (node (lf 10551816850933027127318) (lf 129756331606096) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 1794255) (lf 14020088513050675347548) (lf 1466508)) (node (lf 129754989961356) (lf 15101255833) (lf 3350935) (lf 936833394015862810)) (node (lf 4362543145) (lf 13208400242012120989734) (lf 13087703092) (lf 693635716005183502))) (node (node (node (lf 10268893319) (lf 8117504229121800667168) (lf 10268893319) (lf 10268893319)) (lf 12953559217) (lf 2056437) (lf 8265096193911231774748)) (node (lf 53330676293661) (lf 15906480269) (lf 17114718399) (lf 135801498402864)) (node (lf 8781505959783715618958) (lf 14698569883) (lf 3424599) (lf 130855038156910)) (node (lf 855787295844221082) (lf 131956832239816) (lf 95669055479854) (lf 1062957273729302542)))) (node (node (node (node (lf 10134610055) (lf 107763951894576) (lf 10134610055) (lf 10134610055)) (lf 103916399665309) (lf 139104396091565) (lf 138548935098396)) (node (node (lf 102815008792731) (lf 129754184122416) (lf 102815008792731) (lf 102815008792731)) (lf 8486466157489772093634) (lf 16443416757) (lf 1135002771931463726)) (node (lf 11342766243) (lf 1080987069898670280) (lf 3162383) (lf 16577331248)) (node (lf 1482805) (lf 9298167940976408625308) (lf 3457393) (lf 1071941383105658906))) (node (node (node (lf 112161729912970) (lf 15838904428) (lf 112161729912970) (lf 112161729912970)) (lf 4362592315) (lf 8855513644349823500462) (lf 123157785346106)) (node (node (lf 88521223348365) (lf 15973515374) (lf 88521223348365) (lf 88521223348365)) (lf 1712329) (lf 17114833147) (lf 114361222889552)) (node (lf 12416524425) (lf 14832803989) (lf 3195179) (lf 9933258888)) (node (lf 1466535) (lf 7315693667) (lf 3359103) (lf 1605772))) (node (node (node (lf 99516339658901) (lf 882802294725672992) (lf 99516339658901) (lf 99516339658901)) (lf 12819226783) (lf 16175194289) (lf 138554572243056)) (node (node (lf 88521357582479) (lf 130857722298476) (lf 88521357582479) (lf 88521357582479)) (lf 1925339) (lf 16980599005) (lf 130853897338990)) (node (lf 3288719375) (lf 15101141145) (lf 3162439) (lf 846764700003172384)) (node (lf 8120639513) (lf 16040911015) (lf 14228676692) (lf 990873291412176910))) (node (node (node (lf 14429708439) (lf 8781641058972081029152) (lf 14429708439) (lf 14429708439)) (lf 12953460897) (lf 2056419) (lf 9298185919634883772444)) (node (lf 106113677910173) (lf 5436465167) (lf 17114833089) (lf 120958292754524)) (node (lf 62126769446959) (lf 68725987057755) (lf 3293533) (lf 14765064284)) (node (lf 1548349) (lf 7449976939) (lf 131952939196528) (lf 108861181181966)))) (node (node (node (node (lf 13356032135) (lf 107764757200956) (lf 13356032135) (lf 13356032135)) (lf 106115557138605) (lf 8855504637150434525356) (lf 138549069316126)) (node (node (lf 8043618172539944263818) (lf 1071964476071067708) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 8486466157489704943750) (lf 974951) (lf 1080980466855444564)) (node (lf 15503515811) (lf 14698586323) (lf 3293455) (lf 114362364092496)) (node (lf 1098981675520925874) (lf 193520556703776) (lf 3375481) (lf 990879888347725856))) (node (node (node (lf 148439304486927) (lf 8707583863400931000346) (lf 148439304486927) (lf 148439304486927)) (lf 4228341807) (lf 1974385) (lf 123159530176596)) (node (node (lf 121506840682637) (lf 8707800060372300988486) (lf 121506840682637) (lf 121506840682637)) (lf 876635) (lf 17114816747) (lf 98415821291534)) (node (lf 19999309882) (lf 9003002017000365523092) (lf 3211569) (lf 1062927586512699406)) (node (lf 2023615) (lf 16443613413) (lf 13087473688) (lf 1062958373106712646))) (node (node (node (lf 810733705035423890) (lf 7305757417884556427296) (lf 810733705035423890) (lf 810733705035423890)) (lf 11806208975238779568160) (lf 1974449) (lf 837764099160358940)) (node (lf 855771900802187414) (lf 14027432133) (lf 16980549821) (lf 107761669955598)) (node (lf 61027123585039) (lf 123159665246360) (lf 3293515) (lf 1071944681372106784)) (node (lf 12953526441) (lf 16175128805) (lf 15302418532) (lf 87970459942926))) (node (node (node (lf 10268893321) (lf 891820490170613808) (lf 10268893321) (lf 10268893321)) (lf 1728707) (lf 2007157) (lf 1134992876326813724)) (node (lf 864779649745649816) (lf 16040730831) (lf 16980517089) (lf 107764153270298)) (node (lf 97318524526761) (lf 68725718556701) (lf 3490145) (lf 891790800940744718)) (node (lf 68723570860061) (lf 15906726115) (lf 139651064365182) (lf 120955809267726))))) (node (node (node (node (node (lf 1597587) (lf 792721505279934496) (lf 1597587) (lf 1597587)) (lf 11658900736126696767540) (lf 68727060930667) (lf 125357412778084)) (node (node (lf 101715631349897) (lf 1071964475265761328) (lf 101715631349897) (lf 101715631349897)) (lf 1026937276696404162) (lf 8389566565) (lf 1080959579624177710)) (node (lf 15235080355) (lf 62128917192777) (lf 139654890127552) (lf 1112510064977739808)) (node (lf 1080969475564880040) (lf 139103322218709) (lf 3195245) (lf 120956212314204))) (node (node (node (lf 900812294652502150) (lf 129755526627436) (lf 900812294652502150) (lf 900812294652502150)) (lf 103915996946589) (lf 69826572574767) (lf 15302230116)) (node (node (lf 51129505521691) (lf 13289160774) (lf 51129505521691) (lf 51129505521691)) (lf 1646791) (lf 206716307161204) (lf 1135033558257041510)) (node (lf 1333096279248805926) (lf 1744981) (lf 3195163) (lf 135805659545710)) (node (lf 93696104730989123072213014) (lf 1843361) (lf 3506553) (lf 891809492638416944))) (node (node (node (lf 927837190347636870) (lf 13154598938) (lf 927837190347636870) (lf 927837190347636870)) (lf 12953575611) (lf 1657386792662171728) (lf 126458870415456)) (node (node (lf 1302559) (lf 130855172161606) (lf 1302559) (lf 1302559)) (lf 1925325) (lf 2072701) (lf 114361222922320)) (node (lf 129754989985965) (lf 15101255893) (lf 3391803) (lf 1212552)) (node (lf 4362543157) (lf 13208400242012121219142) (lf 1409163) (lf 14765097052))) (node (node (node (lf 5838675991) (lf 108862389141536) (lf 5838675991) (lf 5838675991)) (lf 106115691323553) (lf 811091) (lf 8264925057125391384604)) (node (lf 35736342749209) (lf 13758931085) (lf 1720444884832141374) (lf 84672328425498)) (node (lf 1071961176731410598) (lf 14832853203) (lf 3342673) (lf 120959433506908)) (node (lf 4094124059) (lf 16175112361) (lf 17047249022) (lf 7305757407988951777294)))) (node (node (node (node (lf 10134560903) (lf 10738630688) (lf 10134560903) (lf 10134560903)) (lf 106115557187757) (lf 1639378441600868458) (lf 11544002588)) (node (node (lf 1269787) (lf 114361021104176) (lf 1269787) (lf 1269787)) (lf 12027736550504854519879) (lf 16980549813) (lf 116559776251988)) (node (lf 3154452519) (lf 8855446076609906966728) (lf 3318163) (lf 107764153450544)) (node (lf 1532083) (lf 9298167940976811344028) (lf 3309935) (lf 990876589812842522))) (node (node (node (lf 1269899) (lf 1062958373643583558) (lf 1269899) (lf 1269899)) (lf 9298023808194401697964) (lf 140203773452463) (lf 17047060606)) (node (node (lf 86322065875085) (lf 1062970471492714588) (lf 86322065875085) (lf 86322065875085)) (lf 1646789) (lf 8523849851) (lf 16577036424)) (node (lf 101716705222793) (lf 121510330785989) (lf 3326241) (lf 1071971072536854608)) (node (lf 1515671) (lf 15504007331) (lf 3391869) (lf 990895281510514748))) (node (node (node (lf 14161240211) (lf 8117504225823265783834) (lf 14161240211) (lf 14161240211)) (lf 12819325103) (lf 132507192107185) (lf 131956831289446)) (node (node (lf 88521357615255) (lf 130855843250256) (lf 88521357615255) (lf 88521357615255)) (lf 1925327) (lf 14020088513050675347516) (lf 1146999)) (node (lf 1062952877965025420) (lf 14430052505) (lf 3440961) (lf 10335879194)) (node (lf 4362543129) (lf 16040911075) (lf 13087752250) (lf 792714907807514638))) (node (node (node (lf 14429659287) (lf 114359947362336) (lf 14429659287) (lf 14429659287)) (lf 12953559201) (lf 2007267) (lf 8855446047466539712540)) (node (lf 53330676293657) (lf 1695823) (lf 1148555360443678910) (lf 13154803860)) (node (lf 1450033) (lf 16846119067) (lf 3178845) (lf 936857583271673926)) (node (lf 1126004373065261234) (lf 131956832239784) (lf 107214464712756) (lf 1071964472984059918)))) (node (node (node (node (lf 11208351879) (lf 11812372528) (lf 11208351879) (lf 11208351879)) (lf 103916399599773) (lf 139104127590573) (lf 98966650126366)) (node (node (lf 120407194837147) (lf 130853695766576) (lf 120407194837147) (lf 120407194837147)) (lf 7896134315035445444742) (lf 2023543) (lf 8855392020763685584954)) (node (lf 11745435815) (lf 1080987069898653896) (lf 3211535) (lf 990895284127760444)) (node (lf 11363716799950966136882) (lf 1843297) (lf 3482023) (lf 792721504743063584))) (node (node (node (lf 918828892453707914) (lf 882793498229866522) (lf 918828892453707914) (lf 918828892453707914)) (lf 4362592303) (lf 9372026984762365821102) (lf 131954281152576)) (node (node (lf 103914654638229) (lf 1071986466840494188) (lf 103914654638229) (lf 103914654638229)) (lf 1646729) (lf 16980599019) (lf 120958292656220)) (node (lf 828759099802173576) (lf 16443416773) (lf 3309867) (lf 13154484360)) (node (lf 1466519) (lf 7852630117) (lf 3383707) (lf 130855038189678))) (node (node (node (lf 117108525703317) (lf 96767761055776) (lf 117108525703317) (lf 117108525703317)) (lf 17114325167) (lf 16175194289) (lf 139654083887216)) (node (lf 105014166282383) (lf 1794187) (lf 16980598973) (lf 98416223961102)) (node (lf 7449485359) (lf 123159665344712) (lf 3227975) (lf 107762878054432)) (node (lf 12953526453) (lf 131407143526599) (lf 14362894422) (lf 6493947546356924235790))) (node (node (node (lf 1253401) (lf 129753110380576) (lf 1253401) (lf 1253401)) (lf 7121298999747529801888) (lf 2056371) (lf 1080949680529866780)) (node (lf 106113677893785) (lf 7449731143) (lf 17114734817) (lf 1466516)) (node (lf 62126769446953) (lf 68725987057749) (lf 3342685) (lf 1062970467466182748)) (node (lf 35738222026805) (lf 893035) (lf 131954482970736) (lf 8707754993589701623822)))) (node (node (node (node (lf 92919001325703) (lf 891816090245054524) (lf 92919001325703) (lf 92919001325703)) (lf 106115557138589) (lf 9298240007368015970476) (lf 123156577386536)) (node (node (lf 8043618171440365453450) (lf 7674737350748855124028) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1646665) (lf 974935) (lf 9298239993616737894484)) (node (lf 11745419399) (lf 14295916691) (lf 3326223) (lf 135804451586140)) (node (lf 9002857885867424759956) (lf 15101305041) (lf 3408249) (lf 10738565152))) (node (node (node (lf 148439304617999) (lf 882802294323019802) (lf 148439304617999) (lf 148439304617999)) (lf 8523341883) (lf 62129856946257) (lf 131955623329876)) (node (node (lf 103914386137229) (lf 120959567364166) (lf 103914386137229) (lf 103914386137229)) (lf 181426532859982) (lf 17114816731) (lf 135800424595488)) (node (lf 103915728511117) (lf 1540295949585891350) (lf 3309873) (lf 84672328564762)) (node (lf 1368215) (lf 15906676933) (lf 13087506460) (lf 1071965572361470022))) (node (node (node (lf 954848893111279762) (lf 990899680899203104) (lf 954848893111279762) (lf 954848893111279762)) (lf 11806208975238779502624) (lf 1007733) (lf 1035922482765021212)) (node (lf 855771900802187406) (lf 14832771277) (lf 16980484317) (lf 936847138313863182)) (node (lf 131404458762415) (lf 123159531028632) (lf 3342667) (lf 107763951796272)) (node (lf 12953526425) (lf 15504023753) (lf 15436636262) (lf 882802293517713422))) (node (node (node (lf 88520954912905) (lf 936856486444400688) (lf 88520954912905) (lf 88520954912905)) (lf 1859779) (lf 8389599349) (lf 9372080982320913285148)) (node (lf 8265006124671624773784) (lf 16040714439) (lf 16980517057) (lf 12013748250)) (node (lf 106114751783085) (lf 12839366271999406669852) (lf 3514795) (lf 9530605582)) (node (lf 35738221977629) (lf 16846266603) (lf 1135014320964337722) (lf 130851414065166))))) (node (node (node (node (node (lf 1597603) (lf 107762878152736) (lf 1597603) (lf 1597603)) (lf 11658900736126696767516) (lf 68727060930661) (lf 1135032463510175844)) (node (node (lf 10805780617) (lf 8117459201921619902512) (lf 10805780617) (lf 10805780617)) (lf 1026937276964839618) (lf 8389566549) (lf 954865387127341114)) (node (lf 124256760676515) (lf 1513262256791076936) (lf 139654889996480) (lf 12013797408)) (node (lf 434227) (lf 139103053717661) (lf 3260781) (lf 720660612170121242))) (node (node (node (lf 109962438312073) (lf 130855038255214) (lf 109962438312073) (lf 109962438312073)) (lf 139100905971885) (lf 69826438291503) (lf 16107536496)) (node (node (lf 51131384569883) (lf 13960249424) (lf 51131384569883) (lf 51131384569883)) (lf 13490512009) (lf 1693419988264583224) (lf 1135039055815180400)) (node (lf 97318121824393) (lf 1531287651155091538) (lf 3277083) (lf 936857586157355078)) (node (lf 1515699) (lf 15101206689) (lf 3539321) (lf 936845488912203824))) (node (node (node (lf 927837191354310794) (lf 1062957274534608922) (lf 927837191354310794) (lf 927837191354310794)) (lf 12953575599) (lf 1657386792662171696) (lf 131956428636256)) (node (node (lf 18144022454287) (lf 8781713137456840015942) (lf 18144022454287) (lf 18144022454287)) (lf 1679499) (lf 68727732019293) (lf 120958292688988)) (node (lf 129754184654988) (lf 14430150857) (lf 3522875) (lf 129752305303660)) (node (lf 3825639449) (lf 13208400242012121219110) (lf 1597612) (lf 15838838892))) (node (node (node (lf 5838725143) (lf 8707755003485306273824) (lf 5838725143) (lf 5838725143)) (lf 12953575601) (lf 111830139851395718072385586) (lf 8264979100320919928860)) (node (lf 53330676293663) (lf 15906611405) (lf 1720444884563640382) (lf 98417029316640)) (node (lf 1071953480082833550) (lf 16846135515) (lf 3391829) (lf 1605768)) (node (lf 94905178124558541550665754) (lf 15369576617) (lf 94569275416616) (lf 990899679691243534)))) (node (node (node (node (lf 11208302727) (lf 1062937482922655776) (lf 11208302727) (lf 11208302727)) (lf 139101174472891) (lf 1639378441399517284) (lf 116558702215196)) (node (node (lf 1270064574955225115) (lf 120958090969136) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 1468220762757857351) (lf 16443547861) (lf 1144030865128407124)) (node (lf 6912548903) (lf 1008921229322191048) (lf 3547567) (lf 1112510066051481648)) (node (lf 1466531) (lf 9298167940976811278492) (lf 3342703) (lf 10335911962))) (node (node (node (lf 94568470126730) (lf 13959856208) (lf 94568470126730) (lf 94568470126730)) (lf 9298023808194401697948) (lf 9372026984762366017742) (lf 123157382692916)) (node (node (lf 103914386186381) (lf 1071977670747471964) (lf 103914386186381) (lf 103914386186381)) (lf 13490495625) (lf 8389615675) (lf 12013699208)) (node (lf 12416589993) (lf 14832804037) (lf 3457321) (lf 15839158380)) (node (lf 2023609) (lf 8634112179769926238370) (lf 3416479) (lf 12617613372))) (node (node (node (lf 7748434236364146507923) (lf 114359544709146) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819325087) (lf 1974511) (lf 138553901154406)) (node (node (lf 88521357615247) (lf 129757136912476) (lf 88521357615247) (lf 88521357615247)) (lf 1794243) (lf 14020088513050675216444) (lf 2023564)) (node (lf 1433647) (lf 15101239497) (lf 3522881) (lf 1062934183582466074)) (node (lf 8120705081) (lf 15504007367) (lf 13087801408) (lf 107762072797198))) (node (node (node (lf 14429642899) (lf 120957017227296) (lf 14429642899) (lf 14429642899)) (lf 12953526449) (lf 2007219) (lf 1008892086491807772)) (node (lf 10625756950164884652056) (lf 5436465223) (lf 17114833137) (lf 108863664848966)) (node (lf 35737416622121) (lf 1126020867820241050) (lf 3195229) (lf 13288669254)) (node (lf 9224227824150620029082) (lf 131956832010408) (lf 116559776407636) (lf 7674737325460087685134)))) (node (node (node (node (lf 13355835527) (lf 1062946279015678000) (lf 13355835527) (lf 13355835527)) (lf 139100906021037) (lf 130307497500845) (lf 102265185058846)) (node (node (lf 6862900449933387776138) (lf 990899682778251324) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 8486430125394151096454) (lf 991351) (lf 9298113878533520130106)) (node (lf 11342766215) (lf 5839167571) (lf 3244303) (lf 12617932860)) (node (lf 134702859460757) (lf 53332555735073) (lf 3539315) (lf 846764700271607840))) (node (node (node (lf 918828892453707914) (lf 7674566195271317061658) (lf 918828892453707914) (lf 918828892453707914)) (lf 4362592287) (lf 9372026984762097385646) (lf 123158724870216)) (node (node (lf 121506840682645) (lf 8117504250012521594950) (lf 121506840682645) (lf 121506840682645)) (lf 745551) (lf 16980599003) (lf 1466504)) (node (lf 19999309870) (lf 14295802005) (lf 3326251) (lf 1147016)) (node (lf 1564839) (lf 15906676963) (lf 3408255) (lf 990900779068653638))) (node (node (node (lf 117110136316053) (lf 8707655924293503942688) (lf 117110136316053) (lf 117110136316053)) (lf 35738221944865) (lf 1974509) (lf 8264898035527627112476)) (node (lf 7010483411371519295630) (lf 1925259) (lf 16980549869) (lf 1112485874513608718)) (node (lf 61026184060943) (lf 123159665344664) (lf 3162443) (lf 936836692550746144)) (node (lf 12416622761) (lf 131407143297191) (lf 15033524320) (lf 7305604285601620901902))) (node (node (node (lf 1261038684137005078) (lf 130852622024736) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 1614019) (lf 1728691) (lf 9298239962830412316700)) (node (lf 123708011454621) (lf 5302181903) (lf 17114734785) (lf 129754385776748)) (node (lf 1369155862660497448) (lf 53332555767837) (lf 3318163) (lf 15838806124)) (node (lf 68723839311931) (lf 909419) (lf 13087637624) (lf 8781541969884674048014)))) (node (node (node (node (lf 92369178402950) (lf 12617678908) (lf 92369178402950) (lf 92369178402950)) (lf 139101174472885) (lf 1957999) (lf 11678351406)) (node (node (lf 8043618172539877081226) (lf 8117459208518689669180) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 13490512069) (lf 2089207) (lf 9372026969911710318676)) (node (lf 15503581351) (lf 14698602707) (lf 3375385) (lf 1605811)) (node (lf 1098979476296319124) (lf 1843421) (lf 3424633) (lf 1062937482385784864))) (node (node (node (lf 1216014783430770703) (lf 96767358402586) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 4228243487) (lf 62129856946225) (lf 138552693194836)) (node (node (lf 121506572181645) (lf 8707854103567829532742) (lf 121506572181645) (lf 121506572181645)) (lf 1695949) (lf 17114816699) (lf 98418102992944)) (node (lf 130304007577741) (lf 14430134471) (lf 3326257) (lf 96766956470320)) (node (lf 2023591) (lf 16443547845) (lf 10604339230) (lf 13959790672))) (node (node (node (lf 954862087519248530) (lf 13154648096) (lf 954862087519248530) (lf 954862087519248530)) (lf 11806208975238511067168) (lf 958547) (lf 94568469954588)) (node (lf 855771900802154638) (lf 14027432077) (lf 16980353213) (lf 12013649934)) (node (lf 131403519221903) (lf 1794139) (lf 3178833) (lf 11812274224)) (node (lf 12416524441) (lf 15504023721) (lf 16107724912) (lf 8117360104038119899150))) (node (node (node (lf 101715631349909) (lf 990899681972944944) (lf 101715631349909) (lf 101715631349909)) (lf 8412670172896167502018) (lf 8121131109) (lf 954857690277511208)) (node (lf 1008911880453079196) (lf 13893165199) (lf 16980385985) (lf 1112492472791433248)) (node (lf 106114751783081) (lf 12839492374438441861148) (lf 3359079) (lf 84672328597530)) (node (lf 68723839311925) (lf 16040943843) (lf 1144021520219095098) (lf 792718206745051162))))))
set_option maxRecDepth 524288 in
private def p14334 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1e2c05287ac83df132420641938016007a05dc0bb014602a43c640bb8f36029c3c34047831a07ba01ac25702f100c605d82ef114602ec17b82ef0ff2064c05d82ef02da0cb40238031019e213c01a80a71191011e0c9832d01760bbc0b682b9056e00c406280cf1196213c01a88c9099224b2018c193065a00ac05d82ef05da24bc02180470002053c01882b91196232416e884e873b16842c042dd89922072104c54b0a7d081e18c8478832702ec17788a301760bbc15c82b705ba0cb446488cb10da13240548257081a16142c385ab0b1614ec2a4857104120e040c98325040e0ce4417420785de0bdc10387f8867302b4024805e840f095c17782ed02f2053c4a182070e950b761cf80bb05de232c05d82f705de0b743fc82b9081a16142d5853b05de21b412b82ed02f2053c19c42dd81760bdc17787f9065a131405d82ef05d221b412b872b0e520bd4466802905da229c16e8369109e24ec19cc9430ee10cb605d82ef0f7d02ee05d88a085bf15bc2b040dd8b0a16ac2b040bb817603741ff42dd84ee0b7c1c440dd81ba0e7406e82dd128d0b7e19c832d05bd15ae2cf85788a5b16842b54523822a05920f6c18d03d900d617480290069037605d80dd07ff22f426488c283c7113c28140dd81ba078c05d43a78016008a0f1c2e9098a20ac05f839f03c50c362a5852c85bf0b6420083ff08f1078e199839281bb03740b6844f03c5081613b82af0505037645c82f1118902ee45080dd0f72081416f8903105500d605d8034840b148c45c40dd861a219405480a304ae028410283a701ba054c425476d897207b2228c27d08f1037601482b90fea1f5c3e880dd0fe10c3610283a70a46219415c87990eda10342c3858b0ae2054c3f782df05da0adc0aa87f708a20acc1868395073a0dfc3f847ef82a61fba3ccc257109508161d3879904ae08142d5853b02f2054c3bd476d82a61fd2102c2b90b0a0812018c0ab0eda00c240ec829103a10320eec1dd04e920a615c8938903b14d42c143a7874e25143dc8523113a0b7c481881c874f25143dc802b0a4605b417683a7014224c401588bb019e212405388b711f620a245dc0a1005624bc02188b70002029c01888490edb0b0c04c43a7928a1ee4291876d018a033c1d382b9056e22ec49688488edb148c3dc89450eda0e9e16f83a7128f0bb4187476d85da24cc3b6493f80fa0082102c40d0f75078e0a4862681bb103402483690b0e02742c581e30a9208140c980dc92630b7c01ac1450069212e0bc853b0b561614498420783ca081a291c52305e61fca291c93f018a251406788a11262212c2c185a90a461ee401582b703ca024405388bd11f620aa4a2c8a105da219449882570b0a16ac29d8179029e1dbc4a1c00b11ed250622784e9086924b6496840c9277053c49d81790a6314c42d48538925b24b42c1456f8b5615ba49fc2f30fe60bb449a876e927b16042d085b892770ae40a7893983ca04e2499c029126524de054837e926b00ac499c00b008524c615c840d118524be174802b1209149e2c58526925b16a429181e50121239626a84db08f114f617782f105e614f4472892d0022005c39c492d85ca1ee2472c2e50f720b9415f88e50f9115ce2c4857284e309a413881c2925706440c78008810b021401048e587a20a8414b453d85de0bc417987e91166229415f801705820a94472442b8a1610ac28340d58aee14f2069c0d301aa070a2c4c5770b110846172803683370634108819a92530abc1424927895a126421284e2922f062c02981d9033907ae0c681ea8fc30e9428540e1835a06a4070455d8aba0af20f5c24f03d50c3e159830e81b3036413680290286171206cc0d910a916ce48b85b28b7f14542ccc5ab0b09079e0c481e681b31664071802d005603642df45b58b6a16ca2ccc02d005620fc06387e08aab0cbc14045178aaa166428b44a9892e12a22b4c0670ad124961db84788a8315040ca4923810e0082490c32908f1247e040805a923b0954219491b80ae0e2a2b4c49709020c5c25389170ad106560c381948acf16bc2b349178b6a166a48ac1d1092e245a2cac915024914be2ca852e923315342cfc5a10b3d245e09284a7122b14bc2ca85a28a9f062c0ea819c8a87104c0a445418a22167206ec33300bd036606c81b901b9143e287854e8a2316bc2a041a58a22150c0d2457f8b6a15fa2c9c5950b25244e248819e9223063424f84bf08f1243e0c5819a833f062c0cf402581060092486c2b50045242e1fa840c82d316d42b4416782ce06dc0b44199831606620f8c18d097207c2484c18d03d5241e24584e0920b02ec0184903816623fa480c05511ff00a401848fd84de099c0e148fb85d202fc018429784f20a5a47cc02905ca00ca47bc02b008923d60158043008a008c010807304a6077c47045358b5214c2286c50d0a6923ce1fc82d891e301f402d45338b5614ca477c15700790c5618a853291db0fdc0aa813691d704c401145538b52154a474c43f0815239e1fa840a91cb0f4414b45138b52144a471c5a90a450c562d5851486270c4c15f83148afb0dd424384ce8af715f42bd4317862e0cf2470c4a10232070a46fc2e50505237611b80e704bd10b624f842d11b7047c1ec48d9868601b41ae412f825e04a40e148d7838a07d412c48d587520f1a252c4970949) (q (ReplayFast.packedGroup 6 0x263e05688fe9313144c4c745ad8b5a26240bb49d9872e0c2a09cc3f70271275e0ec819893ab004401149d385a200224e8c083004d273e0088296939b02e409e802e819b012c06680989397075c0cc453d8a7a0c221e4c2f111650ea61d483c8928b0bc421e830a807b144c2a989450079156e1fa81e50ab614344a149c985d6050401b408f86c6029404748d585ca23521d1c44307ea0c2c06e840a86270e8c18943fb85ce0fea18bc067062d271e1728280871702c41c549c58b520d524e1c01705fe0a5246bc2fd11ad27061788441061126fe17b828e937b0bcc18349bb8902129a3cdc0170f35067e02b819e93730bcc01e405f8316064402f498f8abe0c22225c44b131d26de1db8364833f124c0cf49b5895a269c26785590b6d25ae241896a8b23167c2c849b385a60b2c4c6c4a1093e10ba00cc019052d00c60bc803101aa26324d8c3f305e2155a1c9c44306150e361c682c3072501c60388069004126be060813d006d16ae15185aa874b0e944d6c26d0205250e1fa813a90cb21944a1496585d625924d5c301128512de23f84a4896b12d425b82d893530904271413982aa04e20f3c4b103cd011e1228046890f121c1bd84ce934f12b427149a5890e07340ff819484b708dc12d49178452245a4d1c1cf094e268648c825a933f0bcc18489950079263e1fc841c87f70e7c4c7432386460fea40ec5570b061032232c39d0a5a0f1c232833c8c83190440e438b86d20e2a4cec2d30715266e253891904b1266605f803686530ca419883fa932f02b440e49958a3a15924c9c0c7007526461cb8306931f13741c442df85be0e0a4c6c5630611262e1b182bc9313144c29c49878a6a25c24c2c1ad0352037a4c1c3bd02892606248890e92ff020c292497d8972011a4bdc3b10b0d25e61fa884c92830bd44a041378a6604da4bbc2e512a525d617b803a92e70ad40134929856224a24a9c2ad12a50a7e19b829e926724cc12989428fdf1fbc2b6403f82ae00fa4b8c3f5026d253604e894d013125be15385ab85fe004414b85ab0529257e008895e91df0be4477496d85d202c447f496b8392129a4b4c1590f0d1e660de81648c8b0a943cc4641849e027231bc6370c820a2c32249678ab213324b2c13f006515d628e857492c7212418a8786853f0a7c140496185ca0cbc1568280875b046c1d6810692bf0aa43cc48e987e623a2196c12b06590226044807b038525760ec819c92b7012404e44c185b2027426081ec8a8f0a0414183b90669119e0f3854708cd25661ec83ec92af0fdc09b49558602010a4a9c337050125461b180c70a32023a1edc43507b610e21b3c27906cd253e1c8809d129b093c2a5479985fa1e621b3c3f906cd252e175813f006d24a617189289293016c249805c926b0c0400a80d312690fee1fe83fb08f1251e02d805d0926243a4a2c291029e0f0c219484987ee21224a0c3f7057901fe1fc82fd089201fa28bc2910a2e1e1a49dc36b08f10936126854a92730c044994931855e0082491c00b0562248a496c2e709ba1062494c3bd0505249e1de8925855a161a25fc13f11f1094612884bf09d924161dd892491f7053c0bb40138086004c0e148f5855a0a0a19ac32b066a11e246fc33711a9236e15180110041149e1d2835c8a33149c28c803a8083010418a813691b3000401048d787a20a4a46ac2af050122ee00880089173054c45b8515007922de29983f502a604da450c3f505792276248886b83b2243a432c2bf11fd213609b85370ab9212e17288fe86b70e941ad484982b204da41bc363012111561398455030920ae206882985760dfa40ec04901311fbe1fa85568faf0bf403fc3d1086501e603c807f03851f460ac803c8f7312fc12881ec8f5b055c3c3479b854a0a5a3ccc3d1052d1e5e093812d03851e3617f801700851db628985af82a61e1a2d6c153007916ae00588f48b53128c46c430f87460c3a2cbc4011281139624d88d48793126c1e443cb89360f2a1e2c49b07890f1e24d83c6867b127419e4317893a0c5a253c497094d126624c84e489cf126427344e38932138a2a8c23311ad152e0c6876c8a8f15442a345218aa2148229bc54b0a6d14762a5851c857b16ac15e45598b5e16b22a2c5af0a89155e2d4855688cf165c23342bd8ab20af22adc55b0579155e2ab82bc8f1702ac47f82c301311e1e17b803c8e5709dc4944211805208422d0c241124d026e016809a812f00b404b409d805a027204fc02d013d0a6e13c829a852709e414944ed893e13b204cc02d01310c8e13d8322806f00a401b402f805200ba140c2770501013e0c8804e833b062c0ce458d8942236a1ecc4a107b10a6613c8298852b09e414a43af84fa0eba13fc27704fd0a1e13b8286850b09dc142428384ee0a0a083c18f020d010e0158042806700a4019434389460d0a00ac3010029162e01488fa8b0f09dc46f458588b614221b3c2fd05b10d961b383648b030afc165838a8aef15dc2c6457987720efc23c4161856a05822b8c00d0ae115ce0ae81848ae3003c0e1455580520ba44824161810e01160988026802b00ac00a81610089152624484e08a7f075c02d436586ca11e2292c2b500410ffe2b9840e865b04cc0e142ed8b561492170c2e1014e02a441b42e190d6028c42642dd8b3e129215cc27705c20ac42aa42b78f2e) (ReplayFast.packedGroup 6 0xbb4047461b80220a5c1ef80228c2f16cc4b54615872e110c4ec85610ade1664415456d88820bc41854537818e25d212dc829081d0396072825a80d701a40358042864323dc129804280df0c84037804e827714dc09d4061816e0204030455785ca240a18ac31512ad0d7e1af871e8a63062c0c8891e80c30ccc030452b854a248223bc03b08eb062c0c88a2e880b0bac48143a3817227221c1c087056a149a1afc35f0e5d0e06172837d815623fa1afc2e3077a23d20dac53102ed03be015893e81af0074004403b80761b2a02fc42d07dd00ee01d871e80830e5c1d1403b86be0b94504835f01ae017c005837d036a23e40a0803b0dce03bc37786d50dc60fd41778153018e01021bec0af14b10da618a897080bf0d7c35780bd00bd0d7e493803b02da281a02fc33700bd0af615d838080771c4445d870713b600ea0dac02906d1035e014892a807700ec36f40c9866e271a01dc0d70d960af406486b705e6144c01d80c5080a06340c8809f06be155c1fa872e81930af436580d70abe15b406481b514b21ac20dac6b50dfa093414e8397014206c40da818d032202b437689c7064a0df41af8a5681df06cc0d881a7036a1be2064c2bd0d96035c2028a59014202b437682af138e0c94098802700ea0d44379856d0abe14ac179818d03160e5c4ec80ef07061874078862f0c66192406481f713e5101637d837f85ca23e442588df027a030a15ec6cb01ae02c437e40d7818e1c5c06b86d10d8e02941b186ab11c60e5c23b81b50a56157c2b680ef049a25141be8075053a1b4c192895f1469035e0d881b5011a035c37b80c705e611d4237818d0316185c30a803b0a2a144c2af82bd0de6287c270861b0e290af62b782f3072e02941b189d9057a10141bf46f7818e1bdc23a846f031a062c30b8615143e1c64270861b83f2186a38bc1b1036a023406b86cb135e1c5c063818d0c2d1c5e0f2871691c7238c04749db93b61b2a52cc1b1036a06340c880df012d295e06f809e93b72594388418f84f200ac0c7819113b522ee3888a230d6d0da60c7819104f222ea058c0b106d124fe005892a86d30da449f4a55876228e2526c0a91499294e511875894a31e642af49b7877626da1c8c2cb0721293e09e88f8924b0ec44924a2b92c21da2197c29d065d285619289c68653076451542e7873e13741738a150652106213fc2e3055a09fa526c4c90705292e2c18a38949302b4425492b84ee24aa523c2af011200822f6c5ed021217c206ec0dd1471287e09e8a1e8df31be437b81c2944704c45114a45826225ca1abc4a306ad024604882bb0275023e063808e94870b4c1c84a41849610d24e8c2b513a123ee25083ee85670acc47d4a31831628c251fc45b07d90a660088298947b0e540814a29810202dc1998a290741011603e80449477127c284440d87e610f42064a3987e610f42054a379276027a4eac2a913a924861e883ee86230b24160831086630cc449048fb88b20c4a2a5c12311f50e861d083330719083e107854a81fb02041d080b7071a03f44f68060946b0d0c1ac4a338b66138a214c2f10851277e04189de946307540e1413983ca04e2517c0810166016a214c3f3085128b60aa83f71099265e1b18997061128ae4ae819d091a0e32514c9eb00c1289e1f982f505791e2e264878a90571324054882a92b702b44ad479b85fe1e6a4d8c00b12fd1e661b189b0837306e43cc404b80960022512c397111d288e15a83a6944303040a24a1f817a00ba40ec3c31039009615a8024943301a40e1455b86c6156a40ec3f714310e2e1b1838a8f170fcc21f881c817f0ce405682e906d226643c580be871702941be436586ca0e7c26984d912420e2a50ec12b07a60fba50dc0af0289017602480ad00b90d9617480b1073e0d9250cc15508510e3e05684ce86cb0e3c1c6833106c9285e16182d30839064e03e819290d30bc41778868942b0b9c20c82d30711284e1b1884e927f06440c6809c92770db449d4213801624fa0f0c5370ac9034e10981e08027034c0094547855a151a4a8c0a512a127ce0ba89f288ff11fc2534a0b85d6282a508c23909310a4617b8290935f0ba44d741e7847a079a4ccc2e91331153e10e854e93db087c4f6428785ca0a1a0cfc1d9033d245e2468916923b0e541c74265923a10ba068c0d104ca03fa507c2a3050528361728204941705040194a09817a23fa475c2b111d5281e0a288f8916f22dc2b04997914215824a7c0510011191600b864488a309ec22840bf85d202fc0248369129e265a502c2f1087a0c2221bc345052509fe1de827e88630a8c140438b85d20e2a197c32f138d09361798990842f085c12642cd886e0b342184a0385d600da267c049012d0ade25784ce817702ec15b495d8926015c4ae4a018222108c27249ff88fe27f60e884a693f7074c4dd49f983a212a24f1c1cf095116c611e89e285bb0b742d849f78b6a12624f3c9e70b3527d6032807693e7072c4f8c483133527be23e84a693db07544f5c48d121d27a62da89a6893312b424c49e78b6a12624d1c47d134527960eb891293c712c424c403d85ee00f23c5c2270721153e24980590a9d175e2ec85d70011033e06780ab0f1623fc00082bf008501c60118071065927860ef81c293bf0ccc1ae431986320d0a4eec02107d2007a4edc0170011))) (q (ReplayFast.packedGroup 6 0x14416682c7006e1e820cfc49108e21ba40cf86bc82431404136400985ae08ec05284f90a02014c131826b01f207640c584a111c228c40908009011620441a98a1c84d3014c10f842508420c8c13486930e5e1a92191c053043e0764327818b0e5e2384340431d85ae08ec27c850106a2014c105821f06460c742cd85b506ee0dec35485b10d310dde34f85b10d290c8e353837b0d350c760298351043e1404252848108fa1a7216bc053043a140410f820b043613e432d831d0cea19e433b80970b360b5a18ec053043e082c10e821b09f2196c32f86610cc611f4257823d063a166c2da84e30b42108432c872f0cb90c76252865e85af11f425242d58d461a8404b859b13f10ade24084a48477076411d891301b109b61a983ee8477014c028826b043607641a9823b010604d42e285c7022508ee02984f90a02086c105821f03e608ec39783ee833f1b7c10883c0832f09dc13e82c106460f0206cc19f00a6086c10e821f01b218ac306837b0c450366029821b0416087c0f986250c5618a406c848505b9046e136805281b318ac310862908fa0ada004c053032e014410d820b043e062c250872f1462046c00482d50986114431f85e701b10b5616b89d280130b54167800884770c7430f823b0c410c7630f86270c5618a4316842508fa26d2083c107129d01be037804f063a0d52194c3770c1d0b1e16382c10225014e1e981d900a606dc13a808113ad05c62ef85c902e2170a121c24309310a1e0fd82b684e315ac1cc42318ad60e6a0f6c4251351026e4fb859a812f16d42d840538f02014c4ae809709fa1e6204bc0530e32025c138895d08d208c43b181ed073e0e34333867104c212c404d427180a625740ec839513d60e32134c1d11375014e0ec89eb00a5026e33886650cd619bc33686570902109451989fc80a7275c04181d907a604d40c58469037609c404d80970ec607b444e826900a61e7c35a8773050e19ec334867d0ce60b4e05384b6850f13243bb42698a021842029c0530185026e3c0809a84931294053c5b30b61026e0f684690492133c4eb409788d2092438c876303da076405082690a02029c2678097013606741a5800105960b4c236849106a610d414a83d907d5029e4ae826907a603e427f80a1014e0b140ec87630e32140447f8286814f07644ae83d30ec61c6413480f90a0213fc143832913020e441cf80a687230bac20c432983b225741e987630e3209a407c850109fe0a1c19480a1005d0ca61e9840302890a1e05080bb0f220a1c21a863b130224b2143c2bf072109a6050846904921c643b183d303da25741348329099e0a1c05d838d0dde160426e84fd086a18ee0a4863b0d6a1c5c3c986850f111c5e05187950f421a1621f81550d0918ee38b86b4850f07b42348249065209a43c28286814f1ebc35a80a9014e20ea143c0a1099e25741c681d9050e18ea3d7c6b510e2028c428428793020a1a3cfc4570a0518ee3cf863b10ba028c421479f912e210405288588f0b07644f5463b8152029c41a432984d2028419488310d6a02a4406426984d211a21bbc0a10c760dda234c1d907a611a238cc3d303b2091c234c2750e3228c20b2c16312aa05921e9c45b13da1e141a9850303b2243c234818b11fa099c2358981025e28fc1e984ec8f03014c4eb464b8102192c3c0478588b61e123ccc50107191e461628a428f0b21ac248846903160fc4133812e8eff127c2814323883a285c1914763893e092c518472f848e128408f8a308e3311a4040819c8e2f1e44051879e8c971dfc05387848c7f046c31f41ed83b209140f6890e8c7f04844a7463b86f60de431d461186a60fc2023c4b9008d07b623581ec8c1f0ddc30883750c1d0dde309863f06ee192a38ac715110a10f443e4715888610fc4544117869a0a5c1a14113822e044a383c29d14291c0e04389728dfb1e6452546c79252051229fc02711b214fc36342a7810e00441538020865b0ad419646e785ca1b9a196c32d0be5145e17b85168df70bcc45b83928df30bcc4a8406b8602002c00a802100460c8403589e08227044c00446f7884a090425385b309cd05ae08a816a8de700ac18088f2866b0cd41e6c3cd07d50b7e1cb82df13211bbe162899c8ddb120c4b589670b391b9e48089c687570eac083425b8ade166412d447388d611cc1e046e3883e163236fc0bd1391130648481ed00920db4260424d836e06a409a408f811e0932320c9410ac102fe19980be81bb03744a245f3804e008c007808888030b1420045eb86da0dac2bc426183ae27aa12ec18b03ae070a0d0c261034209722a0c4830a8225aa2f3c5f30bce05c42f5429980220a8c46d802306920f7c14c40e5839a03920c7c18f12dd03f619980fc8b57012432043a181de16aa05bc0b707411b560e889ee8da700ec3814031860600c2260c02d09810a7e172829e8da313a42174517886a10bc0a783c30a2d1b1e46c8946885310f421446b58d6a1eba042c00b010a24d2047c08f0ac11ad644c82e50ec6237c40f4573801e003404488fd0ae51ac615683ee880310042a346af85e6110c45b83088d570ab44c18586861f23a42df87ac84cb09940b142bd85060ec4140840f064a0af217dc2fb061d00fe17c803e816b01f405a80fa8c930004011463386420592317c2eb06f918761d88286811f) (q (ReplayFast.packedGroup 6 0x1ce227805f00060b2403988f70642148a039c5cf089e115c1f283e907c2017c0038003000a05ec2f185dd0ba217842ed83fd039e129c2cd857f02ce17240888235022e13941d485e502ae0a2c27a85d50bae01cc2e080e713460b540f981ff01fe0c9c080417b87d2174402f81810b9e0f842ee805f089e115c1f2828b0bc617842ed85d507fa073c0bd8073094e09342e0859b0b4e05ac2bf850f0b92045c46e85e509ea17620c0c27704f221ea039c27b04f201ca0bdc3e104f6000c164806d13b904a60fb899a821b17e41bb85f480bf017c0b6827d04ee178c22d81290bc211f425285a30b4e164c287810d021e09bc20183c10b8e12440c0817b0b96173c2e481c503fe0c3a137c05f02da178c22d81290bc211f425285a30b26043408783df0bba177c168827d088e107c19484230b9205ec12a84ed08d60072087c5df04fa09e42ed83eb080e0f6420f8446821b017c2f185e108fa12942cd857f08b6177c1f383e30bb6177450085c902f6171a03cc27d04f2068c086810f081217242ee85e50b1a107c4d3405f8bc6170c22d85df0bc21b542cd85b500be01e428285e50b4210542e440798b86116c2ef85e10daa169c287859d0a2209f413d827909f2173c0c28315085a17341f783ed12220d4c1a784910b76174c4d285ca80bf178c2e1845b0bbe178436a847d000e000c00285d70a16140c135826f00be174421083dd0bb604242e5890f0926174c1ba80788843178c22d850b0a0617840b685c3082a172416482670bbe1b542d1859304ee0b442ee83ed0866108c223840308e613b220ac17d0b8d102613e8279021a043c2e4842d0bb9017e2f085c302da0a7448a805f021a17221fec27d04ee11ec242847d078218121b2c00312190c560e5823303ee0c5201bc24b006d0b5e1fe82d680370bf400d40b181620d9202fc27d04f2017a1ebc5ed0bd1073608885c8834b069407b85bc834b001c00180050bad00de16882cf0376091401b4053839a0694029810d0bba0f842e143d3842a1ee21cdc27704f6124c19d438d89220f021bdc2d10592091c5204377880e17c21b7c8ff029104b6096815902aa1f721a1c49f0966114219bc11907b10ca62ee84210bc90c9e3c085ca84430b04019822111fd0c8e2e581f50b990c76043852484d313a426141df8f5a26544e0412d910a054c3f6412783be04b40938571148d077e15785f2837b077c0de40798b3a15642b3840700f2132a025c4ad090d00b6016800d009506960318237034905fe0bf8268862b05d412c410b87ea042a127c4150a91082e1c389068127024c127820a8627089c13041eb842a07aa0eec0f503b90c3e11a825885f7075410d827484bf073c12f891908fd01960e9806513ea147c29081690b4e0cf422f84a680a7126c0888052823f10bc08f843485eb0b8c14042dd87f2112421742db85ca282216bc45709a210620dec1150379065e0408337032d01ce039834280e30ac403842938946128414942d584ee1f620e4c1c90a810aee26884d708a105de15d84088217042c0bb419d891a0672108c0af027a084208bc111084e1392036c06d022d0b3609889d0858f05644b142ab83c22702143c159062a26e2136c31f06dd09a60ed81150269094e19080da8037006c1eb8296836b06d447641138882044a11dc561043b14cc4764125824a23a210cc2db05f507be1fa81ee81d303a44d141c1839e03ac4d089ba837b094c50c407988ba118c19340098316002410d81bd0382275c03c81dc83d7024c0f5420b843225f20f3c4c90819076609889d4837f0c9430e419f833e1c7a0d9c3f705ea1572045c0550115067e38886b70323067c0b08190833f00941558312832f0ab4293419180761ca2012c45b0049025e476850d0a361eb2012c4590e5200940d981a707c20f941f481350076025c36084750de9025e5068205057e273c04b41378b06048628988ee804b1c4422781210e5a1bc435980250e360ac44ea835f0dba1c9c362858707620c3a012c00b0049048609086f4824b160c29a88ec824311dc365411b83160644478411385ee055c2d6410b826e14ea083c0b91095036642588f90172051204bc35f0d7e1b0c04b80570d75025e07786c080af054c1b485ae80a708fc03181a48013014c10d821d012e076408d808b00ae0024105821f0652188c306862b0c4218a424082dd050d029613b827d05a20f0422b801c812f03640ec8083122500de2618450803b09dc160841d078100261a880530436082c27c823b05ae0c74004837b003a00dc250867f0d1e1a34343868b0daa08f421089e90b3500de00e823b05ae00241bd831d09f2014c13183510436082c0f98a31021600da028c6d503a2165201bc67f0d1e1a3434386d503a212b423e823d0b36168c2ce85b50a5e15642718125087e133200ec23b05ae00241bd850100a609ac1a880d90922086c10f81d903162794028801d026a0d2c0df81970bde044a00ec0d901062792004c05304c609ac1a880d9043e076400486010c0600dc34189e500a2044c518813508e20074083403780a6087c1a8800904161a5c27c82d48013014c10d820b043e1a2427c800900a6087c10d869080130c7416b823b09f21404029826301f2036410d821d03e608f425880970b3609a427185b70a8a079c0528009033e28c409089e5022a) (ReplayFast.packedGroup 6 0xc1411884a8808f001c00280030012007c2e980470916007401b83850bae0dc42e580e304e20142031c063001100de13b827b000a247c19d401d8012007c2e9848b008e16f416088ff006e0074031c21f0b9607cc0e485e0803b09f413d805f00c611e40d3801c80c706bc0dd8274806f0b0402388ff003e0024168827d04f60b240b684fd09e609cc135819f0ba616f42ef848b00be11e4250898d006d017e16780050972134c04e80ba808f171c004801f008e174c02ac05500c5011e00484fd00ee007c023817d0ba616ec2ef85e10b92153c0e986f70906172a023c0090446017c023807904ea06bc0d382bb029901e60dd81b1057605aa03bc00909e61792023c00904460b0403b898f00f2153c2798047011717942e585cd014e014203cc01f0ba501de00f80090ba6018e245804a80bf03cc07a80e3003e174c2dd85c10a9e018c2e581c700ee14842d3805192d61782025c27704f60e1c19d401f803e002427e84f30bbe17942f081d109021bdc12485c90b9a091c107403786521cc200fc3250012170c00f84f3025200dc2ef83290bc21204252859b0afe16d402585db07ce002400184ff04f60b241aa806d06b9012e09485dd001213cc2f284e50346139a01bc4fd0011007e00484fd0b860c9400482d104f60b2413c801f085e0f8c27f89c4803f13cc004401d836209d2004c00906ca007c00485c30bc600dc0038003000a17840e8847d094e16942bd80790b9e00742de804b0bae03ac1bc83988097080423e84a70b3a156427a85e50472012c07485d306a216ea00ec0090b8600dc00f85e300f2173c2f0801d0bb213d42f2847d03a2129c2cd85b51421007600485c300a200dc00f85e30136172403c85cf0b8e178423e81d1094e16742ac805f072a10ac28380b907a60e542e785e10b9a12bc119857d134600740dc85d301c603b40d5808a817307cc0fb87b90b9901e62f085e308fa00242e181d1094e166c2da801f00be13dc2f282430b8216c42e685c7058201e204dc16f0b9e13dc2f285e10482074423e809b094d01e610681eb06dd00de22b801f801209f413d8079003e00dc2e185e30bbe173c0e585050bc212a42d185a70b26143c18a85cd12220944248841f0172111a01bc079006e086c2e3403781ee01e40ea818b0012017c13e827904ea06dc01b837b0922256207bc5c700f2075407b805f029a01e40ea82c11206066207bc2d10582260420c401f8bc601e4004807303aa017c16882cf0582000c0b882470b8e0bec10d8981083205ec07f86b50b9a07ec2de81a50a9e077407b85d3003e0e241ba877481ff0b04484837d029101e62f085cb0392014400485c700e605c412385cb0bc6017c1688003059207cc07f81f90b9a1ee40f5804302ca047c0b340518bc200242e185e30daa166c2da807900a103fe2f185cb040616f206dc5c30b9604242ed40b982f6178a039c5c30bbe05d42e7401d80060b2407f4009803a0024201805f00e602960a685c680e70074004840300be0b040a28032803b002420185e300e609f413b801d08de0f040bd401d803a02940bf805f048e01cc00180b907ce060401040b98bc601cc0bd8008803b002420180a5022a01cc02f827d04ee09e4282842d003a069c237813507820ad41f5401d81b606b408b801d045a0294039850504aa0024201811500be000c16481630172010a08bc0090806017c0ed85c681b7029408a805f042a04d200ec0730012007406d82250806017c1608142821b09f413b838c803b0b4413e810d0922007206dc1d7014a045402f8003139625fc09a4009814a01cc00482d10582036c20c850504aa06f402f852309d209ec1af890481b70024052811500be000c08b8221035a06a40eb81650b8e02e602f81db028e08bc05780b901b50886052811500be04d41af8009042b01cc0de80a5022a017c282825502c6148c15a806a83b70b0410a814391fe051a08bc05f028a171a004c0a500be05fc12385e300e60b44160800303b6106420e83e70bc2008400485cb022e07cc10686ed095e173208bc2470006008408b814283b7076c0bf8247000608d4110831d04e908d60a385c6837b127c2824119888204620c0c11505a2000c16481650a4626340de417b8bb6101c2ef41198e2a220a087c4b101f328cc4b540a580e60b24168810f086a04a402f85e30bca17242ef85dd0b4216e41ce859f1402176c28285030bc211f4253896b03a6172c2dd818b092203e4052803705f5043e03981190496043c2f1411980e6178c08c84f90006001c00285c90bbe175c2f0817b08fa177c16882c9083e10cc1f183df094a17442ed85a3060a101c2c9844482f711f413e827709da11ac09485dd084612942cd85a30afe164c50085db07820f9c20185d1060a1112094c27d04f20cda08cc5e300e6043e2e785c90bbe05cc11a82d10592178423e81cf025210cc08c83e307be129c2c8810e8253073c23e8251025217320b5c2630291045e16088ff04420772076c007000600142e785d701da16ea039c073022e13dc2f2411780e6178c2278181048a0f941f0805f095a05ec0b585dd0bb6172408b8427127a26a20bdc05f02f5060603983e509ee17940c086090c0e0b4c2fe418187ca01cc27b85e5095a17842ed85cd047a279c25b417b80060b2447b8321089e148a07fc63302cd)))) (q (q (ReplayFast.packedGroup 6 0x1d64032885f002a01dc03c809d06fe026c26483f505ca00ec09882b1040a114c32483b1077e0ee447d840f0b06144c4ba8787018a053c51b8185048a049a04dc75910be019403b88f9027a00ec37f813108a6026c093409d86fe2924405407992ca0dfc524880e80ef0054032896510be23e409e82f300f2027435a855b1072292403b8810813b0a1c43c4079858e21ca032c85f11f20b9400a875900f205045048065100901e603c8a0710bd01e603c885e8137057413381848127156c35a408b94a2281203cc9290eb101de21e89690b7e07ba039c969132a2812038c157133d01b617788b880d317ac031406585e622e417288df101d018e200854703d21354134405f815a0124041838f130a251a00ac0150fb501664c485ae808f146441b401594a6217c3ac82b9008e1d644d5814f12720c04499800b10be212c00a805905b6282c057883900be0d8c031880905de25e2031c03b0e16291a02fc03b0e0a01c202cc0470eb2217c47c805900aa051202cc85f1096030c42f82e511be1d6202ac00312720bac379809511fd011e42f80470eb20ae442588f9080621dc50d82e5107221bc37e83b10409011e02a884b008e25b4060883905721d443ad875302720cbc15540478eb201544348059008e24a442b4047909623e44948871028a28b4057804680b324a443c40558eaa002c02a829d0046214c430812302aa11040da405590c2215411d89c080a70fdc1b181e5027606ca025c03b0095014603380cb0a5214b419e404b80061004172802902be0c0416c82e5055a151c2c384bd07b5011e1b18838806f0c242b0859903dd00962478206803f01244ad80990b56037c4c280691292066c02d401d825a1e1a004c3970df5001e1f981370815001617088a28007000c004827d04f613ec2788037000a0f0c2f081cf003e062c24680070bbe17941948239003a09640f98025057611e425584e30b72167c23f8062804b06bc4f5401d8a9a167c01b89e30bc1001e00f8009000613ec00e8006803f000c00484f10bca178400283c3006e000c00484f109f608e400f85c700be12c42ef85cb065203e200fc5e1003e172c30b80370472178400283c30006002427884fb0bbe0ca42e684e312d611842cd857f0b8e0f1c10b81cc803f00dc11c85e10b96073c0fa89f0800b17840028009000613ec2ef40058bba1284002801f006e000c00484f104fa09ec2f285cb0b8608e44f98323031a12e423c848901b5007e002801f0942000c00484f109f60b4413e827b059204a421a819f11ca171c01b8009042e0c8c35a401f806e000c00484f109f6007403985c70252017c2f285cb083e08cc087400780e60c4c2e340058006002427880370942123413e827b031611e425c8059095609e4002859b0b6a17940f684e30dc61722002c9e3006d000e00e85cf0006002400383870ba609f413d84d909a600142e581c5003e07d42e6818d012611e42e084a30baa15a42f0401f8012000c26f86b4800f000c00485bd09be00142e581fd0d690016004800309a6136426f827d04f6062c23c81af033a00141998356800b0b3c16089171235000e00482c1003e00cc47f822b003a09ec13c85cf0006104c2f084ef092e00142e5808b030e25ac25c8093042e166c10585c10b9205a42e9831700a617542dd834d0b51001600f800300120b0447f803309de179400e85cf04561784209848d122e012c27085bb0ba612ac02889fa8007001c00280030bae007400480250b96062c24683430a11009600e85cf008e0024160803311fe08ac012805e803f015400f4063821a176a02ac007000a000c2eb801d02da002402385cb031612341a18584808f00742e785e1039e00244b585a70a1e23742a885c10b9a024c2de80eb03fa0682012c1f50d69007e00e85cf003e00242e3822b0d6a007c2e38025008e038c02a805f001208ac2e684b90126093c2e085db046e097c2f0405f801217342ef821702e6172202ac01d004a28ec00481f500aa0aec0c585ca80ab002400f85c704560532012c047003e00242778037004a0f8402f801d001209ec00182c90116024c080805500da17842e085d300ca175202fc0090452098202cc239046617fa012c059006e002400f805f0452002424684ef004a09f413d890f00c606bc23c84ab0bee17a42fd85f100a227fa02fc059001209f413b83d70912017a032c1cf0ad1018e13e827700bf10441e040598012007c11585428097016402540518472279a023c5e10012017c023805104fa09dc13d870111c901462e3805100be011c00e80090686150c284405f8012007c00e80ed00aa245c2ec85cf0012073c07385d30b9626ec2e084810b3a024c28885cd03ea0652028c00909ae136c052401f803a09dc002801f01da040c0288949100d014600e801f01da040c02380090b7a1c2413e827b11ca017c23c4047804a0c443694037803a173a00fc01f003a09dc0038003000a173c2de85d701d600dc012870d0bbe0c44369835f0a62110c3c14037800e001400185d7008e00742e785bd01d607cc004827d04f623941a185e50bc208e40e087090ba602041cd8036808f136c004401f80120b3c002894d003e192c2de401f817616f200ec01f0012001c00180050ba600740718063008e25742dd85e109fa13fc0e985df0bae01942ea83470ba2) (q (ReplayFast.packedGroup 6 0x1f42ab805f053a084c29f88d90fba1b6436d81f300b6086c51e80ba80bf01141448003004e155c059811b05de220422183090ac200dc07440458512000c01385570166046c009871d0fce24d40998192804f25dc3b340138512000c00980270aae240c17588b4804f004c14480030166009c4a58a1f0d6a05843ba80530e9e033c143873a804f004c144800312ee0114481807d05d6017c14e8213004e220c04f87ea80bf0a24001890305d625dc009805f1106077c3f5405f85d6033c04e404592ee004c04c87688027004c1448003008a155c0b0876a80270114144800301660bbc18189770a62004c3b58715110a1fb43818123025a16b2009c9030ed61c9415f8193126604cc0958012808b0a24001897700be287c03b80c30b12158c502829d008a1d9a03bc05f0512000c4bb8077053a01143b2407780e6288c3b2405f92ee0a2400180b305de02e402f829d050e01dc06782130e921d741b180810f160e943b0407780ee1f7202fc977087a0a2400180b3140a022c2b180d501a6017c0678749107a064c2a5886481a7038c016405f92ee1f74502805f0ac102e64bb88aa813f048c089407380e61f9a04ec303115a0464423853d06c6190204cc289080a000a03ac075037e293202fc53300bd02463e389290e6d01d626481770171000e03a80030f660ae439b407580ea000a044c2ed0a66024203ac9610b16208a034c44909ba0e7c3bf82e703c60edc4db84e906620fea031c2050562035c4e340518a1a14d42b18583140a28e4026c29d12f5010651088fe803b28ac15c88b08007005404e8075003a010403480eb01da03c43d9803900760ab422980db029e1cdc367813100a21ac420085eb143a0eb400188fd0306052c03182bf0b2e0f6c2bc84eb009a037c04481c30132034c04f40f18df21e3a076c0570f5103ae00e8041013a0b1c3e440db86d21e1a04ec01d00821df406d801d0082027451187a8813b01d4034801d008200541cb82ef0726158430a84430d9a1b2404e40db803a010439b4075803a01043e24069803a01043e3404b872e020a020c015009603ac07980ed0082036c00a82e5040a0ac4004839700760b1c03a86b504222254389806881b70dfc00480f1107d01d61fa80da808303b407980eb0082012a019c2e51446212c50d803280830b9400a839705de00ec158820500ea0ec407a804107ea037406d86b504221b5c03487e280830ec402040f58562271c19282e5040a0ec41cb82ef00820dfc3ea83630fde0e2a076c0f3002a03ac02580f501ee03e407686b5099202a4411804980920b0c4c740ed81da220207cc01501ea1be442240f78012005207ac0f501ee1fa2024c0ad0092253430940f79446220207ac39705de00ec30a83930ac203a6299844305de01dc4a18189013a125439180e90db503ce02580f3116103c61cb808f0e0e03c2079c2e511be20ca078c5370aea0e2a076c13d015e00ba03ac2b1138e0b94102800b074e00841ef807481d7012c07588cf1156015c4478071106103ae025803b119e03ac15889c705ca081407680f10fbe01c43e940f19446035c387843d00d62242076c2e5040a0ac44e384430ff6035e00580d681d7233c177803b0fce288c43f84430e3a03a445788ed02aa143408585630246270414e83a681d326ac035814f053a25c40f0830881af0e9c01083df07ca0d2432686390516190a05dc2ef08860e4c04e8560809700543b9804b0eee1d9c05d80d7002a0e5c17786b5099202a41fa80db053a26f416f8561064a187412d40db89920b944e38283064a0ec41ff8a4c81af02bc42540bb8df21d32025c7730eee1d9c05d804a8187079c35a40bb802a0e5c053c9450ac216644928a388097029c02587788173132449b404b8e721ae4025875e814f0bbc22180150c2a0e5c1c985610abe154c299859911ce250c1d881890b0e027414e849b093a0a3204ec5330b320fd4473890b12e222844a1898b07660ed4263815106c2119a041c23b0ad9017e0aa8970803b007402f892912ca1eca02fc0970e6a0b8c4a98732803b007400a80b912521ecc4948823017600ec15a844907f2029c175892901061b7c06b80c3108a02b4024805f1406251c00f81a90596027206bc03b12520ad422483f9014e1fa2061c2ef12a102ee49488aa817300ec04b84490e6a0ab417183bd04fe1ab416b8334812f249c3b3407586a20d2431b401d85de005405c8929003a1e8c3d887b5072e110411d830a803b005400e809700ea0e5c494856d1165025e49488af10fe02ec04b87e6817724a44d88820803b24a42b0855f0aca0c3405d801d00eb24a4440401d872e144c29982b5125201d4476801c80eb0bac00588ff14160084050807501e2095c476889a803b00743f640bb8ac214cc45788ed10fd02e639b8015124e1d941cb80b90eba15b43b540b9924e22042b0853311da1daa053c301131a01aa02ec05d0f0a0ce2028c2b10262114c1f8402d887a0bbc502808b133e15842af815b144e144c2a9836112ea01441474003800600b2052c00301ad027600184c08137000c25a407980060b6203bc2ef11da28b428685350ac6160c1c983730819005600a879c80e304c415886e7004d01962208070802b00542c5880c802b0054179885f11f201944b2813d00ee218c433885b0ab620e4524880880ef) (ReplayFast.packedGroup 6 0xa8c00d82990692283c15f8294803710c415f82a30c360a1200cc06f07560292007c6fb0fd1002600780091102065c40a400f801e00240018766802f0004452400f805e0364004400d8242157a004c037008e00243af800f001a2052007c8930ebe0004444800f12be22544a285610b322204172801394aa0812004c0470012007401b8009008e110c31382e90081002600b88b1002e00dc009800910be110c45583970c8e007c32882a50512107c1e882fd0036235c295864d052610dc00c834b0c7a182c15b859b0b4e15fc2da850f07960f140d1846109c6195427584f109f2037c12e86530c6a186401380e4804b055c214401f9166007c1cb88aa803f25142af81210fd1005e01b80470026002401d801710ea233c0258042802f0a842c383b10886005c3ed8007003e21da00bc0170542161c1d88057003f00ec01e401788860a842c383b112be005c3ed800710ed005e4af82a10b0e110c1d88017072e1fec00388d0802f0ec406e86fb0ff9002600a8001117a230c00487f28027011c01b801312c20004452801705fe1c84152879b13860f3c1a080b1003d004e01b8013116222ac42f8443072e0004452802511660f244a285630aee20743cd4025800219144524013806e011c029803b00aa00a417282ff0542271c2c38017052e0f3c4e1802506920efc04d83450a0612ec009807880af1dcc3bc839701b90156000876e80a70ac400583a1138e008400a83510002230c45e8443072e191a023c7a9005f00bc3e3404391a600f615688d707a20bf4251833f07d610043688578805f00dc221802e806f229c3df82ad019220ba017c1470c4d00b617c83f702b22132013c63503fe18c2012c4a30049004e24f84bd08f20c7c18d8358801f289442a4005805e003c00280130edd003e2248043006e009c016802905d60d9c17e83f900fe0f4401e811d001d010e016802905d60d9c01b8017007b0bf41e882dd053612f4136403788920bf41fc898d005a00a4175836706d60db4201835f006e241420d4037805a00a4201835f006e00f401682fd07f2263401482eb06ce009c201835f0722010c26b893a80870bf41ea83af020a003a01ec02d00520bac1b388ff012a1e3201bc2fd07f211244c683bb076e105c49d8366805b004c39b402785fa0fe4226898d08060d7c3eb83d1054a057400c812f0a55007e12980428027257c00289291149000e15380030639001601b844900260fe401382eb0dbe240c0028055015a2964501801f06da0dac4d98905072201742458479056a0f32002c013136200043fc8027005e004c1758903000200b436f800511460bdc427886d018e0794023403780021dc2017c40306be01a2016c0011191009e00087be80270004417400f84ca10ca006c2b5073e277a001c00d056a021c01683828003003c14480030002058439b400f801e00043d98289000600043be89230e6d003e00087a900da000404887b28003004c01b828900060004177800f004e05843a14027897e015c083838102c200f439e400f804e0a240078003053a1d9c18e8087001a149c016c31906b5009e007829d0b0e0a240018107130623e2007c02d001e009c1448003019e00043e7402d8512014c001400f8512000c016802f001d015e0b08746805f009c055884b129605843b4402d805a00bc01380ab109600e403988ae805b00bc01380ab1096038c01688b2805f003c20f80e3004e023406d814f00ae00bc2af4057804e02ac425816d033e0bbc184830708760e54068876706fa0afc16182c5131a03343cb845480a70e04013400f801e1abc029402f8a26154c0174053804e014c317889280a7014c02b806511a5015e317802680a7009c1c0805305d6224c01380ab00a60b0c06682eb058a0afc3b482ef00b20d7c21d898d0a2e13ac196405386fa009a009c5550025009e14480030aaa009c01bc0011061009e1448003006e014c01380011005009e01389cd05de024a029c03700a612fc000880080a700dc25f8037027e0bac000828900060e8c40d81e500a6188441381f1089501161cb8014806f0a240018045000200dc02b805b102e204c38886eb0ffe1f3404582b1010a206202dc05700020bbc02d844300be20043e582e500c5017e221899680b7000402d4037800200dc40981070d5623e201bc00105de017c22183090ac2166401b890b11420d8c1b986e10dca02ea02fc001012e016e06c8824808b00041778289008a00544c8808f0abe1db43ff4045808a016c00082ef00be0c24221881480bf016c00085610ade166402f881305ca212c08382b101421ad426482bc80bf1abc02dc0011066015e000805a808b011400080570e7d016e4938822808b00043a189270e8d00f62ad8740805f25d43c38291137e08fc0888067019611942944027800220ca007c8150003000405f8013000224bc4cc8061016e089c00740138512000a007c0fd01c228a2000c0010512000c2ab8405116100061448003004e05840228289000602cc013802f1206004c000807d05de0a7429f88d900b6089c10d80b5020603141ca89750a26157c185843b0fc1000616282bf00fa0bbc02f80770abe144c2a9803d12ea1e1c14889dd018a053c1e18001001a003c07d84390ec6016a03bc307072a26b202fc07d056a14fa022c0450512000c0598027005e))) (q (ReplayFast.packedGroup 5 0x340038a1f0051001e00380a90031001e0068009059a001a004c011099207cc024800f00120032008c0110041002617c82cd001100464b2800d801a003c008851511dd004610e800f801e00bc10c8017003e00bc0c88010806300bc4b0801a805f0acc00a40098012028c01740018002284a014c0011145009e00087c2804b00043e040218002232a00ec0011191006e00087be80330004436401780021dc200ac001114d004e000882e801f0004466400d80022232004c0010e95001e0008756800b00043d340038ff200060138017031e00741818001000a0a1c0014001800e00044584003800e22ca000c0030002001c01387e9031e2292001c01b0012006400a82f30072009c00180071102217c00088a512be0aa44598137002610341e184c5139e0afc165800f115600344ec400f800e030448e800e802b006c35a80270006001c440801510bd007600387e88037009c0ec80168033001c3d94017800e005a00ac44302a600d44c38538802710f41788157004a163c2bb82090a3a158c0bc803f01ce0e4a003c3030026007c0034013804e06440038011855e04c422988eb148a23ec2b94007804e0ae40008007002222f2003c027125200040098011004e001c5118003008a222c4638443002a1ef2009c001004e24a4009401585ca002c1588205004600844e3835107ca191a009c011004e001c511801305e2005401380071446004c5034015804e000c00a87a50f5618543dd40138002006450580270022001c51180128033004400380271446002c01582b1002600cc1d382db0b0e271c010835100f604ac00c4013804e000c02280830f49001e00880370036004401b801d0076004401b80010f6e00dc0098011002a000444f80270052221c12b8929000200a44438157088222fc003804d006100a60008965005222fa009c0370022007400d803d002200dc00088bf0082221c3db82e5004e04dc00940418022000452787b6806f009c4948036807b24a40134037806e004400a803b8006009a01bc037072e0044000803b11161fdc37d88c68077000400888c3072e029c00080110ef600dc0088397128a000400687a4806f00dc0008011118900de0088027006e10f401d800100e220b201dc037087a004400087ba806f004401b88f9027a0bc41cb8001061615842b7859900761fd403a87e480770bc41cb830b0abe144c17887d0806f004417883970616158429980010ef605644b887ba80230044013402f83ca031c0448515132500a60288848803f001400f4009860610ec004402780aa1d9c39b829f0e89007e2278008803b00043f8401b80022302008c8db0022) (q (ReplayFast.packedGroup 2 0x4ac1d5807b009e0292003c01703e6006c0008a23002a1b1c47c400590960052001c01511aa1cac157828105ea0afc16282af0002288c1d88003000a009c0928024800703bc005806b00460f944c640018006001c00082b30039001e159803080030acc00d800700020e0400a4001801e000401640078026) (ReplayFast.packedGroup 1 0x2b3000e00a400b80010006002c015801b000a02f40578015055e0cac5068931074e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14334 : (runProg 6 (evenMask 217) (s14334,get4 s14334 0) p14334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h18 h21 h22 h38 h47 h52 h72 h82 h85 h108 h111 h116 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u18 (R u2 (R u1 Z38 1) 2) 18)
  have u6 := (R u18 (R u2 (R u1 Z41 1) 2) 18)
  have u10 := (R u18 (R u2 (R u1 Z43 1) 2) 18)
  have u34 := (R u18 (R u2 (R u1 Z45 1) 2) 18)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s14334 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7178 u10 10) u34 34),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1516,(R u101 Z2740 101),Z4614⟩,⟨⟨(R u108 Z604 108),(R (R (R Z7647 u34 34) u47 47) u111 111),(R u108 Z604 108),(R u108 Z604 108)⟩,(R Z1760 u66 66),(R u57 Z2949 57),Z5338⟩,⟨(R Z828 u72 72),(R u101 Z2000 101),(R u128 Z3310 128),(R Z6312 u34 34)⟩,⟨Z1238,(R Z2354 u38 38),Z3787,(R (R Z6906 u6 6) u10 10)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R (R Z7251 u10 10) u34 34),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,Z1540,Z2811,(R (R (R Z4801 u8 8) u22 22) u72 72)⟩,⟨⟨Z671,(R (R Z7700 u47 47) u111 111),Z671,Z671⟩,(R u116 Z1847 116),(R u121 (R u91 Z3040 91) 121),(R Z5814 u124 124)⟩,⟨(R u91 Z982 91),(R u121 Z2106 121),Z3439,(R (R (R Z6552 u34 34) u47 47) u111 111)⟩,⟨(R u27 Z1363 27),(R u108 Z2474 108),Z3861,(R Z6944 u6 6)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z7343 u34 34),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u27 Z1571 27),Z2869,(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z717,Z7785,Z717,Z717⟩,(R u101 Z1890 101),(R u121 Z3149 121),(R (R Z6062 u6 6) u34 34)⟩,⟨Z1141,(R u108 Z2205 108),Z3564,(R (R Z6753 u4 4) u10 10)⟩,⟨(R u91 Z1392 91),(R Z2592 u82 82),(R (R Z3984 u8 8) u72 72),(R Z7013 u6 6)⟩⟩,⟨⟨⟨(R Z511 u66 66),(R Z7451 u34 34),(R Z511 u66 66),(R Z511 u66 66)⟩,(R Z1632 u64 64),(R u57 Z2923 57),(R Z5100 u22 22)⟩,⟨(R Z776 u111 111),(R u101 Z1936 101),Z3209,(R Z6169 u10 10)⟩,⟨Z1193,(R u37 Z2281 37),Z3690,(R (R Z6829 u4 4) u34 34)⟩,⟨(R Z1446 u124 124),(R u116 Z2680 116),(R (R (R Z4040 u8 8) u72 72) u124 124),(R (R Z7113 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z7193 u10 10),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1526 u22 22),(R Z2774 u38 38),(R Z4724 u124 124)⟩,⟨⟨(R u108 Z611 108),(R (R Z7655 u47 47) u111 111),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1765,(R u121 Z2977 121),(R Z5452 u22 22)⟩,⟨(R u18 Z898 18),(R (R Z2034 u8 8) u38 38),(R u128 (R Z3315 u124 124) 128),(R (R Z6332 u47 47) u111 111)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2376,Z3816,(R Z6920 u6 6)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z7257 u10 10),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,Z1545,Z2829,(R (R (R (R Z4810 u8 8) u22 22) u72 72) u124 124)⟩,⟨⟨Z687,(R Z7746 u34 34),Z687,Z687⟩,(R u116 Z1854 116),(R (R (R Z3077 u44 44) u52 52) u64 64),Z5871⟩,⟨(R u116 Z1022 116),(R u108 Z2144 108),Z3463,(R (R Z6610 u47 47) u111 111)⟩,⟨(R u91 Z1379 91),(R u57 Z2490 57),Z3866,(R (R (R Z6977 u6 6) u47 47) u111 111)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z7362,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1585 91),(R u116 Z2886 116),(R (R (R Z4886 u8 8) u72 72) u124 124)⟩,⟨⟨Z732,(R (R Z7803 u47 47) u111 111),Z732,Z732⟩,(R u101 Z1894 101),Z3178,(R (R (R Z6081 u6 6) u47 47) u111 111)⟩,⟨(R Z1145 u85 85),(R u108 Z2253 108),Z3602,(R (R Z6769 u4 4) u34 34)⟩,⟨(R u27 Z1398 27),(R Z2618 u52 52),(R (R Z3996 u8 8) u72 72),(R (R (R Z7029 u6 6) u47 47) u111 111)⟩⟩,⟨⟨⟨(R u91 Z544 91),Z7459,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u128 Z1642 128),(R u121 Z2930 121),Z5136⟩,⟨Z789,(R u101 Z1940 101),(R u128 Z3239 128),(R Z6176 u10 10)⟩,⟨(R Z1198 u85 85),(R u101 Z2311 101),Z3716,(R (R Z6845 u4 4) u34 34)⟩,⟨Z1483,(R u116 Z2692 116),(R Z4256 u22 22),(R (R (R Z7132 u34 34) u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z7200 u10 10),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1531,Z2790,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R Z642 u5 5),Z7676,(R Z642 u5 5),(R Z642 u5 5)⟩,(R (R Z1788 u3 3) u33 33),(R u121 Z2981 121),(R Z5508 u22 22)⟩,⟨(R u27 Z954 27),(R Z2061 u72 72),Z3341,(R (R Z6474 u47 47) u111 111)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2380,Z3828,(R Z6929 u6 6)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),(R (R (R Z7278 u10 10) u47 47) u111 111),(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,Z1553,Z2854,(R (R Z4834 u8 8) u72 72)⟩,⟨⟨Z706,(R (R (R Z7760 u34 34) u47 47) u111 111),Z706,Z706⟩,(R u116 Z1860 116),(R u57 Z3118 57),(R Z5966 u4 4)⟩,⟨(R u116 Z1034 116),(R u108 Z2155 108),Z3517,(R (R Z6684 u47 47) u111 111)⟩,⟨(R u91 Z1383 91),Z2541,Z3876,(R (R Z6995 u6 6) u34 34)⟩⟩,⟨⟨⟨Z488,Z7385,Z488,Z488⟩,(R u91 Z1592 91),(R u116 Z2891 116),(R (R (R Z4898 u8 8) u72 72) u124 124)⟩,⟨⟨Z753,(R (R Z7835 u47 47) u111 111),Z753,Z753⟩,(R u101 Z1899 101),(R u128 Z3186 128),(R Z6090 u6 6)⟩,⟨(R u21 Z1150 21),(R u108 Z2262 108),Z3620,(R Z6781 u4 4)⟩,⟨(R u27 Z1403 27),(R u116 Z2626 116),(R (R Z4012 u8 8) u72 72),(R Z7044 u10 10)⟩⟩,⟨⟨⟨(R u91 Z555 91),Z7476,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u128 Z1651 128),(R u121 Z2936 121),Z5177⟩,⟨(R Z803 u8 8),(R u37 Z1961 37),(R u128 Z3293 128),(R Z6202 u10 10)⟩,⟨Z1208,Z2329,Z3746,(R (R (R Z6858 u4 4) u47 47) u111 111)⟩,⟨(R Z1498 u85 85),(R (R u116 Z2699 116) u124 124),(R Z4348 u22 22),Z7139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),(R Z7236 u10 10),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1536,Z2800,(R (R Z4780 u8 8) u72 72)⟩,⟨⟨Z666,(R (R (R Z7692 u34 34) u47 47) u111 111),Z666,Z666⟩,Z1815,(R u57 (R u27 Z3012 27) 57),Z5703⟩,⟨(R u91 Z971 91),(R u121 Z2093 121),Z3386,Z6522⟩,⟨(R Z1354 u82 82),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3854,(R Z6937 u6 6)⟩⟩,⟨⟨⟨Z300,(R (R Z7302 u47 47) u111 111),Z300,Z300⟩,(R u27 Z1560 27),Z2858,(R (R Z4864 u8 8) u72 72)⟩,⟨⟨Z711,(R (R Z7771 u47 47) u111 111),Z711,Z711⟩,(R u37 Z1880 37),(R u121 Z3138 121),(R (R (R Z6012 u4 4) u47 47) u111 111)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z2160,Z3545,(R (R (R Z6743 u4 4) u47 47) u111 111)⟩,⟨(R u91 Z1388 91),(R u116 Z2570 116),Z3883,(R (R (R Z7004 u6 6) u47 47) u111 111)⟩⟩,⟨⟨⟨Z504,(R Z7434 u34 34),Z504,Z504⟩,(R Z1628 u64 64),(R u128 (R u116 Z2902 116) 128),(R Z5088 u22 22)⟩,⟨(R Z772 u111 111),(R u101 Z1904 101),(R u128 Z3196 128),(R Z6129 u34 34)⟩,⟨(R u21 Z1164 21),(R (R u108 Z2273 108) u124 124),Z3663,(R (R (R Z6788 u4 4) u47 47) u111 111)⟩,⟨(R u91 Z1423 91),Z2646,(R (R Z4024 u8 8) u72 72),(R Z7072 u34 34)⟩⟩,⟨⟨⟨Z592,Z7486,Z592,Z592⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2945 121),Z5189⟩,⟨Z822,(R u37 Z1974 37),(R u128 Z3300 128),(R Z6224 u10 10)⟩,⟨(R (R Z1225 u8 8) u22 22),Z2345,Z3760,(R (R (R Z6876 u4 4) u47 47) u111 111)⟩,⟨Z1507,(R u101 Z2729 101),(R Z4364 u22 22),(R (R Z7147 u47 47) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z7183 u10 10) u47 47) u111 111),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1519,Z2753,Z4616⟩,⟨⟨(R u108 Z606 108),(R Z7649 u34 34),(R u108 Z606 108),(R u108 Z606 108)⟩,(R Z1761 u66 66),(R u57 Z2950 57),Z5388⟩,⟨(R Z829 u72 72),Z2011,(R u128 (R Z3311 u124 124) 128),Z6318⟩,⟨Z1249,(R Z2355 u38 38),Z3810,(R (R Z6909 u6 6) u10 10)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R (R (R (R Z7252 u10 10) u34 34) u47 47) u111 111),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,Z1542,Z2813,(R (R (R Z4804 u8 8) u22 22) u72 72)⟩,⟨⟨Z674,(R (R Z7707 u47 47) u111 111),Z674,Z674⟩,Z1848,(R u121 (R u91 Z3041 91) 121),Z5816⟩,⟨Z989,Z2112,Z3441,(R Z6563 u34 34)⟩,⟨(R u27 Z1371 27),(R u128 (R u108 Z2478 108) 128),Z3862,(R (R Z6972 u6 6) u34 34)⟩⟩,⟨⟨⟨(R Z348 u72 72),(R Z7356 u34 34),(R Z348 u72 72),(R Z348 u72 72)⟩,(R u27 Z1572 27),Z2875,(R (R Z4879 u8 8) u72 72)⟩,⟨⟨Z720,(R (R Z7788 u47 47) u111 111),Z720,Z720⟩,(R u101 Z1891 101),Z3155,(R Z6066 u6 6)⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z2222 u111 111),Z3572,(R (R (R Z6754 u4 4) u10 10) u34 34)⟩,⟨(R u91 Z1393 91),Z2594,(R (R Z3988 u8 8) u72 72),(R Z7014 u6 6)⟩⟩,⟨⟨⟨(R u27 Z518 27),Z7455,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u128 Z1636 128),(R u57 Z2924 57),(R Z5101 u22 22)⟩,⟨Z777,(R u101 Z1937 101),(R Z3233 u64 64),(R Z6170 u10 10)⟩,⟨(R Z1195 u85 85),(R u37 Z2285 37),Z3694,(R (R (R Z6834 u4 4) u47 47) u111 111)⟩,⟨Z1447,(R u116 Z2683 116),(R (R Z4044 u8 8) u72 72),Z7116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z7196 u10 10),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1527,(R (R Z2776 u22 22) u38 38),(R (R Z4747 u8 8) u72 72)⟩,⟨⟨Z612,Z7658,Z612,Z612⟩,Z1773,(R u121 Z2978 121),(R Z5476 u22 22)⟩,⟨Z936,(R (R Z2035 u8 8) u38 38),(R u128 (R Z3316 u124 124) 128),Z6340⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2377,Z3823,(R Z6921 u6 6)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R (R Z7260 u10 10) u47 47) u111 111),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,Z1546,Z2841,(R (R (R Z4811 u8 8) u22 22) u72 72)⟩,⟨⟨Z699,(R (R (R Z7754 u34 34) u47 47) u111 111),Z699,Z699⟩,Z1857,Z3105,(R (R Z5954 u4 4) u6 6)⟩,⟨(R u116 Z1025 116),(R u108 Z2145 108),Z3469,(R (R Z6612 u47 47) u111 111)⟩,⟨(R u91 Z1380 91),(R u121 Z2523 121),Z3868,(R Z6983 u6 6)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z7365 u47 47) u111 111),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1586 91),(R u128 Z2887 128),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R Z747 u47 47),(R (R Z7809 u47 47) u111 111),(R Z747 u47 47),(R Z747 u47 47)⟩,(R u101 Z1895 101),(R Z3179 u64 64),(R (R (R Z6082 u6 6) u47 47) u111 111)⟩,⟨(R (R Z1146 u82 82) u85 85),(R u108 Z2256 108),Z3613,(R Z6771 u4 4)⟩,⟨(R u27 Z1399 27),(R Z2619 u52 52),(R (R Z4000 u8 8) u72 72),(R Z7037 u10 10)⟩⟩,⟨⟨⟨(R u91 Z546 91),Z7462,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u128 Z1647 128),(R u121 Z2931 121),Z5158⟩,⟨Z793,(R u101 Z1941 101),(R u128 Z3246 128),(R Z6188 u10 10)⟩,⟨Z1199,(R u101 Z2320 101),Z3719,(R (R Z6846 u4 4) u34 34)⟩,⟨(R Z1494 u85 85),(R (R u116 Z2694 116) u124 124),(R Z4314 u22 22),(R Z7134 u34 34)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z7228 u10 10) u34 34),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1532,Z2794,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z647,(R (R Z7679 u47 47) u111 111),Z647,Z647⟩,Z1812,(R u121 Z2982 121),(R Z5584 u124 124)⟩,⟨(R u91 Z964 91),(R Z2062 u72 72),Z3382,(R (R Z6476 u47 47) u111 111)⟩,⟨Z1307,Z2381,Z3829,(R Z6930 u6 6)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R (R (R Z7284 u10 10) u47 47) u111 111),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R u27 Z1554 27),Z2855,(R (R Z4842 u8 8) u72 72)⟩,⟨⟨Z708,(R (R (R Z7761 u34 34) u47 47) u111 111),Z708,Z708⟩,(R u116 (R u108 Z1861 108) 116),(R u121 Z3132 121),(R Z5998 u4 4)⟩,⟨(R u116 Z1035 116),(R u108 Z2156 108),Z3519,(R (R (R Z6714 u4 4) u6 6) u10 10)⟩,⟨(R u91 Z1384 91),(R u18 Z2548 18),Z3880,(R (R (R (R Z6996 u6 6) u34 34) u47 47) u111 111)⟩⟩,⟨⟨⟨Z497,(R Z7424 u34 34),Z497,Z497⟩,(R u91 Z1596 91),(R u116 Z2892 116),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨Z755,(R (R Z7846 u47 47) u111 111),Z755,Z755⟩,(R u101 Z1901 101),(R u128 Z3187 128),(R Z6094 u6 6)⟩,⟨(R u21 Z1151 21),(R u108 Z2267 108),Z3642,(R Z6782 u4 4)⟩,⟨(R u27 Z1404 27),(R u116 Z2627 116),(R (R Z4016 u8 8) u72 72),(R Z7047 u10 10)⟩⟩,⟨⟨⟨(R u91 Z557 91),Z7477,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u128 Z1652 128),(R u121 Z2939 121),Z5181⟩,⟨Z806,(R u37 Z1962 37),(R u128 Z3294 128),(R Z6210 u10 10)⟩,⟨Z1210,Z2332,Z3747,(R (R (R Z6869 u4 4) u47 47) u111 111)⟩,⟨Z1500,(R u37 Z2703 37),(R Z4354 u22 22),(R (R Z7140 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R (R Z7238 u10 10) u34 34),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1537,Z2802,(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z668,(R Z7695 u34 34),Z668,Z668⟩,Z1817,(R u57 (R u27 Z3014 27) 57),(R Z5811 u124 124)⟩,⟨(R u91 Z977 91),(R u121 Z2096 121),Z3388,(R Z6538 u34 34)⟩,⟨(R Z1355 u82 82),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3858,(R Z6940 u6 6)⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z7304,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,(R u27 Z1564 27),Z2859,(R (R Z4869 u8 8) u72 72)⟩,⟨⟨Z712,Z7773,Z712,Z712⟩,(R u37 Z1885 37),(R u121 Z3142 121),(R Z6030 u6 6)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),Z2168,Z3546,(R Z6745 u4 4)⟩,⟨(R u91 Z1389 91),(R u116 Z2578 116),(R (R Z3976 u8 8) u72 72),(R Z7006 u6 6)⟩⟩,⟨⟨⟨(R Z506 u66 66),Z7435,(R Z506 u66 66),(R Z506 u66 66)⟩,(R Z1629 u64 64),(R u128 (R u116 Z2903 116) 128),(R Z5090 u22 22)⟩,⟨(R Z773 u111 111),(R u101 Z1932 101),(R u128 Z3197 128),(R Z6131 u34 34)⟩,⟨Z1168,(R (R u108 Z2274 108) u124 124),Z3668,(R Z6791 u4 4)⟩,⟨(R u91 Z1425 91),(R u116 Z2674 116),(R (R Z4028 u8 8) u72 72),(R (R Z7077 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u108 Z600 108),(R Z7643 u34 34),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u101 (R u65 Z1703 65) 101),Z2946,(R Z5190 u124 124)⟩,⟨(R Z824 u72 72),(R u101 Z1987 101),(R u128 Z3304 128),(R Z6254 u34 34)⟩,⟨Z1228,Z2348,Z3762,(R Z6892 u6 6)⟩,⟨Z1510,(R u101 Z2732 101),(R Z4368 u22 22),(R (R Z7158 u47 47) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z7190 u10 10),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1522 u22 22),Z2755,(R Z4684 u124 124)⟩,⟨⟨Z608,(R Z7650 u34 34),Z608,Z608⟩,(R Z1762 u66 66),(R u57 Z2951 57),(R Z5427 u22 22)⟩,⟨(R u65 Z872 65),Z2028,(R u128 (R Z3312 u124 124) 128),Z6328⟩,⟨(R Z1252 u72 72),Z2367,Z3811,(R (R Z6911 u6 6) u10 10)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z7254 u10 10) u34 34),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1543,Z2815,(R (R (R Z4807 u8 8) u22 22) u72 72)⟩,⟨⟨Z675,(R (R (R Z7736 u34 34) u47 47) u111 111),Z675,Z675⟩,(R u116 (R u108 Z1852 108) 116),(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z5866 u124 124)⟩,⟨(R (R Z1014 u4 4) u52 52),Z2117,Z3443,(R Z6564 u34 34)⟩,⟨(R u27 Z1377 27),(R u128 (R u108 Z2480 108) 128),Z3863,(R Z6973 u6 6)⟩⟩,⟨⟨⟨(R Z349 u72 72),(R (R (R Z7357 u34 34) u47 47) u111 111),(R Z349 u72 72),(R Z349 u72 72)⟩,(R u91 Z1580 91),(R (R Z2880 u52 52) u64 64),(R (R Z4884 u8 8) u72 72)⟩,⟨⟨Z724,(R (R Z7789 u47 47) u111 111),Z724,Z724⟩,(R u101 Z1892 101),Z3158,(R Z6070 u6 6)⟩,⟨(R (R Z1143 u82 82) u85 85),(R u108 Z2250 108),Z3591,(R (R (R (R Z6759 u4 4) u10 10) u47 47) u111 111)⟩,⟨(R u27 Z1395 27),(R Z2615 u52 52),(R (R (R Z3990 u8 8) u22 22) u72 72),(R (R (R Z7022 u6 6) u47 47) u111 111)⟩⟩,⟨⟨⟨(R u27 Z522 27),(R (R Z7456 u47 47) u111 111),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1640,(R u57 Z2926 57),Z5108⟩,⟨Z783,(R u101 Z1938 101),(R (R Z3234 u47 47) u64 64),(R Z6171 u10 10)⟩,⟨(R Z1196 u85 85),(R u101 Z2307 101),Z3696,(R (R Z6842 u4 4) u34 34)⟩,⟨(R u21 Z1455 21),(R u116 Z2686 116),(R (R Z4048 u8 8) u72 72),Z7119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R (R Z7197 u10 10) u47 47) u111 111),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1528,(R (R Z2777 u22 22) u38 38),(R (R (R Z4753 u8 8) u22 22) u72 72)⟩,⟨⟨Z618,(R (R Z7662 u47 47) u111 111),Z618,Z618⟩,(R Z1786 u33 33),(R u121 Z2979 121),(R (R Z5478 u22 22) u124 124)⟩,⟨(R u27 Z941 27),Z2058,Z3326,(R Z6454 u34 34)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2378,Z3824,(R Z6926 u6 6)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z7262 u10 10),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,Z1548,Z2850,(R (R (R Z4812 u8 8) u22 22) u72 72)⟩,⟨⟨Z702,(R Z7756 u34 34),Z702,Z702⟩,(R u116 (R u108 Z1858 108) 116),(R u57 Z3106 57),(R (R Z5956 u4 4) u6 6)⟩,⟨Z1032,Z2148,Z3475,Z6622⟩,⟨(R u91 Z1381 91),(R u121 Z2529 121),Z3874,(R Z6986 u6 6)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z7371,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1590 91),Z2889,(R (R Z4894 u8 8) u72 72)⟩,⟨⟨Z751,(R (R Z7810 u47 47) u111 111),Z751,Z751⟩,(R u101 Z1896 101),(R Z3180 u64 64),(R (R (R Z6083 u6 6) u47 47) u111 111)⟩,⟨(R Z1147 u82 82),(R u108 Z2258 108),Z3616,(R (R (R Z6774 u4 4) u47 47) u111 111)⟩,⟨(R u27 Z1400 27),(R u116 Z2621 116),(R (R Z4004 u8 8) u72 72),(R Z7041 u10 10)⟩⟩,⟨⟨⟨(R u91 Z548 91),(R (R Z7463 u47 47) u111 111),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u128 Z1648 128),(R u121 Z2932 121),Z5174⟩,⟨Z796,Z1958,(R Z3263 u111 111),(R (R Z6194 u10 10) u34 34)⟩,⟨Z1201,(R u101 Z2322 101),Z3742,(R Z6848 u4 4)⟩,⟨(R Z1495 u85 85),(R (R u116 Z2695 116) u124 124),(R Z4320 u22 22),(R Z7135 u34 34)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R (R Z7233 u10 10) u47 47) u111 111),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1534,Z2797,(R (R Z4771 u8 8) u72 72)⟩,⟨⟨Z648,(R (R Z7680 u47 47) u111 111),Z648,Z648⟩,Z1813,Z2999,Z5676⟩,⟨(R u91 Z967 91),(R Z2063 u72 72),Z3384,Z6510⟩,⟨(R Z1330 u10 10),Z2435,Z3830,(R Z6934 u6 6)⟩⟩,⟨⟨⟨(R Z297 u72 72),(R Z7297 u34 34),(R Z297 u72 72),(R Z297 u72 72)⟩,(R u27 Z1558 27),Z2856,(R (R Z4855 u8 8) u72 72)⟩,⟨⟨Z709,(R Z7766 u34 34),Z709,Z709⟩,(R u116 (R u108 Z1864 108) 116),(R u121 Z3136 121),(R Z6006 u4 4)⟩,⟨(R Z1036 u82 82),(R u108 Z2157 108),Z3524,(R (R (R Z6721 u4 4) u6 6) u34 34)⟩,⟨(R u91 Z1385 91),(R u18 Z2559 18),Z3881,(R (R Z6999 u6 6) u34 34)⟩⟩,⟨⟨⟨Z498,(R (R Z7429 u47 47) u111 111),Z498,Z498⟩,(R u91 Z1597 91),(R u128 Z2894 128),(R (R Z4900 u8 8) u72 72)⟩,⟨Z758,(R u101 Z1902 101),(R u128 Z3188 128),(R Z6102 u10 10)⟩,⟨(R u21 Z1152 21),(R (R u108 Z2270 108) u124 124),Z3645,(R (R Z6783 u4 4) u34 34)⟩,⟨(R u91 Z1421 91),Z2632,(R (R Z4020 u8 8) u72 72),Z7056⟩⟩,⟨⟨⟨Z565,(R (R Z7480 u47 47) u111 111),Z565,Z565⟩,Z1653,(R u121 Z2941 121),(R Z5187 u124 124)⟩,⟨Z815,(R u37 Z1970 37),(R u128 Z3298 128),(R (R (R Z6214 u10 10) u47 47) u111 111)⟩,⟨Z1219,Z2341,Z3749,(R Z6871 u4 4)⟩,⟨Z1501,(R u37 (R u21 Z2710 21) 37),(R Z4356 u22 22),Z7142⟩⟩⟩,⟨⟨⟨⟨Z175,(R Z7239 u10 10),Z175,Z175⟩,Z1538,Z2803,(R (R Z4792 u8 8) u72 72)⟩,⟨⟨Z669,Z7697,Z669,Z669⟩,Z1818,(R u57 (R u27 Z3015 27) 57),Z5812⟩,⟨(R u91 Z979 91),(R u121 Z2100 121),Z3390,(R Z6548 u34 34)⟩,⟨Z1356,(R u108 Z2472 108),Z3859,(R (R (R Z6941 u6 6) u47 47) u111 111)⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),(R Z7333 u34 34),(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,(R u27 Z1566 27),Z2862,(R (R Z4872 u8 8) u72 72)⟩,⟨⟨Z714,(R (R Z7782 u47 47) u111 111),Z714,Z714⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R u121 Z3143 121),(R Z6044 u6 6)⟩,⟨Z1135,(R (R Z2193 u44 44) u47 47),Z3550,(R (R Z6748 u4 4) u10 10)⟩,⟨(R u91 Z1390 91),(R u116 Z2579 116),(R (R Z3980 u8 8) u72 72),(R Z7007 u6 6)⟩⟩,⟨⟨⟨(R Z507 u66 66),(R Z7447 u34 34),(R Z507 u66 66),(R Z507 u66 66)⟩,(R Z1630 u64 64),(R u57 Z2915 57),(R Z5097 u22 22)⟩,⟨(R Z774 u111 111),(R u101 Z1933 101),(R u128 Z3198 128),Z6138⟩,⟨Z1183,(R (R u108 Z2275 108) u124 124),Z3670,(R (R Z6819 u4 4) u34 34)⟩,⟨(R u91 Z1426 91),(R u116 Z2676 116),(R (R Z4032 u8 8) u72 72),(R Z7108 u34 34)⟩⟩,⟨⟨⟨Z602,(R Z7644 u34 34),Z602,Z602⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2947 57),Z5192⟩,⟨Z826,(R u101 Z1996 101),(R u128 Z3305 128),(R (R Z6274 u47 47) u111 111)⟩,⟨Z1229,(R Z2351 u38 38),Z3763,(R (R (R Z6896 u6 6) u47 47) u111 111)⟩,⟨Z1512,(R u101 Z2734 101),Z4508,(R (R Z7165 u47 47) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7192 u10 10) u34 34),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1524 u22 22),Z2764,Z4688⟩,⟨⟨(R u108 Z609 108),Z7654,(R u108 Z609 108),(R u108 Z609 108)⟩,(R Z1763 u66 66),(R u57 Z2952 57),(R Z5445 u22 22)⟩,⟨(R (R Z878 u82 82) u85 85),(R (R Z2033 u8 8) u38 38),(R u128 (R Z3313 u124 124) 128),(R (R Z6330 u47 47) u111 111)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2374,Z3814,(R Z6917 u6 6)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R (R Z7255 u10 10) u34 34),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,Z1544,Z2824,(R (R (R Z4809 u8 8) u22 22) u72 72)⟩,⟨⟨Z681,(R (R (R Z7743 u34 34) u47 47) u111 111),Z681,Z681⟩,(R u108 Z1853 108),(R (R Z3076 u44 44) u52 52),(R Z5869 u124 124)⟩,⟨Z1021,(R (R Z2140 u10 10) u44 44),Z3446,Z6570⟩,⟨(R u91 Z1378 91),(R u128 Z2481 128),Z3864,(R Z6974 u6 6)⟩⟩,⟨⟨⟨(R Z350 u72 72),(R Z7359 u34 34),(R Z350 u72 72),(R Z350 u72 72)⟩,(R u91 Z1584 91),(R (R Z2881 u52 52) u64 64),(R (R Z4885 u8 8) u72 72)⟩,⟨⟨Z726,Z7794,Z726,Z726⟩,(R u101 Z1893 101),Z3166,(R Z6078 u6 6)⟩,⟨(R (R Z1144 u82 82) u85 85),(R u108 Z2251 108),Z3596,(R (R Z6761 u4 4) u10 10)⟩,⟨(R u27 Z1397 27),(R Z2616 u52 52),(R (R (R Z3992 u8 8) u22 22) u72 72),(R (R (R Z7028 u6 6) u47 47) u111 111)⟩⟩,⟨⟨⟨(R u27 Z531 27),Z7458,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u128 Z1641 128),(R u57 Z2929 57),Z5131⟩,⟨Z787,(R u101 Z1939 101),(R (R Z3236 u47 47) u64 64),(R Z6174 u10 10)⟩,⟨(R Z1197 u85 85),(R u101 Z2310 101),Z3708,(R (R (R (R Z6843 u4 4) u34 34) u47 47) u111 111)⟩,⟨Z1470,(R u116 Z2689 116),(R Z4254 u22 22),(R Z7131 u34 34)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z7199 u10 10),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1530,(R (R Z2778 u22 22) u38 38),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z7673 u47 47) u111 111),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R (R Z1787 u3 3) u33 33),(R u121 Z2980 121),(R Z5480 u22 22)⟩,⟨(R u27 Z945 27),(R Z2059 u72 72),Z3339,Z6472⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2379,Z3825,(R (R (R Z6927 u6 6) u47 47) u111 111)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R (R (R Z7267 u10 10) u47 47) u111 111),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,Z1549,Z2853,(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z705,(R Z7757 u34 34),Z705,Z705⟩,(R u108 Z1859 108),(R u57 Z3112 57),(R (R Z5962 u4 4) u10 10)⟩,⟨(R u116 Z1033 116),(R u108 Z2154 108),Z3512,(R (R Z6678 u47 47) u111 111)⟩,⟨(R u91 Z1382 91),Z2537,Z3875,(R (R (R Z6987 u6 6) u47 47) u111 111)⟩⟩,⟨⟨⟨Z455,(R (R Z7372 u47 47) u111 111),Z455,Z455⟩,(R u91 Z1591 91),(R u128 (R u116 Z2890 116) 128),(R (R Z4896 u8 8) u72 72)⟩,⟨⟨Z752,(R (R Z7834 u47 47) u111 111),Z752,Z752⟩,(R u101 Z1898 101),(R Z3181 u64 64),(R (R (R Z6084 u6 6) u47 47) u111 111)⟩,⟨Z1148,(R u108 Z2260 108),Z3619,(R Z6776 u4 4)⟩,⟨(R u27 Z1401 27),(R u116 Z2623 116),(R (R Z4008 u8 8) u72 72),(R (R Z7043 u10 10) u34 34)⟩⟩,⟨⟨⟨(R u91 Z554 91),(R (R Z7474 u47 47) u111 111),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u128 Z1650 128),(R u121 Z2934 121),(R Z5175 u124 124)⟩,⟨(R Z799 u8 8),(R u37 Z1959 37),(R u128 Z3292 128),(R Z6198 u10 10)⟩,⟨Z1206,(R Z2325 u111 111),Z3743,(R (R (R Z6851 u4 4) u47 47) u111 111)⟩,⟨Z1496,(R (R u116 Z2698 116) u124 124),(R Z4334 u22 22),Z7137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R Z7235 u10 10),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1535,Z2798,(R (R Z4772 u8 8) u72 72)⟩,⟨⟨Z665,(R Z7691 u34 34),Z665,Z665⟩,Z1814,(R u57 (R u27 Z3003 27) 57),Z5678⟩,⟨(R u91 Z970 91),(R u57 Z2067 57),Z3385,(R (R Z6514 u47 47) u111 111)⟩,⟨Z1352,Z2450,Z3841,(R Z6935 u6 6)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z7299,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u27 Z1559 27),Z2857,(R (R Z4861 u8 8) u72 72)⟩,⟨⟨Z710,Z7770,Z710,Z710⟩,(R u37 Z1879 37),(R u121 Z3137 121),(R (R (R Z6010 u4 4) u47 47) u111 111)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R u108 Z2158 108),Z3525,(R (R (R (R Z6726 u4 4) u6 6) u47 47) u111 111)⟩,⟨(R u91 Z1387 91),(R u116 Z2568 116),Z3882,(R Z7003 u6 6)⟩⟩,⟨⟨⟨Z501,Z7431,Z501,Z501⟩,Z1620,(R u128 (R u116 Z2896 116) 128),Z5081⟩,⟨Z771,(R u101 Z1903 101),(R u128 Z3195 128),Z6124⟩,⟨Z1158,(R (R u108 Z2272 108) u124 124),Z3661,(R Z6785 u4 4)⟩,⟨(R u91 Z1422 91),Z2639,(R (R Z4022 u8 8) u72 72),Z7059⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z7481 u47 47) u111 111),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2944 121),Z5188⟩,⟨Z819,(R u37 Z1971 37),(R u128 Z3299 128),(R Z6222 u10 10)⟩,⟨(R (R Z1224 u8 8) u22 22),Z2342,Z3756,(R (R (R Z6875 u4 4) u47 47) u111 111)⟩,⟨Z1504,(R u37 (R u21 Z2716 21) 37),(R (R Z4360 u22 22) u124 124),Z7143⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u72 72),(R (R (R Z7243 u10 10) u47 47) u111 111),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,Z1539,Z2806,(R (R (R Z4799 u8 8) u22 22) u72 72)⟩,⟨⟨Z670,Z7699,Z670,Z670⟩,(R u108 Z1846 108),(R u121 (R u91 Z3038 91) 121),Z5813⟩,⟨(R u91 Z980 91),(R u121 Z2102 121),Z3432,(R (R (R Z6550 u34 34) u47 47) u111 111)⟩,⟨(R Z1357 u82 82),(R u128 (R u108 Z2473 108) 128),Z3860,(R Z6943 u6 6)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z7338 u47 47) u111 111),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u27 Z1570 27),Z2863,(R (R Z4874 u8 8) u72 72)⟩,⟨⟨Z715,Z7784,Z715,Z715⟩,(R u101 Z1889 101),(R u121 Z3144 121),(R Z6054 u6 6)⟩,⟨Z1137,(R u108 Z2198 108),Z3551,(R (R Z6752 u4 4) u10 10)⟩,⟨(R u91 Z1391 91),(R u116 Z2581 116),(R (R Z3982 u8 8) u72 72),(R (R (R Z7011 u6 6) u47 47) u111 111)⟩⟩,⟨⟨⟨(R Z510 u66 66),(R (R (R Z7448 u34 34) u47 47) u111 111),(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1631 u64 64),(R u57 Z2917 57),(R (R Z5099 u22 22) u124 124)⟩,⟨(R Z775 u111 111),(R u101 Z1935 101),(R u128 Z3200 128),(R (R Z6150 u47 47) u111 111)⟩,⟨Z1184,Z2276,Z3689,(R (R (R Z6824 u4 4) u47 47) u111 111)⟩,⟨(R u91 Z1428 91),(R u116 Z2677 116),(R (R Z4036 u8 8) u72 72),Z7112⟩⟩,⟨⟨⟨Z603,(R Z7646 u34 34),Z603,Z603⟩,Z1759,(R u57 Z2948 57),(R Z5318 u22 22)⟩,⟨(R Z827 u72 72),(R u101 Z1997 101),(R u128 Z3306 128),Z6308⟩,⟨Z1232,(R Z2353 u38 38),Z3784,(R (R Z6901 u6 6) u10 10)⟩,⟨Z1513,(R u101 Z2738 101),Z4512,(R Z7176 u10 10)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14334 ok14334)
