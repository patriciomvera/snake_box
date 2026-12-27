import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s43905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162463) (lf 57349) (lf 57349)) (node (lf 18144022470681) (lf 125357412614216) (lf 18144022470681) (lf 18144022470681)) (node (lf 11585104751532957909018) (lf 8486457129393218813992) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134705543946405) (lf 6936768480020026228744) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9740061028098481635332) (lf 107214061830190) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 6641602578041397330052) (lf 1026907586123563038) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575611) (lf 1135023662652391508) (lf 12953575611) (lf 12953575611)) (node (lf 2007157) (lf 6936768483318561112078) (lf 2007157) (lf 2007157))) (node (node (lf 97317584773257) (lf 1080949679992307723) (lf 97317584773257) (lf 97317584773257)) (node (lf 12685025453) (lf 1135039057157390448) (lf 12685025453) (lf 12685025453)) (node (lf 1035945575865442498) (lf 1112503466565697548) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139654890127584) (lf 7674737350748855124028) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 120407194837147) (lf 963877534184423468) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466419) (lf 9298023790048298139676) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 882803945067020336) (lf 1761367) (lf 1761367)) (lf 3211569))) (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (node (lf 106113677910173) (lf 117660831383638) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860085) (lf 9297996777246626889772) (lf 68723570860085) (lf 68723570860085)) (node (lf 15436906664) (lf 7305550241306580729868) (lf 15436906664) (lf 15436906664))) (node (node (lf 756688309476966532) (lf 123158389719136) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15503581351) (lf 1026915282704957484) (lf 15503581351) (lf 15503581351)) (node (lf 11806208975238779568160) (lf 806222407751811080) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443416757) (lf 6493992588950267789338) (lf 16443416757) (lf 16443416757))) (node (node (lf 945853788618670227) (lf 954870333990141982) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11142112670088899641358) (lf 7895918118056491204636) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1679555) (lf 936826793187762190) (lf 1679555) (lf 1679555)) (lf 3260681)) (node (node (lf 1946378253) (lf 1008901980485607470) (lf 1946378253) (lf 1946378253)) (node (lf 846777897163571364) (lf 8486529180390187106332) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15034138776) (lf 1112503469786923068) (lf 15034138776) (lf 15034138776)) (lf 3440955))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 7084274890716363292816) (lf 1135033563021803622) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557187741) (lf 9297996778346138517550) (lf 106115557187741) (lf 106115557187741)) (node (lf 8523751471) (lf 6936714439023520940044) (lf 8523751471) (lf 8523751471))) (node (node (lf 918828892453732493) (lf 864774695634010123) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11342766217) (lf 102264245649466) (lf 11342766217) (lf 11342766217)) (node (lf 106115288670369) (lf 891787500996575240) (lf 106115288670369) (lf 106115288670369)) (node (lf 16980599019) (lf 6936714450018637217824) (lf 16980599019) (lf 16980599019))) (node (node (lf 84023517438318590189256710) (lf 810740295393411083) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416605737) (lf 6420241642551826022428) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 806234503990509600) (lf 1712209) (lf 1712209)) (lf 3195157)) (node (node (lf 846764701413228684) (lf 1135006070465789963) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1466535) (lf 810734799177547806) (lf 1466535) (lf 1466535)) (node (lf 8523538463) (lf 6051162634893771505672) (lf 8523538463) (lf 8523538463)) (lf 3293509))) (node (node (node (lf 2617368583) (lf 13087211531) (lf 2617368583) (lf 2617368583)) (node (lf 29140078370853) (lf 756690508969213980) (lf 29140078370853) (lf 29140078370853)) (node (lf 7084401006900703232156) (lf 9298194943326812946490) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 111830139851395718072385586) (lf 6493947546356924235790) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 79724190736521) (lf 878296495806578716) (lf 79724190736521) (lf 79724190736521)) (node (lf 128654538801314) (lf 1008922874427998292) (lf 128654538801314) (lf 128654538801314)) (node (lf 55530236715013) (lf 806234502648332300) (lf 55530236715013) (lf 55530236715013)) (node (lf 139105000128700) (lf 7305703376888051138596) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 3825410057) (lf 1080956277062172683) (lf 3825410057) (lf 3825410057)) (node (lf 106114751783057) (lf 8412499009715336232988) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839167571) (lf 936836691409895456) (lf 5839167571) (lf 5839167571)) (lf 3244321)) (node (node (lf 4228112411) (lf 963877535526600768) (lf 4228112411) (lf 4228112411)) (node (lf 8120705081) (lf 6862999535715749363752) (lf 8120705081) (lf 8120705081)) (node (lf 15504023779) (lf 6493947543058389352456) (lf 15504023779) (lf 15504023779)) (lf 3178833)))) (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 53328528793625) (lf 8053653571) (lf 53328528793625) (lf 53328528793625)) (node (lf 16845873339) (lf 9298167911833444024360) (lf 16845873339) (lf 16845873339)) (node (lf 6912794663) (lf 7231970428395444469768) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205152083657170950) (lf 105562780491840) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8412526040113556504708) (lf 810740301567524904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819325103) (lf 9372026976508780085344) (lf 12819325103) (lf 12819325103)) (node (lf 8121131061) (lf 7231970431693979353102) (lf 8121131061) (lf 8121131061))) (node (node (lf 6493974569610265067656) (lf 1134992876326060043) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12684992653) (lf 6346382606463792283672) (lf 12684992653) (lf 12684992653)) (node (lf 8486466157489704943750) (lf 720654013691068430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139654084690112)) (node (node (lf 981871590655615122) (lf 1080958476085461003) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 417811) (lf 1134992876326420508) (lf 417811) (lf 417811)) (node (lf 12618104419007622332438) (lf 936845484885434416) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3375413))) (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (node (lf 123705863954585) (lf 1080987063388209163) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738221977645) (lf 94566053642284) (lf 35738221977645) (lf 35738221977645)) (node (lf 2056427) (lf 6493947545257412608012) (lf 2056427) (lf 2056427))) (node (node (lf 122891) (lf 131951059927107) (lf 122891) (lf 122891)) (node (lf 22542605918217) (lf 864786795630952494) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691421873) (lf 720650715156185096) (lf 106115691421873) (lf 106115691421873)) (node (lf 974935) (lf 7674584209669826576410) (lf 974935) (lf 974935))) (node (node (lf 5704687641) (lf 1026927928028200990) (lf 5704687641) (lf 5704687641)) (node (lf 97318524477583) (lf 9297870667660967264284) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794255) (lf 806232304564568090) (lf 1794255) (lf 1794255)) (lf 3195149)) (node (node (lf 270365) (lf 107214061633582) (lf 270365) (lf 270365)) (node (lf 1098981675319574692) (lf 9298194926834138529820) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8389402709) (lf 1112497972765573188) (lf 8389402709) (lf 8389402709)) (lf 3309885))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671624741008) (lf 1135039060579942512) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139100906021037) (lf 8265006135112823734324) (lf 139100906021037) (lf 139100906021037)) (node (lf 201219084517422) (lf 6936768482219049484300) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 1215997189164187654) (lf 954870333587488792) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 101716168319113) (lf 105562780532800) (lf 101716168319113) (lf 101716168319113)) (node (lf 7121298999747529801888) (lf 936823497270362120) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17114816731) (lf 6936768493214165762080) (lf 17114816731) (lf 17114816731))) (node (node (lf 14429659287) (lf 837761894164414504) (lf 14429659287) (lf 14429659287)) (node (lf 91882494649641645491191848) (lf 774704902646890524) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 184725470322760) (lf 846775146974248992) (lf 184725470322760) (lf 184725470322760)) (lf 3326229)) (node (node (lf 103364831715468) (lf 878307492936286266) (lf 103364831715468) (lf 103364831715468)) (node (lf 2023615) (lf 9298113863140357341214) (lf 2023615) (lf 2023615)) (node (lf 192422991282206) (lf 7305541231908302716936) (lf 192422991282206) (lf 192422991282206)) (lf 3227975))) (node (node (node (lf 10134560903) (lf 107212585435160) (lf 10134560903) (lf 10134560903)) (node (lf 88253503491431971867082756) (lf 85771571232796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298023808193998979228) (lf 1080969471201968192) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2007251) (lf 7674539167076483022862) (lf 2007251) (lf 2007251))) (node (node (lf 88520417992841) (lf 837755297094647836) (lf 88520417992841) (lf 88520417992841)) (node (lf 1417261) (lf 1144031962760986710) (lf 1417261) (lf 1417261)) (node (lf 11953940565910645915652) (lf 846775145632071692) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17114816703) (lf 7674692301558441803812) (lf 17114816703) (lf 17114816703))) (node (node (lf 10268893321) (lf 92367030345768) (lf 10268893321) (lf 10268893321)) (node (lf 132503030833321) (lf 810733699665920028) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698602707) (lf 846775147242684452) (lf 14698602707) (lf 14698602707)) (lf 3391779)) (node (node (lf 105014166282395) (lf 1035935129564659776) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526453) (lf 9297969753449839362088) (lf 12953526453) (lf 12953526453)) (node (lf 6778806341) (lf 7674539163777948139528) (lf 6778806341) (lf 6778806341)) (lf 3293521)))) (node (node (node (node (lf 548871) (lf 3391845) (lf 548871) (lf 548871)) (node (lf 53330676293657) (lf 1008922877850550356) (lf 53330676293657) (lf 53330676293657)) (node (lf 9224227824150620029082) (lf 6862999537914772619308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108012517094375590) (lf 7674728314962298044424) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 92919001325703) (lf 13087408200) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154452519) (lf 1026913083681701928) (lf 3154452519) (lf 3154452519)) (node (lf 17114325167) (lf 1135039055815180400) (lf 17114325167) (lf 17114325167)) (node (lf 7852564565) (lf 7674728318260832927758) (lf 7852564565) (lf 7852564565))) (node (node (lf 7674638256168252850312) (lf 1144021518205829148) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103915460010125) (lf 6346436649659320827928) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120437257) (lf 806241099852414990) (lf 44535120437257) (lf 44535120437257)) (lf 3227907)) (node (node (lf 1286173) (lf 1135001672419401772) (lf 1286173) (lf 1286173)) (node (lf 1466515) (lf 8265105201110486532124) (lf 1466515) (lf 1466515)) (node (lf 15101255893) (lf 882808893070671932) (lf 15101255893) (lf 15101255893)) (lf 3506485))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 106113677893785) (lf 123158389522528) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311901) (lf 9371900847131911159852) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389435437) (lf 7674539165976971395084) (lf 8389435437) (lf 8389435437))) (node (node (lf 1206988890263601156) (lf 138548129792067) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 89462576903014139050622984) (lf 98965710766132) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12953575601) (lf 738665113665699848) (lf 12953575601) (lf 12953575601)) (node (lf 206716307161204) (lf 7674638252865355120666) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10182981059645553180690) (lf 107212987891742) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 855780697969049742) (lf 6862945485923151052828) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925339) (lf 846775146571595802) (lf 1925339) (lf 1925339)) (lf 3326221)) (node (node (lf 4093878285) (lf 107214463893556) (lf 4093878285) (lf 4093878285)) (node (lf 516119) (lf 1134992876326813724) (lf 516119) (lf 516119)) (node (lf 191323345518676) (lf 1112503470323793988) (lf 191323345518676) (lf 191323345518676)) (lf 3408193))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 11208532131) (lf 810731505474502680) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472885) (lf 8855446060660679245876) (lf 139101174472885) (lf 139101174472885)) (node (lf 925777) (lf 7231970430594467725324) (lf 925777) (lf 925777))) (node (node (lf 96216999387271) (lf 107212585238552) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416589993) (lf 1080969473349779520) (lf 12416589993) (lf 12416589993)) (node (lf 680003) (lf 639588120886624268) (lf 680003) (lf 680003)) (node (lf 9372081034554964132026) (lf 7231970441589584003104) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14429708439) (lf 878307491728326696) (lf 14429708439) (lf 14429708439)) (node (lf 11216124835161333661736) (lf 8486276978811053899804) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132505178579089) (lf 882793495881351200) (lf 132505178579089) (lf 132505178579089)) (lf 3162395)) (node (node (lf 2214846491) (lf 1026927929907249210) (lf 2214846491) (lf 2214846491)) (node (lf 9076653869361316282518) (lf 9372080983420424912926) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510223393) (lf 6051171642093026263048) (lf 6510223393) (lf 6510223393)) (lf 3457353))) (node (node (node (lf 11208351879) (lf 86871082819614) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414894044227608580) (lf 1080949682140479516) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362592287) (lf 1135030259721961544) (lf 4362592287) (lf 4362592287)) (node (lf 2023603) (lf 7231844330904412749838) (lf 2023603) (lf 2023603))) (node (node (lf 114909770817679) (lf 878307490923020316) (lf 114909770817679) (lf 114909770817679)) (node (lf 33538393350157) (lf 1135030261064368224) (lf 33538393350157) (lf 33538393350157)) (node (lf 1026932878448541828) (lf 1112496869495832588) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17114833089) (lf 7231970450385677025328) (lf 17114833089) (lf 17114833089))) (node (node (lf 12416393353) (lf 878297596391964716) (lf 12416393353) (lf 12416393353)) (node (lf 132503030800529) (lf 9297969746852769595420) (lf 132503030800529) (lf 132503030800529)) (node (lf 696403) (lf 1112496871106445348) (lf 696403) (lf 696403)) (lf 3309861)) (node (node (lf 105014032031887) (lf 107215269593152) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526425) (lf 837761897721184296) (lf 12953526425) (lf 12953526425)) (node (lf 6778560549) (lf 7231844327605877866504) (lf 6778560549) (lf 6778560549)) (lf 3227987)))) (node (node (node (node (lf 548883) (lf 3408231) (lf 548883) (lf 548883)) (node (lf 10625756967207516225560) (lf 1135023667417153620) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738222026781) (lf 8855247897879028072492) (lf 35738222026781) (lf 35738222026781)) (node (lf 16175112361) (lf 6051171644292049518604) (lf 16175112361) (lf 16175112361))) (node (node (lf 92919001391241) (lf 117657408552971) (lf 92919001391241) (lf 92919001391241)) (node (lf 15503532199) (lf 864785696119324716) (lf 15503532199) (lf 15503532199)) (node (lf 35738222010417) (lf 630578718045208584) (lf 35738222010417) (lf 35738222010417)) (node (lf 16980549845) (lf 6936696432321592819738) (lf 16980549845) (lf 16980549845))) (node (node (lf 221203) (lf 878300893987373086) (lf 221203) (lf 221203)) (node (lf 4228259887) (lf 1026904285978066968) (lf 4228259887) (lf 4228259887)) (node (lf 1477224663142154248) (lf 882803942785318926) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 3383707)) (node (node (lf 2214830107) (lf 878304193596047406) (lf 2214830107) (lf 2214830107)) (node (lf 93091568025198314593337380) (lf 8855446047466539712540) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15034138836) (lf 1112497972228702268) (lf 15034138836) (lf 15034138836)) (lf 3473719))) (node (node (node (lf 73733) (lf 3359091) (lf 73733) (lf 73733)) (node (lf 106113677861009) (lf 125357412778084) (lf 106113677861009) (lf 106113677861009)) (node (lf 95509714816837451367415836) (lf 9372080991117006307372) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 200119438573612) (lf 7231844329804901122060) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 95118293049477) (lf 878287699444989976) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318121824421) (lf 1080962876280012852) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953559225) (lf 882780298319126536) (lf 12953559225) (lf 12953559225)) (node (lf 8523849851) (lf 7305793443383040573466) (lf 8523849851) (lf 8523849851))) (node (node (lf 1237015) (lf 774711497837576203) (lf 1237015) (lf 1237015)) (node (lf 62125695688749) (lf 8412471988117571960860) (lf 62125695688749) (lf 62125695688749)) (node (lf 13758931085) (lf 936847139119169562) (lf 13758931085) (lf 13758931085)) (lf 3260687)) (node (node (lf 88521223397517) (lf 1035935128759353396) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515687) (lf 8412471989217083588638) (lf 1515687) (lf 1515687)) (node (lf 1567320846488993820) (lf 1112503470458011718) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 3178821))) (node (node (node (lf 1105927) (lf 107214866432011) (lf 1105927) (lf 1105927)) (node (lf 1859747) (lf 1080947483117223960) (lf 1859747) (lf 1859747)) (node (lf 103915996946589) (lf 8855392020763685584954) (lf 103915996946589) (lf 103915996946589)) (node (lf 1974481) (lf 7674728317161321299980) (lf 1974481) (lf 1974481))) (node (node (lf 927828394321764486) (lf 878288799225069596) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12550791341) (lf 123154966773832) (lf 12550791341) (lf 12550791341)) (node (lf 1728707) (lf 720652909616037900) (lf 1728707) (lf 1728707)) (node (lf 1024117) (lf 7674728328156437577760) (lf 1024117) (lf 1024117))) (node (node (lf 2214797335) (lf 963877533915988008) (lf 2214797335) (lf 2214797335)) (node (lf 132503030849709) (lf 9371720694350722990108) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080978823360118928) (lf 891800695136108576) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3293467)) (node (node (lf 4228128799) (lf 1135014320964337722) (lf 4228128799) (lf 4228128799)) (node (lf 3825639449) (lf 8264916056523206393896) (lf 3825639449) (lf 3825639449)) (node (lf 1843361) (lf 7305550239107557474312) (lf 1843361) (lf 1843361)) (lf 3244363))) (node (node (node (lf 7305658333200028598407) (lf 107213659177000) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125905692598437) (lf 774706006990356510) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341883) (lf 9298194957620464107604) (lf 8523341883) (lf 8523341883)) (node (lf 1859795) (lf 6936714440123032567822) (lf 1859795) (lf 1859795))) (node (node (lf 114908697043081) (lf 1008892084880957468) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094009381) (lf 1135032460087623780) (lf 4094009381) (lf 4094009381)) (node (lf 56630687899719) (lf 1112497969007476748) (lf 56630687899719) (lf 56630687899719)) (node (lf 16980517089) (lf 7674728336952530599984) (lf 16980517089) (lf 16980517089))) (node (node (lf 10404098780955983101962) (lf 864785690951942188) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8855234388183685070992) (lf 8412553052910864777244) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7852433477) (lf 936847139790258212) (lf 7852433477) (lf 7852433477)) (lf 3424553)) (node (node (lf 855771900802187406) (lf 117660831105096) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 11584834534455804051482) (lf 864783495485456424) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 125909316706469) (lf 6936714436824497684488) (lf 125909316706469) (lf 125909316706469)) (lf 3244381))))) (node (node (node (node (node (lf 90117) (lf 3211615) (lf 90117) (lf 90117)) (node (lf 35736342749213) (lf 126456924258376) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819341499) (lf 9298113868637915480104) (lf 12819341499) (lf 12819341499)) (node (lf 1099004218327990436) (lf 7231916385199915925512) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9740205143286557491204) (lf 107214464483380) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8412526040113757855906) (lf 1144001176435408926) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575599) (lf 9372081013107238862932) (lf 12953575599) (lf 12953575599)) (node (lf 8389599349) (lf 7231916388498450808846) (lf 8389599349) (lf 8389599349))) (node (node (lf 114909770817673) (lf 1080971123422527516) (lf 114909770817673) (lf 114909770817673)) (node (lf 11879686285) (lf 1144046256412147824) (lf 11879686285) (lf 11879686285)) (node (lf 963883583311200390) (lf 806229005224329230) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139654890127552) (lf 7674737355146901635140) (lf 139654890127552) (lf 139654890127552))) (node (node (lf 102814874558611) (lf 1008900880973979692) (lf 102814874558611) (lf 102814874558611)) (node (lf 434227) (lf 954848888547246108) (lf 434227) (lf 434227)) (node (lf 5839151175) (lf 1112496871911751728) (lf 5839151175) (lf 5839151175)) (lf 3244337))) (node (node (node (lf 1335429) (lf 3244397) (lf 1335429) (lf 1335429)) (node (lf 123705863954589) (lf 1135024766928781398) (lf 123705863954589) (lf 123705863954589)) (node (lf 33539064438813) (lf 8855301941074556616748) (lf 33539064438813) (lf 33539064438813)) (node (lf 16108011688) (lf 7674485122781442850828) (lf 16108011688) (lf 16108011688))) (node (node (lf 756688309946753158) (lf 125357412974692) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 15503515783) (lf 1080958478233501740) (lf 15503515783) (lf 15503515783)) (node (lf 11806208975238779502624) (lf 806229004821676040) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 991351) (lf 6936714446720102334490) (lf 991351) (lf 991351))) (node (node (lf 5704458259) (lf 1008893184392282123) (lf 5704458259) (lf 5704458259)) (node (lf 11879702695) (lf 8264852999531353325596) (lf 11879702695) (lf 11879702695)) (node (lf 1794253) (lf 936847138313863182) (lf 1794253) (lf 1794253)) (lf 3293449)) (node (node (lf 4093878299) (lf 1008913530592428078) (lf 4093878299) (lf 4093878299)) (node (lf 9002857885867424759972) (lf 8855464061865049227292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034122392) (lf 891820483057057843) (lf 15034122392) (lf 15034122392)) (lf 3522875))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 8264866511433774596240) (lf 131949449314315) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103916399665325) (lf 9298194936729743179822) (lf 103916399665325) (lf 103916399665325)) (node (lf 8523669551) (lf 7231862344203410636812) (lf 8523669551) (lf 8523669551))) (node (node (lf 918828892453707908) (lf 864774695835664408) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716705222821) (lf 1008908580776837178) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953526449) (lf 1112497968739041288) (lf 12953526449) (lf 12953526449)) (node (lf 16980599003) (lf 7231862355198526914592) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893331) (lf 810740296400142376) (lf 10268893331) (lf 10268893331)) (node (lf 62125695672361) (lf 6641602571436743295004) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192777) (lf 738678307805233184) (lf 62128917192777) (lf 62128917192777)) (lf 3227925)) (node (node (lf 87971467575436) (lf 1135006070465912884) (lf 87971467575436) (lf 87971467575436)) (node (lf 1466519) (lf 8412526032412612132894) (lf 1466519) (lf 1466519)) (node (lf 192422991364182) (lf 6493884492663606050824) (lf 192422991364182) (lf 192422991364182)) (lf 3342661))) (node (node (node (lf 4764852231) (lf 138551552344075) (lf 4764852231) (lf 4764852231)) (node (lf 55528357437477) (lf 774704907478728732) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401697964) (lf 9298239979323086733370) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 2023669) (lf 6936669404126758780942) (lf 2023669) (lf 2023669))) (node (node (lf 88520417992845) (lf 783712101566103580) (lf 88520417992845) (lf 88520417992845)) (node (lf 128655344124076) (lf 1135023663994601556) (lf 128655344124076) (lf 128655344124076)) (node (lf 11953940565910847266882) (lf 1112479277309526028) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 2089087) (lf 7674638258362913259556) (lf 2089087) (lf 2089087))) (node (node (lf 10330428900450345598984) (lf 1080956277062393896) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132503030849681) (lf 9297942725255005323292) (lf 132503030849681) (lf 132503030849681)) (node (lf 12470386349580669698066) (lf 1112503467907874848) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 3277089)) (node (node (lf 2080563215) (lf 1008911876090232843) (lf 2080563215) (lf 2080563215)) (node (lf 3825541145) (lf 7084360464600666636328) (lf 3825541145) (lf 3825541145)) (node (lf 15504007331) (lf 6936669400828223897608) (lf 15504007331) (lf 15504007331)) (lf 3211601)))) (node (node (node (node (lf 90119) (lf 3342687) (lf 90119) (lf 90119)) (node (lf 53330676293663) (lf 13087211592) (lf 53330676293663) (lf 53330676293663)) (node (lf 138001394393243) (lf 9298194933431208296488) (lf 138001394393243) (lf 138001394393243)) (node (lf 13208400238163494748198) (lf 7305757404690416893960) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9740205152083657170948) (lf 107215269789760) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8412526040113757855876) (lf 837761899331797032) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325087) (lf 9298240002412830916708) (lf 12819325087) (lf 12819325087)) (node (lf 8389566565) (lf 7305757407988951777294) (lf 8389566565) (lf 8389566565))) (node (node (lf 7674566190327676371080) (lf 1134992876326379548) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 103915728511141) (lf 702645109585575960) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453701) (lf 1112477078420455438) (lf 44535120453701) (lf 44535120453701)) (lf 138554573062336)) (node (node (lf 981886983952629915) (lf 1080958476085649452) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1482931) (lf 8265096193911231774748) (lf 1482931) (lf 1482931)) (node (lf 14430134471) (lf 936847140595564592) (lf 14430134471) (lf 14430134471)) (lf 3391797))) (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 106113677910161) (lf 1080987063388209219) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738221977629) (lf 8486457131592242069548) (lf 35738221977629) (lf 35738221977629)) (node (lf 8389533797) (lf 6936669403027247153164) (lf 8389533797) (lf 8389533797))) (node (node (lf 221195) (lf 131954482741360) (lf 221195) (lf 221195)) (node (lf 26940786663433) (lf 95667175882798) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691421857) (lf 1112477078017802248) (lf 106115691421857) (lf 106115691421857)) (node (lf 2089207) (lf 6936768489915630878746) (lf 2089207) (lf 2089207))) (node (node (lf 5704687645) (lf 1035935127282958366) (lf 5704687645) (lf 5704687645)) (node (lf 105015240155279) (lf 9371657643955939688476) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925327) (lf 1112477079225761818) (lf 1925327) (lf 1925327)) (lf 3244301)) (node (node (lf 33537319477261) (lf 1135014320159031342) (lf 33537319477261) (lf 33537319477261)) (node (lf 516153) (lf 1080949680529866780) (lf 516153) (lf 516153)) (node (lf 6510256157) (lf 936856480001851443) (lf 6510256157) (lf 6510256157)) (lf 3326269))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671490523280) (lf 138551552344184) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139100906021021) (lf 8412580087702768582708) (lf 139100906021021) (lf 139100906021021)) (node (lf 1648386740367179822) (lf 7231916387398939181068) (lf 1648386740367179822) (lf 1648386740367179822))) (node (node (lf 1215997190170861578) (lf 1008913529116033048) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 12416524453) (lf 1008911879311720512) (lf 12416524453) (lf 12416524453)) (node (lf 1597507) (lf 1112503466297262088) (lf 1597507) (lf 1597507)) (node (lf 17114816699) (lf 7231916398394055458848) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671546515) (lf 878304193193394216) (lf 10671546515) (lf 10671546515)) (node (lf 11216124826914795126824) (lf 7822194192156302082076) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 184725470445649) (lf 1112492472791433248) (lf 184725470445649) (lf 184725470445649)) (lf 3227927)) (node (node (lf 1302559) (lf 107214866546746) (lf 1302559) (lf 1302559)) (node (lf 1368215) (lf 8855446048566051340318) (lf 1368215) (lf 1368215)) (node (lf 1843297) (lf 7674476113383164837896) (lf 1843297) (lf 1843297)) (lf 3375433))) (node (node (node (lf 11208302727) (lf 85771570872331) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414894044227608610) (lf 954848892573876252) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564735) (lf 1008922871206674504) (lf 1564735) (lf 1564735)) (node (lf 2007219) (lf 6051252710184853962766) (lf 2007219) (lf 2007219))) (node (node (lf 97316511015049) (lf 878304192388087836) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538393350181) (lf 1035951069262037088) (lf 33538393350181) (lf 33538393350181)) (node (lf 125908377182341) (lf 882782497342382092) (lf 125908377182341) (lf 125908377182341)) (node (lf 140204511772862) (lf 7305793448880598712356) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 101715631349897) (lf 107213658980392) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751766673) (lf 8264952078723155656732) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 882795691481915428) (lf 14430134419) (lf 14430134419)) (lf 3195173)) (node (node (lf 88521357582479) (lf 1080969471201927232) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622761) (lf 9371756729744811786280) (lf 12416622761) (lf 12416622761)) (node (lf 6778806309) (lf 6051252706886319079432) (lf 6778806309) (lf 6778806309)) (lf 3342673)))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 10625612834976808796184) (lf 1026937276360065108) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1548349) (lf 7084360466799689891884) (lf 1548349) (lf 1548349)) (node (lf 16175128805) (lf 7674737322161552801800) (lf 16175128805) (lf 16175128805))) (node (node (lf 84122371432581) (lf 116557896908811) (lf 84122371432581) (lf 84122371432581)) (node (lf 6912548903) (lf 92368641392680) (lf 6912548903) (lf 6912548903)) (node (lf 17114325151) (lf 9372081028500401651824) (lf 17114325151) (lf 17114325151)) (node (lf 7852564533) (lf 7674737325460087685134) (lf 7852564533) (lf 7852564533))) (node (node (lf 7674638256168252833928) (lf 878294296917508126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 846773498580074636) (lf 8412471985918548705304) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1477224663142154308) (lf 1112485874513608718) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3252619)) (node (node (lf 2214830107) (lf 1135014320024813612) (lf 2214830107) (lf 2214830107)) (node (lf 1482805) (lf 9371909845535072895004) (lf 1482805) (lf 1482805)) (node (lf 14430150809) (lf 891816085010481203) (lf 14430150809) (lf 14430150809)) (lf 3359031))) (node (node (node (lf 873787397950718084) (lf 3309935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677893777) (lf 1135030264486920288) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723570810925) (lf 8855446056262632734764) (lf 68723570810925) (lf 68723570810925)) (node (lf 200119438671972) (lf 6051252709085342334988) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 1206988891270258698) (lf 138551552508028) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 10920724719606218145828) (lf 954862086713409588) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12953575585) (lf 806241099449761800) (lf 12953575585) (lf 12953575585)) (node (lf 1693419988264583224) (lf 7231970438291049119770) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10182981059645284696068) (lf 1134993975838007326) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1450033) (lf 7084306414808068325404) (lf 1450033) (lf 1450033)) (node (lf 1053962173398220994) (lf 882803943590625306) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 3162383)) (node (node (lf 237581) (lf 954870335466537012) (lf 237581) (lf 237581)) (node (lf 93696104730989123072213014) (lf 9372080982320913285148) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 191321466372124) (lf 936857579513495603) (lf 191321466372124) (lf 191321466372124)) (lf 3440961))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 1351843) (lf 837753103238774808) (lf 1351843) (lf 1351843)) (node (lf 106115557073053) (lf 8855464075059188760628) (lf 106115557073053) (lf 106115557073053)) (node (lf 925745) (lf 7305757406889440149516) (lf 925745) (lf 925745))) (node (node (lf 96217938927759) (lf 1135014318682636312) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879653513) (lf 1135012668878323776) (lf 11879653513) (lf 11879653513)) (node (lf 811075) (lf 1112467182681440268) (lf 811075) (lf 811075)) (node (lf 2072701) (lf 7305757417884556427296) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 107213658587176) (lf 14429642887) (lf 14429642887)) (node (lf 97318524526761) (lf 8855211860285916020764) (lf 97318524526761) (lf 97318524526761)) (node (lf 132506252353681) (lf 1112496870838009888) (lf 132506252353681) (lf 132506252353681)) (lf 3195163)) (node (node (lf 18144022421519) (lf 1080971125435793466) (lf 18144022421519) (lf 18144022421519)) (node (lf 1515577) (lf 6420241649148895789096) (lf 1515577) (lf 1515577)) (node (lf 6510223393) (lf 6493893499862860808200) (lf 6510223393) (lf 6510223393)) (lf 3490121))) (node (node (node (lf 13355835527) (lf 107212988088350) (lf 13355835527) (lf 13355835527)) (node (lf 99517413499043) (lf 85771571626012) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523358271) (lf 131949449314376) (lf 8523358271) (lf 8523358271)) (node (lf 2056419) (lf 7305631307199385174030) (lf 2056419) (lf 2056419))) (node (node (lf 114910844559503) (lf 107212853280796) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094042157) (lf 1144037460319125600) (lf 4094042157) (lf 4094042157)) (node (lf 1026937276495052932) (lf 891789696731340812) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114734817) (lf 7305757426680649449520) (lf 17114734817) (lf 17114734817))) (node (node (lf 828750302635278472) (lf 810742495423397932) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132504104607889) (lf 9371756723147742019612) (lf 132504104607889) (lf 132504104607889)) (node (lf 5704933445) (lf 891811143516471332) (lf 5704933445) (lf 5704933445)) (lf 3326245)) (node (node (lf 7010483411371519295630) (lf 1135014321366990912) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12416524441) (lf 9297996775047603634216) (lf 12416524441) (lf 12416524441)) (node (lf 13134604253569890156580) (lf 7305631303900850290696) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539287)))) (node (node (node (node (lf 548899) (lf 3424615) (lf 548899) (lf 548899)) (node (lf 10625756967207516209176) (lf 1144030866671910996) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311931) (lf 810742498980167724) (lf 68723839311931) (lf 68723839311931)) (node (lf 16108011748) (lf 6493893502061884063756) (lf 16108011748) (lf 16108011748))) (node (node (lf 6198790635083801870468) (lf 117660831580246) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745419427) (lf 94567664255020) (lf 11745419427) (lf 11745419427)) (node (lf 35738221944865) (lf 806221308240166920) (lf 35738221944865) (lf 35738221944865)) (node (lf 16980549813) (lf 7231844337501482516506) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570224147) (lf 878304192522305566) (lf 5570224147) (lf 5570224147)) (node (lf 3288719375) (lf 1080947481506611224) (lf 3288719375) (lf 3288719375)) (node (lf 1477224663142137864) (lf 882783600276701198) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3178761)) (node (node (lf 1946378253) (lf 878307492130979886) (lf 1946378253) (lf 1946378253)) (node (lf 103916265447589) (lf 1008892086491807772) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159665344664) (lf 936852081955274803) (lf 123159665344664) (lf 123159665344664)) (lf 3522871))) (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (node (lf 123705863905425) (lf 1135032463510175844) (lf 123705863905425) (lf 123705863905425)) (node (lf 95509714830349899516968988) (lf 7084360467899201519662) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1639378441600794668) (lf 7305631306099873546252) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 774704907479523460) (lf 878288798956634136) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11342766245) (lf 98965711159348) (lf 11342766245) (lf 11342766245)) (node (lf 106115557105825) (lf 882803942382665736) (lf 106115557105825) (lf 106115557105825)) (node (lf 8389615675) (lf 7674728324857902694426) (lf 8389615675) (lf 8389615675))) (node (node (lf 2080579607) (lf 774711499381112872) (lf 2080579607) (lf 2080579607)) (node (lf 35737416622121) (lf 8855193845887406506012) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027448519) (lf 936833392875012122) (lf 14027448519) (lf 14027448519)) (lf 3293455)) (node (node (lf 103914654638235) (lf 1080962874132037643) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515671) (lf 9297915704756752678942) (lf 1515671) (lf 1515671)) (node (lf 8523620439) (lf 5239505895649074839560) (lf 8523620439) (lf 8523620439)) (lf 3195205))) (node (node (node (lf 1006706695) (lf 107215269134347) (lf 1006706695) (lf 1006706695)) (node (lf 1351717) (lf 83572548370456) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 9298113878533520130106) (lf 139100905971885) (lf 139100905971885)) (node (lf 1974449) (lf 7674737324360576057356) (lf 1974449) (lf 1974449))) (node (node (lf 927837190414786694) (lf 756690503801831452) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 15772016813) (lf 125353990062152) (lf 15772016813) (lf 15772016813)) (node (lf 1859779) (lf 806232303625043980) (lf 1859779) (lf 1859779)) (node (lf 1024061) (lf 7674737335355692335136) (lf 1024061) (lf 1024061))) (node (node (lf 1677910025) (lf 1008898681950724136) (lf 1677910025) (lf 1677910025)) (node (lf 106114751783081) (lf 6641611578635998052380) (lf 106114751783081) (lf 106114751783081)) (node (lf 8855446076609906966672) (lf 1112497970349654048) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3326235)) (node (node (lf 17044242358287) (lf 1144021520219095098) (lf 17044242358287) (lf 17044242358287)) (node (lf 8120639541) (lf 8855211866882985787432) (lf 8120639541) (lf 8120639541)) (node (lf 15101206689) (lf 7674485120582419595272) (lf 15101206689) (lf 15101206689)) (lf 3260747))) (node (node (node (lf 1122313) (lf 94567664214060) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 810734804009386014) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228243487) (lf 1080980466855444564) (lf 4228243487) (lf 4228243487)) (node (lf 1859763) (lf 7231862345302922264590) (lf 1859763) (lf 1859763))) (node (node (lf 97317584773261) (lf 1008913529384468508) (lf 97317584773261) (lf 97317584773261)) (node (lf 3020201997) (lf 1080990364070707302) (lf 3020201997) (lf 3020201997)) (node (lf 12027664485213765386246) (lf 936825693676134412) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16980517057) (lf 7674737344151785357360) (lf 16980517057) (lf 16980517057))) (node (node (lf 10404224882845128286218) (lf 878307491996762156) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8855301943827497320592) (lf 8855274910680699322396) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916741) (lf 936838890433151012) (lf 14295916741) (lf 14295916741)) (lf 3457321)) (node (node (lf 855771900802154638) (lf 123151745351691) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11585104751533025091634) (lf 9298023796645367906344) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16443547845) (lf 7231862342004387381256) (lf 16443547845) (lf 16443547845)) (lf 3277149))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (node (lf 53328528793629) (lf 131948912115723) (lf 53328528793629) (lf 53328528793629)) (node (lf 105016045559963) (lf 9371900844932887904296) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892455) (lf 7305703361494888349704) (lf 1892455) (lf 1892455))) (node (node (lf 9740205152082650513412) (lf 102264245534731) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8412490009117514285188) (lf 774711504548495400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 8855464099248444571744) (lf 12953575583) (lf 12953575583)) (node (lf 8121131109) (lf 7305703364793423233038) (lf 8121131109) (lf 8121131109))) (node (node (lf 114910844559497) (lf 85769960579100) (lf 114910844559497) (lf 114910844559497)) (node (lf 12684992677) (lf 138548129792120) (lf 12684992677) (lf 12684992677)) (node (lf 1035941177349128326) (lf 720654009127665678) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 139654889996480)) (node (node (lf 102815008776339) (lf 1008913530458210348) (lf 102815008776339) (lf 102815008776339)) (node (lf 483379) (lf 1008892084880998428) (lf 483379) (lf 483379)) (node (lf 47834326425623) (lf 891811144321777712) (lf 47834326425623) (lf 47834326425623)) (lf 3309873))) (node (node (node (lf 1597573) (lf 3260781) (lf 1597573) (lf 1597573)) (node (lf 88521357598865) (lf 1026943873429831776) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723570860077) (lf 9298023798844391161900) (lf 68723570860077) (lf 68723570860077)) (node (lf 16107995304) (lf 5903651734897633214476) (lf 16107995304) (lf 16107995304))) (node (node (lf 756688309946753156) (lf 126456924602470) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8486285992611741450374) (lf 94567664648236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806208975238511067168) (lf 720650710592782344) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1040503) (lf 7231862351899992031258) (lf 1040503) (lf 1040503))) (node (node (lf 3557007385) (lf 1008893184392585246) (lf 3557007385) (lf 3557007385)) (node (lf 12819243183) (lf 8412426952121298173980) (lf 12819243183) (lf 12819243183)) (node (lf 1925325) (lf 936826795805245454) (lf 1925325) (lf 1925325)) (lf 3326217)) (node (node (lf 2214830093) (lf 1035935128356700206) (lf 2214830093) (lf 2214830093)) (node (lf 1098981675520925874) (lf 9298185919634883772444) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14698569883) (lf 891820490371940420) (lf 14698569883) (lf 14698569883)) (lf 3178813))) (node (node (node (lf 303109) (lf 3408249) (lf 303109) (lf 303109)) (node (lf 8265006124671624773784) (lf 131949449314371) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 103916399665309) (lf 1135002771931463726) (lf 103916399665309) (lf 103916399665309)) (node (lf 201219084517478) (lf 7305649320498383061004) (lf 201219084517478) (lf 201219084517478))) (node (node (lf 1171471) (lf 878307490654584856) (lf 1171471) (lf 1171471)) (node (lf 97318121808009) (lf 1080966174814896186) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953526433) (lf 936823494652878856) (lf 12953526433) (lf 12953526433)) (node (lf 16980598971) (lf 7305649331493499338784) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671562903) (lf 878300894658461736) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446957) (lf 6862963500321660567580) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271053890756680) (lf 806241101060374560) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 3277077)) (node (node (lf 103364831715482) (lf 1135014320561684532) (lf 103364831715482) (lf 103364831715482)) (node (lf 1564839) (lf 8412670147600688250910) (lf 1564839) (lf 1564839)) (node (lf 192420978016286) (lf 6936606350433440595976) (lf 192420978016286) (lf 192420978016286)) (lf 3162439))) (node (node (node (lf 4764917767) (lf 139651063988235) (lf 4764917767) (lf 4764917767)) (node (lf 55528894308389) (lf 810733704497758236) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401697948) (lf 9372080998813587701818) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 2056437) (lf 7231817309306648477710) (lf 2056437) (lf 2056437))) (node (node (lf 97316511015053) (lf 878297595318222876) (lf 97316511015053) (lf 97316511015053)) (node (lf 128655344107682) (lf 1008923973939626070) (lf 128655344107682) (lf 128655344107682)) (node (lf 11953868501719538221060) (lf 806241099718197260) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1040507) (lf 7231970443788607258660) (lf 1040507) (lf 1040507))) (node (node (lf 88520954929289) (lf 1080971124227833896) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751766697) (lf 9371729701549977747484) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150867) (lf 806241101328810020) (lf 14430150867) (lf 14430150867)) (lf 3293473)) (node (node (lf 88521357615255) (lf 1008913531800387648) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120639529) (lf 8264952085320225423400) (lf 8120639529) (lf 8120639529)) (node (lf 8634112179769926238370) (lf 7231817306008113594376) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244369)))) (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 35736342732825) (lf 138551552344136) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325083) (lf 1134999473396580392) (lf 12819325083) (lf 12819325083)) (node (lf 15504007367) (lf 7674692286165279014920) (lf 15504007367) (lf 15504007367))) (node (node (lf 84122371432583) (lf 9664266251) (lf 84122371432583) (lf 84122371432583)) (node (lf 1368103) (lf 864783497096069160) (lf 1368103) (lf 1368103)) (node (lf 17114325179) (lf 1135033558257041510) (lf 17114325179) (lf 17114325179)) (node (lf 8389566549) (lf 7674692289463813898254) (lf 8389566549) (lf 8389566549))) (node (node (lf 7674638247921714299016) (lf 1135014318951071772) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 97318390243469) (lf 8264843990133075312664) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 738668407637180430) (lf 40136939708425) (lf 40136939708425)) (lf 3162371)) (node (node (lf 981886983818403986) (lf 1080971124496269356) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1532083) (lf 9298113862040845713436) (lf 1532083) (lf 1532083)) (node (lf 14430036119) (lf 936845487502917680) (lf 14430036119) (lf 14430036119)) (lf 3424565))) (node (node (node (lf 1335443) (lf 3211631) (lf 1335443) (lf 1335443)) (node (lf 123705863954577) (lf 1080987068958376032) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723839311925) (lf 8855392013067104190508) (lf 68723839311925) (lf 68723839311925)) (node (lf 7584129069) (lf 7231817308207136849932) (lf 7584129069) (lf 7584129069))) (node (node (lf 1155085) (lf 9664659523) (lf 1155085) (lf 1155085)) (node (lf 26940786647049) (lf 837768496401563700) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575613) (lf 738665109102297096) (lf 12953575613) (lf 12953575613)) (node (lf 2023655) (lf 7231916395095520575514) (lf 2023655) (lf 2023655))) (node (node (lf 10182836931263069306884) (lf 1080950779504255006) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 11745419407) (lf 6346436651858344083484) (lf 11745419407) (lf 11745419407)) (node (lf 1794243) (lf 806234503587856410) (lf 1794243) (lf 1794243)) (lf 3260685)) (node (node (lf 2214830093) (lf 878304193998700596) (lf 2214830093) (lf 2214830093)) (node (lf 974905) (lf 9298239962830412316700) (lf 974905) (lf 974905)) (node (lf 8389402653) (lf 936856486645727300) (lf 8389402653) (lf 8389402653)) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 1335331) (lf 139651063988344) (lf 1335331) (lf 1335331)) (node (lf 106115557138605) (lf 1080962874132201524) (lf 106115557138605) (lf 106115557138605)) (node (lf 201219084435502) (lf 7305703363693911605260) (lf 201219084435502) (lf 201219084435502))) (node (node (lf 9961448981879698046982) (lf 1026927927625547800) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11342749833) (lf 1026926277821235264) (lf 11342749833) (lf 11342749833)) (node (lf 565315) (lf 639588116323221516) (lf 565315) (lf 565315)) (node (lf 16846250171) (lf 7305703374689027883040) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 864783491727163403) (lf 14429642899) (lf 14429642899)) (node (lf 11216124835161333678124) (lf 8264916049926136627228) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1513271053890756680) (lf 882793492458659872) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 3424537)) (node (node (lf 18144022454287) (lf 954870335869190202) (lf 18144022454287) (lf 18144022454287)) (node (lf 2023591) (lf 9298194927933650157598) (lf 2023591) (lf 2023591)) (node (lf 794705) (lf 5682236760618164142088) (lf 794705) (lf 794705)) (lf 3408201))) (node (node (node (lf 13355786375) (lf 85771571191836) (lf 13355786375) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 1008892088102420508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592315) (lf 1135023662652096584) (lf 4362592315) (lf 4362592315)) (node (lf 2056439) (lf 6493974567954688507918) (lf 2056439) (lf 2056439))) (node (node (lf 114908697059465) (lf 864776894657298443) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941055082509) (lf 1080987065535823968) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276964839618) (lf 882803942651101196) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17114833137) (lf 7674728330355460833316) (lf 17114833137) (lf 17114833137))) (node (node (lf 10805780617) (lf 1135014319756378152) (lf 10805780617) (lf 10805780617)) (node (lf 132503030833297) (lf 8412526031313100505116) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 882803944261713956) (lf 1744981) (lf 1744981)) (lf 3227941)) (node (node (lf 105014166282383) (lf 1080971125838446656) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416622745) (lf 7084387486198430908456) (lf 12416622745) (lf 12416622745)) (node (lf 7852564549) (lf 6493974564656153624584) (lf 7852564549) (lf 7852564549)) (lf 3162451)))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 10625756950164884652056) (lf 1080980471888609364) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738222026805) (lf 810742495758942252) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504023721) (lf 5682236762817187397644) (lf 15504023721) (lf 15504023721))) (node (node (lf 92918464454789) (lf 116557896908867) (lf 92918464454789) (lf 92918464454789)) (node (lf 6912598055) (lf 1134999474738790440) (lf 6912598055) (lf 6912598055)) (node (lf 1581121) (lf 1144052852273938552) (lf 1581121) (lf 1581121)) (node (lf 7852433461) (lf 6051252716781923729434) (lf 7852433461) (lf 7852433461))) (node (node (lf 1204243) (lf 878296495940796446) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 8412490000317058220056) (lf 1433647) (lf 1433647)) (node (lf 12101424440460528091144) (lf 846775145766289422) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 3514795)) (node (node (lf 18143888236557) (lf 1144021519279570988) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639461) (lf 8412724189696705167388) (lf 3825639461) (lf 3825639461)) (node (lf 15101255833) (lf 891816092325429308) (lf 15101255833) (lf 15101255833)) (lf 3408183))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (node (lf 123705863938193) (lf 1144037463741677664) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723570810909) (lf 1080958476622889004) (lf 68723570810909) (lf 68723570810909)) (node (lf 200118633267244) (lf 6493974566855176880140) (lf 200118633267244) (lf 200118633267244))) (node (node (lf 9887652997285959254020) (lf 139647641436171) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 10920724715757726105608) (lf 1008905282241953844) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 106115557171377) (lf 1112485874110955528) (lf 106115557171377) (lf 106115557171377)) (node (lf 206716307161144) (lf 7305757414586021543962) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 10182981059645553131524) (lf 1135014319085289502) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 26941189365801) (lf 7822176177757792567324) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432133) (lf 1112496870435356698) (lf 14027432133) (lf 14027432133)) (lf 3211535)) (node (node (lf 499741) (lf 1008913530995081268) (lf 499741) (lf 499741)) (node (lf 1515699) (lf 6641584558137745408030) (lf 1515699) (lf 1515699)) (node (lf 191323345518620) (lf 936857586157355078) (lf 191323345518620) (lf 191323345518620)) (lf 3522881))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 15235063971) (lf 864774701003046936) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472877) (lf 8412580091001303466042) (lf 139101174472877) (lf 139101174472877)) (node (lf 7583965233) (lf 7674692288364302270476) (lf 7583965233) (lf 7583965233))) (node (node (lf 96217938911367) (lf 1144021517937393688) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416524425) (lf 1144019868133081152) (lf 12416524425) (lf 12416524425)) (node (lf 1614019) (lf 806229005090111500) (lf 1614019) (lf 1614019)) (node (lf 1024123) (lf 7674692299359418548256) (lf 1024123) (lf 1024123))) (node (node (lf 7895918115861830975622) (lf 954855485616971816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783085) (lf 774704905868115996) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898670284) (lf 891800691847618592) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3244315)) (node (node (lf 2214846487) (lf 102262634921995) (lf 2214846487) (lf 2214846487)) (node (lf 4362543157) (lf 7084324435803647606824) (lf 4362543157) (lf 4362543157)) (node (lf 1843409) (lf 6936615357632695353352) (lf 1843409) (lf 1843409)) (lf 3162443))) (node (node (node (lf 13355901063) (lf 92368640737291) (lf 13355901063) (lf 13355901063)) (node (lf 125906229436579) (lf 1134992877669023772) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341807) (lf 1144046255204073544) (lf 4228341807) (lf 4228341807)) (node (lf 2056403) (lf 7674566188674247294990) (lf 2056403) (lf 2056403))) (node (node (lf 88520417976457) (lf 954870333855924252) (lf 88520417976457) (lf 88520417976457)) (node (lf 3288702989) (lf 1080989264559079524) (lf 3288702989) (lf 3288702989)) (node (lf 8412670172895966150788) (lf 891811141905858572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114734785) (lf 7674692308155511570480) (lf 17114734785) (lf 17114734785))) (node (node (lf 1269787) (lf 878300894926897196) (lf 1269787) (lf 1269787)) (node (lf 7084346957107568115856) (lf 7822257242551085383708) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 696389) (lf 1112497970618089508) (lf 696389) (lf 696389)) (lf 3375401)) (node (node (lf 720663361889681550) (lf 1144021520621748288) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 864792845361676440) (lf 9371783751342576058408) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15369789637) (lf 7674566185375712411656) (lf 15369789637) (lf 15369789637)) (lf 3178845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357631641) (lf 1008923977362178134) (lf 88521357631641) (lf 88521357631641)) (node (lf 33539064504365) (lf 9297969755648862617644) (lf 33539064504365) (lf 33539064504365)) (node (lf 131956832239784) (lf 6936615359831718608908) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 684626317392527492) (lf 123154966773771) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15503515811) (lf 954857688666898476) (lf 15503515811) (lf 15503515811)) (node (lf 35737953509409) (lf 630578722608611336) (lf 35737953509409) (lf 35737953509409)) (node (lf 16443547861) (lf 7305631313796454940698) (lf 16443547861) (lf 16443547861))) (node (node (lf 10403111059) (lf 878307491057238046) (lf 10403111059) (lf 10403111059)) (node (lf 3154436111) (lf 6420178592157042720796) (lf 3154436111) (lf 3154436111)) (node (lf 22146465802) (lf 891811142040076302) (lf 22146465802) (lf 22146465802)) (lf 3211529)) (node (node (lf 4093878299) (lf 107214061240366) (lf 4093878299) (lf 4093878299)) (node (lf 134702591025317) (lf 9298167905236374257692) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159665344664) (lf 936852088599216188) (lf 123159665344664) (lf 123159665344664)) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3424627) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454617) (lf 1144039662764933220) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557187765) (lf 8412526041208705155118) (lf 106115557187765) (lf 106115557187765)) (node (lf 8523751527) (lf 7674566187574735667212) (lf 8523751527) (lf 8523751527))) (node (node (lf 918820095555379332) (lf 878296495538143256) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318121824393) (lf 1135006071808557108) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953559217) (lf 882780301741817864) (lf 12953559217) (lf 12953559217)) (node (lf 8523833403) (lf 7674737332057157451802) (lf 8523833403) (lf 8523833403))) (node (node (lf 5838675991) (lf 878296496611885096) (lf 5838675991) (lf 5838675991)) (node (lf 62125695688745) (lf 756690507358601244) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027448463) (lf 1112503467505221658) (lf 14027448463) (lf 14027448463)) (lf 3326223)) (node (node (lf 103914386186381) (lf 1080971125033140276) (lf 103914386186381) (lf 103914386186381)) (node (lf 2023609) (lf 8855211861385427648542) (lf 2023609) (lf 2023609)) (node (lf 6510272543) (lf 5682227753418909384712) (lf 6510272543) (lf 6510272543)) (lf 3227973))) (node (node (node (lf 4764803079) (lf 13086818315) (lf 4764803079) (lf 4764803079)) (node (lf 29139809902627) (lf 1134990678645768216) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100905971869) (lf 8855446063959214129210) (lf 139100905971869) (lf 139100905971869)) (node (lf 16174948529) (lf 5903651735997144842254) (lf 16174948529) (lf 16174948529))) (node (node (lf 927837191354318991) (lf 878294296783290396) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12550791331) (lf 131951059927112) (lf 12550791331) (lf 12550791331)) (node (lf 1613893) (lf 720652914179440652) (lf 1613893) (lf 1613893)) (node (lf 16980598973) (lf 6936768495413189017636) (lf 16980598973) (lf 16980598973))) (node (node (lf 2214797321) (lf 1008913530189774888) (lf 2214797321) (lf 2214797321)) (node (lf 97318524493969) (lf 7895990175650529263644) (lf 97318524493969) (lf 97318524493969)) (node (lf 1080987069898670224) (lf 936836688792412192) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3178785)) (node (node (lf 2080595991) (lf 107215269199936) (lf 2080595991) (lf 2080595991)) (node (lf 4362543145) (lf 7822203205952626606120) (lf 4362543145) (lf 4362543145)) (node (lf 6913040483) (lf 5903651732698609958920) (lf 6913040483) (lf 6913040483)) (lf 3293515))) (node (node (node (lf 40134925950983) (lf 107213927612460) (lf 40134925950983) (lf 40134925950983)) (node (lf 125906229502117) (lf 963857191340261406) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 9298239993616737894484) (lf 8523341871) (lf 8523341871)) (node (lf 1728691) (lf 7305649321597894688782) (lf 1728691) (lf 1728691))) (node (node (lf 114909770817677) (lf 1026906483658555403) (lf 114909770817677) (lf 114909770817677)) (node (lf 4094009357) (lf 1135033559599251558) (lf 4094009357) (lf 4094009357)) (node (lf 12027736542807803314182) (lf 936847138179645452) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16980385985) (lf 7305793462074738245692) (lf 16980385985) (lf 16980385985))) (node (node (lf 10404224881745549475850) (lf 107213927022636) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8855301943827497287824) (lf 9297996768450533867548) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16443416773) (lf 1112503468176310308) (lf 16443416773) (lf 16443416773)) (lf 3359023)) (node (node (lf 855771350710796430) (lf 123151745351747) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178124558541550665754) (lf 1080956277062434856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443547813) (lf 7305649318299359805448) (lf 16443547813) (lf 16443547813)) (lf 3293533))))) (node (node (node (node (node (lf 286725) (lf 3293535) (lf 286725) (lf 286725)) (node (lf 35736342749209) (lf 131954482479176) (lf 35736342749209) (lf 35736342749209)) (node (lf 12685107355) (lf 1008898683561574440) (lf 12685107355) (lf 12685107355)) (node (lf 6913024071) (lf 7674638242969750470664) (lf 6913024071) (lf 6913024071))) (node (node (lf 79791760605869319544422404) (lf 107214867136570) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8412526037914533249156) (lf 783718703803252776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114341567) (lf 1080987063925211232) (lf 17114341567) (lf 17114341567)) (node (lf 8121131093) (lf 7674638246268285353998) (lf 8121131093) (lf 8121131093))) (node (node (lf 114910844690577) (lf 107212853674012) (lf 114910844690577) (lf 114910844690577)) (node (lf 11611185293) (lf 6198808653873847435288) (lf 11611185293) (lf 11611185293)) (node (lf 1035945575395639430) (lf 806232303759261710) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1144052859925168320)) (node (node (lf 837756402579759250) (lf 1026927928967725100) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 417827) (lf 1080949679992668188) (lf 417827) (lf 417827)) (node (lf 5839052823) (lf 1112497971423395888) (lf 5839052823) (lf 5839052823)) (lf 3326257))) (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 106113677910169) (lf 1035951072684589152) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860061) (lf 1080958476085690412) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925347) (lf 6051225687487578062860) (lf 1925347) (lf 1925347))) (node (node (lf 106507) (lf 131951059927051) (lf 106507) (lf 106507)) (node (lf 1384489) (lf 1135001673762045996) (lf 1384489) (lf 1384489)) (node (lf 11806208974138999439392) (lf 806232303356608520) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 974951) (lf 7305649328194964455450) (lf 974951) (lf 974951))) (node (node (lf 5704491033) (lf 1008913529518686238) (lf 5704491033) (lf 5704491033)) (node (lf 11879702671) (lf 8855148809891132719132) (lf 11879702671) (lf 11879702671)) (node (lf 1695939) (lf 1112503466699915278) (lf 1695939) (lf 1695939)) (lf 3178765)) (node (node (lf 4093911069) (lf 1080971124630487086) (lf 4093911069) (lf 4093911069)) (node (lf 1098979476296319140) (lf 9371972895929856196636) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16846119067) (lf 891820486345408580) (lf 16846119067) (lf 16846119067)) (lf 3277117))) (node (node (node (lf 565253) (lf 3424633) (lf 565253) (lf 565253)) (node (lf 8265006124671624773776) (lf 131954482544752) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103916399599773) (lf 9297996781644673400884) (lf 103916399599773) (lf 103916399599773)) (node (lf 201218144911406) (lf 7674584201973245181964) (lf 201218144911406) (lf 201218144911406))) (node (node (lf 1215988393071165446) (lf 107212584845336) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 11879653541) (lf 102264246042682) (lf 11879653541) (lf 11879653541)) (node (lf 12953460897) (lf 936847137911209992) (lf 12953460897) (lf 12953460897)) (node (lf 17114816747) (lf 7674584212968361459744) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893319) (lf 837761893560287243) (lf 10268893319) (lf 10268893319)) (node (lf 62126769446953) (lf 7084324429206577840156) (lf 62126769446953) (lf 62126769446953)) (node (lf 184724396580936) (lf 1112485875721568288) (lf 184724396580936) (lf 184724396580936)) (lf 3293461)) (node (node (lf 103364630364300) (lf 1144021519816441908) (lf 103364630364300) (lf 103364630364300)) (node (lf 1564823) (lf 8855392005370522796062) (lf 1564823) (lf 1564823)) (node (lf 192422991364126) (lf 7231754255613330292744) (lf 192422991364126) (lf 192422991364126)) (lf 3211591))) (node (node (node (lf 9597689991) (lf 83572547936280) (lf 9597689991) (lf 9597689991)) (node (lf 55528894341157) (lf 864776900026302492) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401632412) (lf 1008911876090298432) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 2007267) (lf 7305604285601620901902) (lf 2007267) (lf 2007267))) (node (node (lf 114908697059469) (lf 878300893853155356) (lf 114908697059469) (lf 114908697059469)) (node (lf 128655344124066) (lf 1080981567977685078) (lf 128655344124066) (lf 128655344124066)) (node (lf 11953940559313576148996) (lf 1112485874379390988) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1040447) (lf 7305757420083579682852) (lf 1040447) (lf 1040447))) (node (node (lf 10805780631) (lf 92367030124555) (lf 10805780631) (lf 10805780631)) (node (lf 97318390276241) (lf 7084360458003596869660) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698586323) (lf 1112485875990003748) (lf 14698586323) (lf 14698586323)) (lf 3326241)) (node (node (lf 88521357615247) (lf 1026927930309902400) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639513) (lf 810740299956912168) (lf 8120639513) (lf 8120639513)) (node (lf 1876069) (lf 7305604282303086018568) (lf 1876069) (lf 1876069)) (lf 3260753)))) (node (node (node (node (lf 286727) (lf 3375461) (lf 286727) (lf 286727)) (node (lf 53330676293661) (lf 139651063988296) (lf 53330676293661) (lf 53330676293661)) (node (lf 16845856923) (lf 9372080988917983051816) (lf 16845856923) (lf 16845856923)) (node (lf 15503777959) (lf 7305793433487435923464) (lf 15503777959) (lf 15503777959))) (node (node (lf 92918464454791) (lf 9664266307) (lf 92918464454791) (lf 92918464454791)) (node (lf 2751782947) (lf 92368640999464) (lf 2751782947) (lf 2751782947)) (node (lf 12819226783) (lf 9372081023002843512934) (lf 12819226783) (lf 12819226783)) (node (lf 8389566517) (lf 7305793436785970806798) (lf 8389566517) (lf 8389566517))) (node (node (lf 7674638256168252850316) (lf 1144000075715338268) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915728511117) (lf 8855139800492854706200) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453641) (lf 806234502782550030) (lf 44535120453641) (lf 44535120453641)) (lf 3195139)) (node (node (lf 981886983952621714) (lf 107213927415852) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466531) (lf 9371900838335818137628) (lf 1466531) (lf 1466531)) (node (lf 1108003719927611542) (lf 1112503468981616688) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3473717))) (node (node (node (lf 1597587) (lf 3260783) (lf 1597587) (lf 1597587)) (node (lf 88521223381137) (lf 123153356161035) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723839311917) (lf 954857687056285740) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389533741) (lf 7305604284502109274124) (lf 8389533741) (lf 8389533741))) (node (node (lf 1206980094170578948) (lf 13087408248) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339370061833) (lf 864790094165835828) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691323553) (lf 806234502379896840) (lf 106115691323553) (lf 106115691323553)) (node (lf 2023639) (lf 7305703371390492999706) (lf 2023639) (lf 2023639))) (node (node (lf 10182981046451145162756) (lf 1080971123556745246) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12819226767) (lf 6641584557038233780252) (lf 12819226767) (lf 12819226767)) (node (lf 1925315) (lf 806241100657721370) (lf 1925315) (lf 1925315)) (lf 3293453)) (node (node (lf 4093911069) (lf 878307492533633076) (lf 4093911069) (lf 4093911069)) (node (lf 516135) (lf 9372026939125384740892) (lf 516135) (lf 516135)) (node (lf 8389304349) (lf 936856482619195460) (lf 8389304349) (lf 8389304349)) (lf 3375425))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 10699552943005363372067) (lf 702645114417414168) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557138589) (lf 8265096207105371308084) (lf 106115557138589) (lf 106115557138589)) (node (lf 1974385) (lf 7674638245168773726220) (lf 1974385) (lf 1974385))) (node (node (lf 87420906365063) (lf 1080971123154092056) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716705222793) (lf 1035933477075992640) (lf 101716705222793) (lf 101716705222793)) (node (lf 581699) (lf 806222408020246540) (lf 581699) (lf 581699)) (node (lf 16846119099) (lf 7674638256163890004000) (lf 16846119099) (lf 16846119099))) (node (node (lf 10671546503) (lf 864783491928686632) (lf 10671546503) (lf 10671546503)) (node (lf 11216124835161333678120) (lf 8412490002516081475612) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 123709085556881) (lf 882803943993278496) (lf 123709085556881) (lf 123709085556881)) (lf 3490073)) (node (node (lf 34636831121435) (lf 1008913531397734458) (lf 34636831121435) (lf 34636831121435)) (node (lf 2023575) (lf 9298239963929923944478) (lf 2023575) (lf 2023575)) (node (lf 794657) (lf 5903597689503081414664) (lf 794657) (lf 794657)) (lf 3424585))) (node (node (node (lf 10134610055) (lf 107212853870620) (lf 10134610055) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 1026906486611935260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592303) (lf 1080987063388209224) (lf 4362592303) (lf 4362592303)) (node (lf 2023651) (lf 6936696425724523053070) (lf 2023651) (lf 2023651))) (node (node (lf 97317584773263) (lf 864776894858919964) (lf 97317584773263) (lf 97317584773263)) (node (lf 3288703013) (lf 123154966970464) (lf 3288703013) (lf 3288703013)) (node (lf 954875284410613892) (lf 882782500765073420) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 17114833121) (lf 7674737337554715590692) (lf 17114833121) (lf 17114833121))) (node (node (lf 12416458905) (lf 1144021519011135528) (lf 12416458905) (lf 12416458905)) (node (lf 106114751733905) (lf 8855247889082935050268) (lf 106114751733905) (lf 106114751733905)) (node (lf 5704933445) (lf 882795694904606756) (lf 5704933445) (lf 5704933445)) (lf 3260709)) (node (node (lf 87421577519247) (lf 105561169879104) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953526441) (lf 8264979106917989695528) (lf 12953526441) (lf 12953526441)) (node (lf 7852564517) (lf 6936696422425988169736) (lf 7852564517) (lf 7852564517)) (lf 3195219)))) (node (node (node (node (lf 286739) (lf 3359079) (lf 286739) (lf 286739)) (node (lf 10625756967207516225564) (lf 116561319755860) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222026797) (lf 8412526040109193527340) (lf 35738222026797) (lf 35738222026797)) (node (lf 16175128745) (lf 5903597691702104670220) (lf 16175128745) (lf 16175128745))) (node (node (lf 92919001325701) (lf 116561319952468) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745435815) (lf 810742500590780460) (lf 11745435815) (lf 11745435815)) (node (lf 35738356162593) (lf 98418102820912) (lf 35738356162593) (lf 35738356162593)) (node (lf 16980549861) (lf 6493974574551758274586) (lf 16980549861) (lf 16980549861))) (node (node (lf 188435) (lf 878297595452440606) (lf 188435) (lf 188435)) (node (lf 3288719399) (lf 810731500642664472) (lf 3288719399) (lf 3288719399)) (node (lf 1477220814650114056) (lf 882783596854009870) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3547567)) (node (node (lf 33537319477275) (lf 878300895061114926) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094074917) (lf 8486511165991677591580) (lf 4094074917) (lf 4094074917)) (node (lf 15101239449) (lf 891816088298897468) (lf 15101239449) (lf 15101239449)) (lf 3424567))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 123708011454621) (lf 1080989267981631588) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714830349899919622172) (lf 9298239971626505338924) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 200119438671916) (lf 6936696424625011425292) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 95118293082253) (lf 139651064135806) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920724719606218145800) (lf 1026919680751468596) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115557171361) (lf 846775145363636232) (lf 106115557171361) (lf 106115557171361)) (node (lf 2056315) (lf 7674692296060883664922) (lf 2056315) (lf 2056315))) (node (node (lf 10182981059645553180676) (lf 1144021518340046878) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 35737416622125) (lf 8264898035527627112476) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432077) (lf 936833390257528858) (lf 14027432077) (lf 14027432077)) (lf 3244303)) (node (node (lf 4093878285) (lf 1026927929504596020) (lf 4093878285) (lf 4093878285)) (node (lf 1564857) (lf 7084306415907579953182) (lf 1564857) (lf 1564857)) (node (lf 191323345420316) (lf 936857582130823238) (lf 191323345420316) (lf 191323345420316)) (lf 3547567))) (node (node (node (lf 882795696314450053) (lf 3383707) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1368227) (lf 1008889889079164952) (lf 1368227) (lf 1368227)) (node (lf 139101174472861) (lf 1080966172667084858) (lf 139101174472861) (lf 139101174472861)) (node (lf 7583965233) (lf 7305793435686459179020) (lf 7583965233) (lf 7583965233))) (node (node (lf 783713206245908614) (lf 711654507528044572) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 6789194545579406164104) (lf 116557896908872) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630403) (lf 1112473779751305228) (lf 1630403) (lf 1630403)) (node (lf 8389615677) (lf 7305793446681575456800) (lf 8389615677) (lf 8389615677))) (node (node (lf 1253401) (lf 954870334661230632) (lf 1253401) (lf 1253401)) (node (lf 97318524526737) (lf 9297933718055750565916) (lf 97318524526737) (lf 97318524526737)) (node (lf 1008921229322190992) (lf 891811143248035872) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3277083)) (node (node (lf 2214846479) (lf 107214866939962) (lf 2214846479) (lf 2214846479)) (node (lf 3825639465) (lf 7822194198753371848744) (lf 3825639465) (lf 3825639465)) (node (lf 15101206689) (lf 7231763262812585050120) (lf 15101206689) (lf 15101206689)) (lf 3195211))) (node (node (node (lf 13356032135) (lf 92368640958504) (lf 13356032135) (lf 13356032135)) (node (lf 99517413531813) (lf 1144000076923781148) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228341791) (lf 8855464092651374805076) (lf 4228341791) (lf 4228341791)) (node (lf 2056371) (lf 6493992582353198022670) (lf 2056371) (lf 2056371))) (node (node (lf 97316510998665) (lf 963877533110681628) (lf 97316510998665) (lf 97316510998665)) (node (lf 33538124849165) (lf 125353990226020) (lf 33538124849165) (lf 33538124849165)) (node (lf 1630279) (lf 891789700019830796) (lf 1630279) (lf 1630279)) (node (lf 17114603713) (lf 7305793455477668479024) (lf 17114603713) (lf 17114603713))) (node (node (lf 32437673631771) (lf 878304193461829676) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855301943827497320616) (lf 8264979100320919928860) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 958549) (lf 936838887815667748) (lf 958549) (lf 958549)) (lf 3408169)) (node (node (lf 855771900802187414) (lf 116561319460936) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1531963) (lf 8265006128515753967656) (lf 1531963) (lf 1531963)) (node (lf 15369789605) (lf 6493992579054663139336) (lf 15369789605) (lf 15369789605)) (lf 3195229)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 88521357631633) (lf 1026938375871692886) (lf 88521357631633) (lf 88521357631633)) (node (lf 33539064504349) (lf 7084387488397454164012) (lf 33539064504349) (lf 33539064504349)) (node (lf 131956832239784) (lf 7231763265011608305676) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 756683911430455428) (lf 123154966773827) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11745419399) (lf 1008900884195442732) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238779568176) (lf 1112466082901360648) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547829) (lf 7674566195271317061658) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161240211) (lf 107212987498526) (lf 14161240211) (lf 14161240211)) (node (lf 4228243471) (lf 7822131141761518780444) (lf 4228243471) (lf 4228243471)) (node (lf 1695949) (lf 1112497969141694478) (lf 1695949) (lf 1695949)) (lf 3227913)) (node (node (lf 237595) (lf 954870335063883822) (lf 237595) (lf 237595)) (node (lf 134702859460773) (lf 9371954881531346681884) (lf 134702859460773) (lf 134702859460773)) (node (lf 14363033752) (lf 936852084572684348) (lf 14363033752) (lf 14363033752)) (lf 3391803))) (node (node (node (lf 106501) (lf 3539315) (lf 106501) (lf 106501)) (node (lf 123708011454609) (lf 126456924405862) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557187757) (lf 810743598491795502) (lf 106115557187757) (lf 106115557187757)) (node (lf 7584145455) (lf 6493992581253686394892) (lf 7584145455) (lf 7584145455))) (node (node (lf 918828891648401540) (lf 878300893584719896) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879653543) (lf 864793392700719162) (lf 11879653543) (lf 11879653543)) (node (lf 12953559201) (lf 891811141637423112) (lf 12953559201) (lf 12953559201)) (node (lf 17114833147) (lf 6493992592248802672672) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080563219) (lf 878297596123529256) (lf 2080563219) (lf 2080563219)) (node (lf 62126769446959) (lf 9297915703657241051164) (lf 62126769446959) (lf 62126769446959)) (node (lf 13893165199) (lf 738678303241830432) (lf 13893165199) (lf 13893165199)) (lf 3178773)) (node (node (lf 103914654638221) (lf 107214464286772) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564851) (lf 9297942726354516951070) (lf 1564851) (lf 1564851)) (node (lf 8523620383) (lf 5903588682303826657288) (lf 8523620383) (lf 8523620383)) (lf 3260741))) (node (node (node (lf 1543626759) (lf 123158389325835) (lf 1543626759) (lf 1543626759)) (node (lf 29140078338083) (lf 711654512695427100) (lf 29140078338083) (lf 29140078338083)) (node (lf 139100905906333) (lf 8855464078357723643962) (lf 139100905906333) (lf 139100905906333)) (node (lf 16174948529) (lf 6051225688587089690638) (lf 16174948529) (lf 16174948529))) (node (node (lf 927837191354310790) (lf 774704900767711243) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 102266259734690) (lf 138548129792072) (lf 102266259734690) (lf 102266259734690)) (node (lf 55531042054213) (lf 1112477078286237708) (lf 55531042054213) (lf 55531042054213)) (node (lf 16980549821) (lf 7231916400593078714404) (lf 16980549821) (lf 16980549821))) (node (node (lf 3825475609) (lf 1026927928699289640) (lf 3825475609) (lf 3825475609)) (node (lf 132503030849705) (lf 8264925057125391384604) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080987069898653840) (lf 936847139521822752) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3211553)) (node (node (lf 2080595983) (lf 954870336271843392) (lf 2080595983) (lf 2080595983)) (node (lf 4362543129) (lf 9297942731852075089960) (lf 4362543129) (lf 4362543129)) (node (lf 6913024035) (lf 6051225685288554807304) (lf 6913024035) (lf 6913024035)) (lf 3342667))) (node (node (node (lf 40134926082057) (lf 95667175841838) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229436549) (lf 1008893187614048286) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341855) (lf 9372026969911710318676) (lf 8523341855) (lf 8523341855)) (node (lf 9224480056518695862450) (lf 7674584203072756809742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 114910844559501) (lf 1026927927893983260) (lf 114910844559501) (lf 114910844559501)) (node (lf 11879686309) (lf 131951059992688) (lf 11879686309) (lf 11879686309)) (node (lf 12027736550504384708614) (lf 936825696293617676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175079617) (lf 7674728343549600366652) (lf 16175079617) (lf 16175079617))) (node (node (lf 102815008792731) (lf 954870334929666092) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827363070096) (lf 8412580074508629049372) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 134154714497220) (lf 846775148047990832) (lf 134154714497220) (lf 134154714497220)) (lf 3178801)) (node (node (lf 1318945) (lf 123158389325896) (lf 1318945) (lf 1318945)) (node (lf 11585104750433446281242) (lf 8265096200508301541416) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15369543845) (lf 7674584199774221926408) (lf 15369543845) (lf 15369543845)) (lf 3342685))))))
set_option maxRecDepth 524288 in
private def p43905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42b62f88a6e9f533ff404183e31f5142ae27390a99ed218d2853c04b0179429601b90a48e4b1eb439250a5a1461f8c39480aea147143c2a450a182da029616980a38146007c052509f8db616d279cc05d1ff91e561d986611e721e52145c2cb07a10a0e14580230505427634b86e0a13707bc1e850999fca18e284bc2d507a1425642186b08f370ecc3db879a8ea7214c3a950418c4e4102849c3d100e20cb406f47f784361ed63da87f69eb7168c3128f5b0c35424631286230bc21842847c4d50a6a13ba846d08d1c6e0664715508d835a068474c508b8e3a1ca64298728a113135402a84f0a10f05740414f19871a3c623fdc7fb10621efa842c6db0c6d420e2ed855ca1030cbc1e84411871a122c2084971835e06dc0d18e24927b24f44bd833b12e141fe3c08350a0fb0e3420847518ea204bc428873ea0f7126c1a650798c5219fa83bc16d049141d6183907384a60b9240dc84910351e1e3d68786a0e3055c097506f8aca19fa41dc83b0cc141b60148284a0d71bfc5a950698b66208680b87e28e83208442987e28117214c3a040898116000404450678ada168a832c6590a6a1552831c3c709911f3e42487cea0c300fc01c8dc88e8721043a1505f8ea221443dc505d84a60a1a82cc62920b1416e03380ed01b14166313867ea0af19642aa50558426414e3a888510eb9414603380e101b5413e033804b01c2027a3b3c7ad0ecd413624d8216a09712cc385504987ee0b9a823c4d5009e13c2822c5e707260a22821c3f705c9410612c82e6a07f199c33986e0a033014480c503d89b619fa81dc397087540e61838f7aa06f094c16f503582ba0202819c253050140ae0dc902b017940c65f9841517d140be1f884c8a05b12cc124502b8a460622814c0210319409e29882e6a04b0c1c7b550238ada16da810c0512027094c809501f80ce03b42af47a790621e9a80ec7ad0e61406e01480daa0330c1c061476390621d8a7fcc2e71ff20b8a80bc8530fed405600f80d8a0270c1c140501181ba037c0338112a01f019c07080d8a01b06bc2da500b89aa14e402985ff09e1402603380e901b1401e01b80b0a00b1e143f450038a4a0cb412b82e0a003094c0194fff87260a1a7fec03701093fee25f87048eaf20c43ab4ff984a60c4a7fbc25305cd3fd602780a09fe71b7436f867e9fe301b42824fef860a3fb612982849fd73f7c0584fe98db60bf40db86371e4602ca7f3c6371fcb209c3fe44b3896613141e84fe38a423f861c8838f00653f7e79186369fbb0ab4134478590121e127edc7ff0b653ec60218fb09fb3029c01f81a5015d3f5e0f581ed07a115362e9854c9fab00fc05a8f230c69209e40488269fa714e40614fd180aa13ca7e7c04f09e53f361c583ed07491f7e3ef851c9f971eec3f14fc981623f1e2a38fc58e621eb43f54fc381621cac042871f90821c7a7e0c7351f7f214c41043fd870a05dc1fe4fbd870a0ff27ddc1df02f13ee67d780b09f6f1cd43ddc8530f753ed60bc8fb39e4e1c9a7d8c0af09ca3ebe39887ad0f851e36424878c8f3b215c3ce4fad82da02727d5c16d048907e635183db03f13ea61598f3387663ccc3ba4fa78d360e9a7d2c2911f2d3e8e71d8e390a1638f27d0c19f1d353e7e1c5845107d21a6c1d24f9787ca1a8c7cb4f9d9f2a0ada3bdc8370ef53e6e3d988479092211a7ccc1630e2a21321d4c38b07513e5e15b86b31f2b1dec41b884a9f270e2c1f483a49f230f9435183830d1209840fcc6b307321e2c42241f583ea0f1c0fc4f8f833e389241cc2150e521ed6429875e8e2f1c5c3da474d90921d3240ec83710391c6638c88390cc11e2e42a878a8f271c643c983b29f1b1ecc3bcc8490ef1205e42b88169f171afc33f4f898d3e0e9a7c3c16d01411d3e2858cbe8e2b1c543a74f859bfe142c6fd4f83871a1aac365867e9efb1a9c2ee8f7c87470e2c1d143a787160e9a7c0c6bb07f70e141fd426384c60aca7bfcdcb1b8e142c6e44f7d89f2182a7bdc25305c13dde7bb812e9ef309441524f778f7e1d16418874487430e2c1d04f7596662f8c20f8bec9ee71a643704f7188de12947b7c3b31e661eba7b6c05301793dae0288f208987130c25883d09ed3208c3dec8410f793c5e0298f168a0b135c2824f6780a614e405f4f65861a02fa7b1c04105da3d860588f5f86961ca442987809ebb036406d809f013a05442478f5b87e63c6a389c0b10e561c4c3de84e69eb316d47abc72d1eab20c43fd4f53899a17c402484e69ea31f043b8c8090ee1101620281e9030d3d3e18d8f429e9b14f42ac4f4b854e3c7e0208f1f0163029c0584f4981fe3d027a3c049055a14347a2c05d01093d0e05480c89e830c0c7904f3f864e036a79ec02900463cee169809e9e73215441d47c590a21f1279bc6530c693cd61d987891e67215c3c94f31858a027a797c15d04293cb603180c89e570b3404f4f298e4e1cce42887329e4f21443a84f258ea6214c39a4f23904e20243974f218a6e02fa78fc26d0e561db6420876c8abf14f406d455d8aba147c2af4f1d88da0e1420b83fa9e371ab414c83d09e33123436584109e2f14e42784f1588e2082c2524f138d563c4615086109e1f0f6c1f08c4a9e1b163c0a485a29e1702dc11781c89e130f541c1826708520e62783c2d1057e0f42782c3d5082a127a358c6a30d61) (q (ReplayFast.packedGroup 6 0x407477a84c70c9e029c0ff8d9b1b3e433418f87df09a613443308717094623bc44482350e1542ce053884890a30404169837c8fab193c17482fb05ea3ba477a84c7058e0dfc0808e0d006e06cc428479f8f3e1ec2121c2431d1a42cc3ea81cb03ce204475b50b385ea42cc77a50ff8342029c38347d584863a3487f8ef505ea4004121872f104e1c9c74690ff1dea0bd405381ff1b36367c31b86350daa1b6488190091c1a1f5418a910101bd1f5639788330f0a1c9c324864706960d342ee82af05560ab423984a10f66206c3d687d90e1e182c2f984d10ade046c2c287d4a2033a34053872700e64402881c53f2203212478050ff814e03bc85990fba1f6400287ec529064e037287dd01d064e035c0398f01099e1f7a87cc53f00e643de18a80dea16703bc17d8ee9101a42ca87ac02305c118062fc86010cfd43ce7b784a0a1e315d4274416182c202027dac1df102112be302861a8487029c12181cb1f6a12bc77a82f5063602c4065800921df1e5c39a44af83663ed487284af016543b64198646a1d7072c38382bd1d6d3ed60e580a70e4e3ed43998ef521b20af475b81a10e0d0af60808d9d1b4207a40f282bd0e9613342678eff1e02013c86dc06d013d1c1e793870702f112be0808d9d1b420ba417d8ee9058a131c25790db06e9090e1218ef521cf0bd47da90008487176412150bd8ada16ca83bcf2702fa1c1e00c874a898304640be44af85f63ba416280a2848712bc121872f0e4e1cac41388330e3e130431a86370bce1b4c2638247048a04040ab8e0d006e016c04082a70cb6187c38389798c0a243e3718644898306cc17d8ee904a60ba485e8e0d00b61ccc7a1831505be3dec36690d9014e077c3a58eb711f210342df86eb121d12be0c884c121ce3c043978727104e12bc31a86370d161b542638979020241da4bcc4c70e660ccc05381ff1b36367c706805b1e860c7c3a584d309a2198438b84a313d622241b68978a1d319843d183fa895f1c9c39984d7014e36746d082e905f612bc7748e0d21b2094c02d8f43062a0b7c0ef874b1d6e13340c1840d1dfe0154019807500ee0f4416185ff0509439e87390e1048743a480382431c1943a617482fb1dd2094c85e81b321c942f6080804d058a42f412350e783224384260d0e5016612be0808d9d1b420ba417d8ee9009a0b141298281050a1a7c7e68249013612bc26050e59c1a438e01b80aea1c3133c86fc0a70e61437609e8e0ca1b705140b5848f06460f4286cce0d21af016c06350d585ea401a869c2f52001090e080816d0485434602d90cf83be031a866c05b1e85432e29582e0a19314fc03980dea0af1ca4800c03f01613f5605880011e853eee16680a09f6b1c9c39980a71f630c6c7a18fa980221d2a7aec31b1e593c360ef8f059002215e00680c690ab0c6c32442cf85d20dfa15ec2bd059e0f42429c53f00e60362428c64f05d20bec17a8ee91dea131c163837706fe0c5419381011d1a02bc706805b0e4e1ccc7a14849899e1d2a420ceb70232200241fc06d09ae400241ec32701bd20ee01b8fa8906f019c7ae482b814e3ec240ac0a71fa91c4e021871290271abc7864811807e3ed20fcc68903f1203617f90c89013175482b480181563eea305c6a70c15139626684e489d3133427444e3899a138a273c4cd09cd10061c2840087f30e141fc46b58d461ad2359c6a30d651626354858889ff133c27f43ff870a0ffa0bec0ab02f905ee055817a89fb133c27e4179815605e2065c0a901950e661c18398819b02a406640c78152031a27dc4cf09f51ede2368f04815f029c05740b3814e02ca05ac0a701691e8e3db87a28fb321243ec470f90921c3a3d6c84910251eae3d687aa8ee71eb43b9475b8f5a1d6a3a4c7ad0e911cf63d6873c8ac7214c2b1479790a61e5a00ec85300391dae429876a8fa720343e947f1906e20523e8c8370fa11fbe42a883a849f215412747ed90aa20423cfc8550f3d1df642b877c8f5320243d447d790821f5a0a0c84102811c4642087108f9321043e447d590a21f523a5c8510e951c36428870c8fbb214441547db90a22002330c83f0cc11f6641e86608ac71fbc2b147d78fe2158a3eac7ed0ac514763ed851c8f331f6428e47978fae14723b4c7dd0a391d2e3ea851c87671e641d9470f8f2e0eca127c769049d05063a58140803b1c3c00e47118e220072386c70d00393cb60548f2c9f9f13547e74fd189aa3f42284c4d70a11140626b85008dd71aac37544ef89aa13ba090c39102410e961c583a49e231ab478846118d5a1842784c6931e11141e26b85068a07135c28145e589b61792276c4d509d913d626a84f489e7135427944f189aa13c22c7c6af0b1d416e29e905a9e2f135478b50c981de0c9c0f380dd0a563dea398c7310f5a1f7a863c0ef106301cc29f8f3e905f19242e3882f100b20c44024fb5814e066c08c8fb50169431617f8f7aa1871eec38e50c185fe0a1285fc65b0e1142f614282810d3e3e4a85dc2c7050940060269000a1730ca41e84833901220ca859c2e9216542de2fa85fb0cfd42d617f90b3864e094c16f8f7b0a5618a420880dc84bb097409644c1898242ba09ec1012141032603180a9099e1c7439a87c70106021406380c909f604f423d82911f5142c636282e4a15f01a485750a5814e4292857c06b07a1) (ReplayFast.packedGroup 6 0x13343cb511787a242b60a5814f00650af608d81cb02ca39543d680f51c1a03ec77a90d70e6a1dac10f80a90a72014c80c82bd1dd20ab401d84f10bce09b400d87968f5b046c0e581651caa445c7b68eff0f5a383402580bb05d20c1c77480490be243c43e090ad0ee2003c02c826d054e027a856c11b03961ee47dbc733018d1eb67b68eff1f6e0ba418183071dea3ba486b82ad0be21eb48564fb79eda3bfc01e805b018202ec292802300a20b8477483150be203347db90f0a22f046c05481cb02ca395410e910d0eb6445c88cc2cf1dfd445e3ab87390396014c86b8e0d222e016404e5117839644563ab91138e72031a888c759104e443e8558634a21b06440dc856f1d6d442e153834aa1ff1a742bf50ad94c60c1c77490ff2159441634e8602a203417c87850ff89ba15d4535869d0afe19e430150eb8e961ee2855c5e71e2d41c627884ef0af61a742fa867ea097179c2785049825216da821c15b010140560228271026a179c2b684f491fb01b401948df824200ca428c5930a051d5608c80a90eaa0c547a187350ea60074260824d20851d5617082e3049a0fdc388875502f91f6612690488f5b00f439a876b0f7609c409584e88f23430c273456f823205e208dc1651caa046c74680e30ade194c77a90ff0ade194c77a84c702363a340b28e5501c61eb42b786531dea131c08d8e8d02ca395407188531e02133c0dc8eb7015604643ef90dd0e923bfc2ec80470aea41c4124456f82363a340b28e5501c6214c78084cf0ade06448258f6d05d23bfc3c88003060e3ba42f890ab0a1a3834025900f0a3e02f23c8c1651caa046c74680e30ade06447b68eff20960ba44298f01099e1d2c40f86350be20c1c774456f82363a340b28e5501c6214c78084cf0ade1e447b68eff0fb2000c46f8901060e3ba42f890ab11fa143430c8e0d108305b405147d982363a340b28e5501c6214c78084cf0ade1e447b68eff0e96207c31a85f11dd21f5e02891008f2315bc08d8e8d02ca395407188531e02133c0ff81b91d6e02ac08c87df0e961d243ad881f0f7205f40bc86370c6a1b643eb8eff008e15d42f8812f026a139409d83d9073214343c8871502c51f5e74688531e02133c3a5881f0c6a179c31b86d90daa11dc3cc8d9b1b3e14e47b3805309ea15b41fd83070f423ba42f587d90b061f5a2b7c1651caa046c74680e305d23d9c77f856f018202ec28f90148adf059472a81b91d6e02ac428411b82ca395408d86531dea03ec87f856e8f5b176412345858fea16ca2b7c6531dea02a42b78eff099a011c2ba874b0f721fd4878862b0b6d15be0b28e550ac703ec86e41db8ada13ba08dc1651caa43ac77a88410236076c0c8904b1eda3bfc02383072215046e18d81651caa07fc6cd8d9f01ea383412187350e763efc3c288330c6e18d41a6834b0c8e192436a86d90bba11cc1ee84a105560ab43d9881b0f5a1f64387860b0be613442b7811b0b0a158a0edc1db108243ac77a81651caa3db477f84cd0f2a3834023910522173ba42f891098c6a3da487851058096440618380ba8f2b02a4877824283b721048758ef502ca39546cd8d9f03723adc0ed8e0d01ea059472a81b91d6e1e5477f84cd22011e560b28e551b3e366c8758ef5108206e475b81db1c1a012c08c85391ece1e5477480452202133c780806d013a411c27781570bce15b431a812f22071d244145101823202a486cc7df0eb620023cac165060e39520edc119063602a412187350e763efc3a987970f0a20cc31b84c102f2134c268834d0696192436a86d908f2076c1ee82ab0f2921068758ef5018a059472a90d901ea383412187350ea644040c88840a2033bd41778ee904a6014417482bd0a4a0b947bd848906620ee415d8285050217f41d248418372210287fc303209543ae0b28e5501f643640b28e5501f602a486e8eff099a43ac87dc74b103d43ae0b28e5501f618d42f88ee9098e196c18682c706fd3db629c8f6ca1cb131c12450dd86063d9a86cc0a902ca39541748f671dfe412c428c04710a1412e0c880c10176148c0108189033e3ada428c4cd0aea1d2c3dc87f521e218c42db42cf899a1f7a15ec2e905de030c0288ee88487016c7a7416582ca1c9c12186531dea131c32781b321ca400408082d3059d059612186531dea05940e58733057a436474681e721fe3ada15ec0a721d60af40d08eb68fab17642d0416b836616da0b2c2430faa029c3298ef502ca03bc87d416584861f5480081b30e5e209c74682430faa05940b586390bce007c3968f55203a029c3ef85b7099a15b42798efe82d7194c77a86d30daa1b6486e87270e66407477a84c70c9e029c0ff8d9d1b36367c6d090cd21660c7c780807700ea1f7c26984d10cc21c5c25188ef111208d482541658e5e209c74682430ca63bd426387d50c9e029c6ce8da1220218e42f39103220a383408082d310a2441c78080a30a0a05ac0b2860f064a0f42883c8490e4d44163968f550e4e1ccc80e864f014e367486690b3062a3c043ef85b70b6a13342b685cb1dfe140c27984ed0046149417383f720ee3adc2c6840d1eb5440e12191010ca63bd486e852b0a3e090c3ea872f104e18e42f3872d1eaa1c9c3998e8d0ca63bd48668315218a3ba42f88eff204613b2880ce8d0486194c77a86d50db2437436987270e66))) (q (ReplayFast.packedGroup 6 0x14fc0368505106e140a5a4c04b169147b61ed86b2a3d715d436791e98f7e3d548d351e78156076c77f84cd02363b5489391aea3cb0384033804b013938360ed8eff0aea046c76a8e0d23c7057402384cd234e47863fa87f90e8604bc8efc0130e9547763df87c30e8a1c948ecd1d9025d2c2e023805d0a1a2c2a8ecc00d010544260ae91d49617421c86186cf808e44220edc15f0a72014c58581db23b2057c07080531e2e14e405f85e702363b5417486cf1dea2bae79b8fe5234d2b6656c8ae509f22baa8ecce8d02be14e402981db02363b5405491cf234e00448ed4f6f83960852774cf6f093d2c2e77491dd00e614fc08d8ed51c1a057c029853909aa36746d08f1709de140c282856d0d3a15942f0867f23b22c2c75b51dd9d1a383408d8ed502ba016c8eac1d70b9e465a8e6c7490fbd2c2e3148b0a9dd33c04706815f00a614e48ea86cf1dea057c29c805309de15b408d8ed500ba057401c91cd1dd20ab4040871d202e469a367c6cf02bd476e7aa851ca3b3057401c811903a2475e3a88888a3ab3834780805d02be014c29c811b1daa3a348e9c4ef0ada473a8e8cfbf1e6d473e8d391850e7a1ffa8e6d00b02bd472e32388330e75471e02d91908d9f039436751c58bfe0a1a8dbc303018539560298539169303dc367c303017d15862f88f3682bf158474691c50a7e13dc72a91b70082096c367806700f6046c76a81a50392471c77a82ed015e1cb47aa85030b9e469c2ba857706262d345a485950a2a2c245aa87d102be212c35951c59caa046c76a81a5238947262ba91a6a38f158474686cf107b019c41e51c59caa46dc0208f0121c202ba8e1c0a70e95425e1609096a38305c40b483d0a37f019c04e809f02e205a4160908107a207c406b51bd9e7a0b828ddd09b0b9e46e67938584a36f3ba472a811b1daa06947ec872d1eaa173c2d9856d0aea468c77f50b981b242e406d51b58e921ffa8d9c4df13cd46c60bf82e6a35f046484d5081865a420285cc48f217146b6026806701d63cc28d3c5cf0b652c2e2d38532907b03ac79f46cf9caa383401b811b1daa158474681ad015e1c9c3ed8b0b0d9e3bfc286883c8d9f469c72a8e0d006e046c76a81ad015e1c9c3ed85611d1a1b3c41ecf010a7e01cc28185810b9e20f48d5c1cb0b8920f62b08e8d00e614fc08d885301be0c9c08946cf899e01748d58e55006e046c76a81ad015e1cb43b1872b0e861c7c39385611d1a029c6ce8da102ba072404082ad04ba3bd408a91ad0312061c29186cf20e214a400f883ca35b046c76a81cb0b9e08528d5ce55006e046c76a81ad015e1cac3a1871f0e4e029c75b805d099e057408c825d01012c2e7068e5502363b540d685611d1a46ac780853f00e6140c2e78b0aa357395401b811b1daa06b4057872b0e3e017484351a98c9e188a1d9c7f10765469e77491a71dfe3954706803702363b540d680af2263407489851a79caa383401b811b1daa06b4057872d1eaa173c2d9856d23452c2e0ae81c9161616545c251a584ea00ca8d1c5ff1fa146861538624a33f1b8c384519d8f4619828bdc3b703ed426e0e8817884bb09743864d9b834a366a6cfc1f12135366e8bd80ae8ac3395401f8e5502363b540d680af0e5a3d543b187270fb61ccc6cd8d9f233a15828cdc09d233602828cec11b1daa39540d680af0e4e1ccc8c647f3839a05e42c4d053042915860eb85cf230a17142e380cb042a085c2d9806100be11f41ef85610f361fcc2c45115839a44540bc519b85a6043a8ccc029050d465e8c282150ec61ce28cac04d013a0284162810ea32701dc1e85191839a031a8c7c119025d46360319184a317031c79480aea313181431050c184a643028c3c733230b075c0635183822a063a8c0c15d149d45fe02d8082a2fb1ca47ec517b8e561c7c843517985c20b9414b8489066145de02580f5017945d67d790f0a2e71d1439651718c1e141a8b7c2ed016145b612c85e4a2d716042b6859e8137013404d516986460b828b3c1df019545960588faf09cd458e39480b0a2c31a841d1515f8d3e0ea28aec119033620028adc02d022a0a041c98132a29314348a451598f2e200a8abc60d0c35095612a860d0bc945560168284a28b0bb415691451e71454e17682ad22a3401c8458ffca29f05bc125482b899a20aa8a6c1e701bd452e2d2867ea293133c41551478e4e40022b7c19b0add45168459006905706cc2ba882aa28715d409751419e523cb20b2c04f02c944fe39480b2a27b1764385513b803e13c289cc727016944de38587090d7e1baa89ac0db043e037a899c48d0d961baa898c4cd014e1f7a40ec81d076544be06c806f07a144b612c82e4a2570464894c7350ea62002893c7570a3944963ef875b02f1448e1f583a4a24315ec2be867ea23f1f0c88ed01d015d446e244907ca21315d42725101a20222223d6c051061a02ea04dc2cd01350af6023910882cb01b404e411b82ca395415e8e8d01c61eb47b68eff099a046c0f38eb70156072c88cc51d0eae2222888c2cb07e944362ec85a2911304640cf81788f5b046c15e8e8d03ce3adc05581651caa038c0e58221221a1d6c88c8eb701561d5c3ac87711ece0ba418183071dea3ba4022851d22221eb41a388888f5b006c855826c857b046c0e581651caa1eb407a8e0d21ae1cd405482bd1dfe) (q (ReplayFast.packedGroup 6 0x298a9afc52f00654d7690a85449e030c0c78041d380be074c063506d803e41b29adc73b106619229acc04d21813d06082804b1e814d5e29d8ff0a6ab202c39e80c6a6a714ec2ab5351805a06329a7c1570b9609229a6c39715794d2e02d85492693483c042534780ce157a790c04b1e414d160c7802d05bd4d0e18d8f5f9ebe02ca9a0c735267f1ca4936533d837e0c3c05d41e5823a07940c4533b87d60e8299cc309266f06fc05d5335860a3dea417c0d901b6072c18a882ea66749d4936464b8a7e1fa43f088330fb6171c2e181cb0b02037c28483150c0a192a998c0df045a036a997c5cd0a954cb636d8fdea6570c9c06e852b05c54ca61c284770f354c9e149860b8bba182a992c6510a954c8e20382e2a64314d48444f0181ca0c9c78080bf003e008c86580da9e030c9c28f852521ea3c0298fc53701fe3d9297dc04b01f214ec92792faa63b06640bc531b80964bba98cc1af0b9e427a98bc04b06123c8298ac1ab01694c4e3a08634a62300f428884e49d1b41447469286a61f14d427651ef8fb61ccc2e7918503ae01648f7530d84a6101c17244fd80ba13f2985c2f501614c2606c824900de01c425953078baa1572982c6670afd4c0e2ea86590e154c063098558a5ff17542d152fd8baa155a97dc53701f2155a88ec5b5223a1ffa97cc1070ab94bde33c866725ee14d42bf52f78cf2199c2f084f10afd4bd62ff84f0a5e73ecc0575295a52a02ca978c537214d45c603b9170a32701d48c952ef8a7213ba976c09907e605ca975cf0d0e4d4ba629d858ea5cf168c2cc81491eb618941db809902e513d602984f4a443488404152e590261662971c2c705054b8615992df9f2a1aca96ed05d06254b6e3f38546a5b30d841704fc79f8e02ba96bc0730a7e140a96ac5110a8d466600f9198a5a7197431252d18caa1522967c051060e02fa966c2f701694ace34386b2984b046401f92b302f9308660e80c7199d307e1cb8d64983b33540ef8cce982330446128c1d082a3082608cc11183e10846094c11883610b460852cb9dfa0bcc77b52c9828a07f20a1c147028600ca963c511007a020a962c30902354b0e02180b0a583343c02d8caea57f1ee42724f0d9e4e1ccc78652bd8e521f8c2a44da19b42210a7a8c4e71ea209c295dc05b00c6372295cc1191c294ade0a68032a56b094c0268286a5671d5c39680b4a5631a841d352a3a546392276ec2fd05f63b727c6c46f06760a447c652af86760a447b84c758b7631d2956c1df1d214aae17a82ef05e639028f6c68923d94aa6031805b1c094a9e02d8084a54b14c429180c300460b92951c2f91c7d322e03a850498bf016c91e4713899a1c4a629cc8b18be108462952a1a252459a94fd0af01414a7632b854a9f6f016c7db8726a5370bd43298636a533012c07a809ca52f06cc93692959eae16ca949d2730a164a463f187bb0d9d1df63be8774a51f065417a80b2a4e31ca43999271015d4a3629b8558a5171494173414f829e051404e52898086488a943c09d013e0a5c8e052859eaa16e2941c53d0aad3f7e7ef80b4a5030c9c25d837aa4ff018c27d527d809e20da93dc6db0b6d49e63fd85b68f571eac3ff52778eb61ffa93acfc50a9520ee01b805b219a031c7fe808308f604ec19a8291107549ce2859212a4e30004063526f8a4a148c203818d005a0b92936c03f24d706cc057526980ba13ea933cfcb09c9499602180aea4c7133402181b324c31cc405751c782ba064c08c812f0e7e1ccc8e34f8d87ba3e3292fc4070319497634286b0a4b701fc7cb429b80663f8414d83d09f1b0adc361cf8d0949058e09d820902c51b0636086c30a65496611280d303f5495e2858546a4ab1af47de5253890241f2928c0730a7e036a927c06d0a06165404e524d88e61282925c4710941492629a9046a48f11747e6441182fe1042922c47124870f8435992419f3612822cec5d90b3948fe32b90a2a47b152490b8f42a47703fc06052398a7613b42778613003e141291bc0a903be43bc063523581f6030285dc05504a617fc85d5233808248c617d80b0a45f17342a350b5901a42d2905d20b214548b624986eaa4571d2c40f86369ecb01447b2478f8ef61e3a914c6b31f36127a913c1910b69421e01c9086a44b00dc911c1ad015d48869078546a43f05bc0b383d0a43b147490dcf550b6148667db87e0a42f1cf43f552158e961f82909c5d30a8d48463b98828a41f1c943f5520d80ba366e01b8d9aa4171f243f252099f8a02c2892c1192249481e1a580cb240b1ccc3bf52038f0a0d427ffc02701413b562f38ffe83b703dc3d6415f8d3e076a08dc15f023606a476a5201a1da1da28ffc00f010947f6893817c8f23143401e8790a3f745642e251f98d8a41f28fbc2ef21f615828f3cf5104d93c0607283031e013d1e39280849e030c9c05f80db0a4a00a417047919e8e17c43c84eff8e4a1f7a77ac0490be213a275bc063018d38362c685029b431e741fd4d9d879607ea0edc27d0745057e0ed815f1c1a36846ce804b01c2479c8df8eb69d1b403c247905083b7076c77f811b1daa3a3477a851f0aea075c8d385cf239e1fd402c80630fb63c048f7c5c50b02140a77ace8d03b63bfc08d8ed523de3bd40eb8575234e1fd439991f58636032a8f9c0b705c147c62979074a3df057c5a48e0c906f) (ReplayFast.packedGroup 6 0x37baa4fc657293b17449c091ab8fd21f8441987db0c8e0c548d590c8a91301cc26b830700a2094ca448032a9370c1c028825320ea0b2c2078285293317f433f5497891607daa4ac5f105de18d2a48c1131b8636fc92886532925523e29f80730a0a181428185811d1a523c71a86512922524e18a9480a92338d42e886510a7e40440e593810fc21f6c2e2548fa91a195c29f8e8d00e614143078605099a523c77a85610ada207c41387dd0fd2191c18a90112702152c2e585a30e9605c40558d9f1c49523e29f8e8d00e6141430285030b0238cc2e893810fd21f8441987db0c8e0c548d59010a91b01cc29f85030b16163474685050c1e0134166883f014204840b88d9f21024042a45cfbf0ac1522686482df290f122c0c281f69d1b019c070804b1d1952163a09380a09b01347234c2d9866164461647b5835e173c98c87b52099520e3ee877ea903191ca2c9380a8ff019c0268fe0a34b09fc8d2515580424552a3ec38b071e0a22284c6ad0d5e01cc284547b83ce062aa3cc0ef065607b406b54778d9e417c4445209a4121522a3ac5110a1637caa39c6ad0a1151c60d691a6a8df3f6c6f4417b83a205eaa36c391071a0632a35cd2d0a1620dc75354698a161522a33c655265d4e5e2eb9396a8cb17542aa54638d3e3f328a5c5a7229551860cd80aea2370b9488d82e0a8bf00b40c3545da4ea02baa2dc02500620a02897c69f07452dce7eb912e96df1abc0a883d088d3118c0bf846896b72dcc5b7864116b551663ee87e0a8af14f441e545589ce3f2e7e5922ea8a73f149c051e78092479a996c2fd26594abe1ee92aea22b066488a5101808e44023f9c1990fe541de05590768e0f02ac38353d7868e4f5a612c19b184949163419244a37706648dd48558ca621527f4c0a71fd150c601c94309fbb00ec7ee542d85fa50b29f1c68b27c54c5634286b2a4b300dc98a51c78072471a76ec2f51db942d607790b4a47314d491c4387891e4962127c387049d43c602390f083f30e0c0fc53fd8a6a4ff29e7c3db279d40ae071902aa67b03ec99e530d860a4c3298bc0f9262d42ee17f90baa47714dc91d525588f249529e0c19f098142a685484e6a5df113c9e0516d80a64bba27ac53909e9189e313916ca5630fb495852478d36491aa28c82d0c91513ea268548871301b41c4544d9f96139aa25c48b028a07eaa24c4830661511e3298646a88b0b3405154438c82171aa20c5590aaa175c0844f31820a3cea1c4c04d1e6105f61c4838502f94f2602693c8a2eb010c8ba926ca87f1ca4a1ec7e3265d50ee0278fcf0b260282a1cc7430ff216caa1bc5751de950d629c8f64a867174c2d94fd380a63f4aa18c38907060574096542f8a72411a7eec38707063f72a16c385070606dc36d8438a8574a4490954298a1e13f22b0c2ef0ac1509e7e58544a3d706a48f5440583761012a12c30108060c9416f542388060b8a82dc0ed20b550862e79296a83f15ec2c74f31820a3cc2066c3150199507618d8f62a83707245315419a3820282a0bc2f5282b4e047e293b4a827019c0748faca82307b484b540f809e3ceaa06c53b0a05502e42387a0a81300c417054078a163d4a978c0f925e15016025830301ee02ea8ecc1890a5203628d7c05b230940f626c903c9fb7064c8d747498ba6144401e857502ba06a47ed87250e924762a01c15d231f064c8c7540180ba421a989d31321454ffe01d82ad26914ff629d8558a7f7405c2d953f98bce3cda9fbc5ff26414fd61568a84a7e7164428053f18b22140a9f7c5e709d94b6e2d98f5525b52c1e0ae8b06a7db013c27751e7a3ce139a9f5c06d1f594d560eb85cf26a93d1e7a387c2a68f19742ae519785da02d284fc1d7232d416e033905b250e4d1a846c5cd0e961fd484f497192e242329f4c6a11f994f9e34293e587ca1aca9f1c43304ce0e629f0c3e725654f7e1f286b4a7bb05440fe53db8f3a3e029ecc79d0f114f5e1ee92298d1248a29eac07f056d4f4e34186b2a7a30a4415953cf8d120e629e6c69b07454f2e0a281f2a7930b1414253c78d763ef27dbcfb721c5459e90b91669f5f010c9188faf1de9490e3419242a78b0fac34f827b074d4f0e08c81348d870f7436182b2a7831a847c953bf8e3e02029dec0111e854eee4508032a057079c0dc902b017a009c28f80d8a50f123c943414f813e053c84b4f2181f23c829dcc2a106614d569aa85c4a76f1cf440553b5835a02ca164c04d07360b2414053b386960f741a653b185d641ea9d7c04d059a05b405087d50b4601a49d6c5650b1d4eae17893a9836e02ca8b7c04122dd4e9e15d93a58c1e3de29d1c3d12102100c16f53a1855a0bb41a8539f83ce06ec9cec407030d4e6e0398032a7330e6c1658280a72f03c4941539584860c6c9c753938e664e463f0932ea25744ac868538fa40a0d2a9c6c0fd27170c24060537b80a24dea9c4c30901854e160ef9384a70f14dc07e80bca70b1cd49c1c75311114e062e9854aa6ff039c812537d80a20c4405f537b8622030a9bcc05d0a1e421a797c1a91e5d4dde1f982d6a6eb14f429b92fca69301742879348a6e714fc03988530a064dc60e585810b894dbe2eb8556a6db0f2c16b5349a692428a9b5c3ed07414da68be87e2a6cf0ba47bd464b80e6192a9add35b1e854d9620682dea6c720842da53618606)))) (q (q (ReplayFast.packedGroup 6 0x330a284c53f0a1111a612684691a02363c82782cd1afa2c662f88b130f8243c2589c8270ac111a635786ad00ce141c3378663077a13742858cf91b0e038482782cd0c0635d41d385f105de2adc550839706123662126cb130f82209c58c824d08d240446c58cc70a1a36d426b80731fc215840288d78a02311a41268b1916261efc7aa87b9202252227c2cf850a1a15847775143833200f40ae8119228552461799084a9131334a6b850d1bea2c6ca6f8de8a8eb4c6408d546b89be16da808c46916322c4c3dc87c1104e4044266946b1d9e3b8c2f88b1b29663ac2a35c4cd0ac23b1c58d8ea92052526408d50118a7e01cc282860d0a0616342c594889f0b15846ff4469849a2c64a5a8cfd08d109367c2904f16320b3458987c1104e09346c585611af109367c2904f16320b3416080670096038404e83f3054e09347464f859632393c58987c1104e3e142b08e469f0b33f471e901129592c6658987bd0fca14442858b191f0a51d4a4d8e049f0b2c647c2851116261ef43f287c1104e01cc29f85030a0a51ac306949129b637b2a48c6570b1a162ca448561270237aaa35c53f00e61414302949096333e1458c946b1632142c58987bd0fca13747d18e4d2937195c9c04b198a7e3e147468b1316321ef43f2949b1c6a536e3289380a9371ef43f287c1104e195c9c085611c652c667c2948c9627137458c83c3076a0f04335867b1f0a33f46c58d5f2936331c2868db509ae01cc7f080511af2180c16b8173055a17c40ae8b12a937413c16694371af13e16288850b1f0a32cc6538c9b197e195c26b80731fc201449c08caf29161f8a7c2c67b0cd613740338f8519ea0384025904f1fc20b346b98603256b17c44514f8580ce135ca3f8fe10096339466d8ce10cae17c417794851e6d2c6658c949b256a3e14a5a522b8ca648aa8aac28b22a93e16a6d84dd29c21434a1b8f84a9c350dc77754dfa6325376814811aa9b7535c2868df500a2011c2e794cd0aea43c40d480130b66179c3fc8253060e1d0c14483930269536600b8134a9af3b6c70991e1807a13340ae85cf0aea06a48f085b2a9a306642d954bb9c0e143477d54b59b96143472d52b5a936019c95a80e10096413c746809d054e0b0416682d5049b147c29580bf05d203840338169238252ec26694d1049a52d4767424da982093484082e70916035aa6acf271fb5534e05591f6a9a33aa4a578ec6a99f0c1408d52b5a93638f495a94ada95a38c28fbc4cd23ed52b605584cd29594ad6a4d9011286e391a808ce4f1c7a019c02682cd0142055c0b881690ca6094c840948f02360bcc24d81a7256a1d7c416821b042616fc0e58645202218142958f7905ce10348e052b5808e3efc04586350bce137c95a8393026d523e129948ea99b21242c2c5cf035215d42c24015903e00543a554cb85be0344019428b85760a2aa64d3810e0e1f82a63c7e92701530e08e818ea937142c2888b1909ba1334a4d8f7f28ea381432b93810fc2530c58d8de6a98b15b40ab859ea987195c9c087e3202e40a498c8e0aa9372c64a4d946b81c2012c746851f017e0ba4295904f05aa0b3416082a700ce027428584cd02d24704a5d946b1d9a52bc757546b80ce142c32b908101ae122c173824d298251ac76254c1809217c42b0921104d951ae266946b297f4e04a5ecb1b0fc152ee02580e1237d526e2858b1909ba3e8c726865727021f8c3a9949b1fb638baa4dce4d0cae4e043f587670fc63efc2e88067293614ac2b08e45009a0b3498680a11ca6055c24d81a70435526e72680670ac2391402682cd04a602840ab816902e2420480881cb042a069c729948f880e0c1416f4b19a91e2c64a4d846891bf014412988dea9731d4c7ed475182ba3f6c0c981190ea152de2ba85b2a93714fc03985050c1a140c266949b1d9e16342c594891dc617c4a5994b5a95e3ac2a59d02902360be498c86db213152ae411871f0eda09b40079034a93f07442e2549b8a7e01cc282860d0a061604266858d0b165224a4d94ab007a52cca5a82ad0be20bbca4f54b59d5202ac0e891faa967133474f94a91d8d52c675494af815652b63ef875b1fb552ae2668dff1bd252a62b094a79636207aa4dc4cd293600f4814811b05e6526476382ad0be2527e2b0881f10461d2ca4ec76d002a09b2a4cc2f30ca63f9a952d49906a13f9e98c86db1fcd40a61848407037a49bc95290290185526ea1b8dfea9333efc3c051c9835247228fdc5cf23f511a629f80730a0a18343028503022638f4727885324a2194c0a88315065e42042c581f70c8e20b441a8fbf0f0e158472382cb08d20ba4179811b261a0e6c3149499050511a631b834d0da6125424d811b060a0e6c2344b19a91e14fc7468e4f0ca638f403d80730a0a183c30284f7099a523472385f10ac2207c3ee8647062a0c5c18c9011163638c46cf85190f961f4c4268b18963702ac3a54b1999f633fc1e981710f261ad40ac8b1b0c262c62a47c53f00e6141430285030b021444a479491293e37b4328949ca91301cc26b830700a2094ca44803321020b2c14285fd0cfe0484314949aa93f1444a4f54a1880e119aa4fc0730a7e140c28286050b02163432b949f294237ac2b094a5904e528e3f4932ea9430c1c028825329120c548408647059620b414282811f7e179c1cd863505e6) (q (ReplayFast.packedGroup 6 0x161c07184e5100e1334a948cfb2976362c6c78eb109ae01cc29f85030a0a214c928858d0b160a840f68b1b11be487c3dc8ee31dea33fe2b6910c99f70934272828b2a52161c071880719f637a428686531d7a135c039853f0a061414928858d0b16181418a88df0c8e3aa4a45882c99f70934272828b2a52038c40384cd19fe007c0288f8519f533fe2668cfe9f0b14fc28292510c0a0c5432980ab240133fe071933902360bcc055951499f71334a538f849627014499b428b89ca201c1268e4f051638c40f38653162652d4039951f2192181418a8647105a3efc2b095491c8d2c4e04d95251c8d0a2e32984cd051652a4723428b8156340467e84dd099a026ca5a80730a7e547c28186050c1e16342c595470ed20c5441980df01b64cc432281ed16de08ac11286e305160fd42d187050d3615fa2c3d1d920551396403824d09ca55342c3805123b23aa42f68eb08b0f553412684e501c6201c81585871d611f2658d87b88c13545c08d46078bb23fea2f6cf5316261f022c3c65329363aa499b95268b0743ac36744e5900e093472785830b0e0c542f686532936391c0268dcb09ca550a2f6c587062a079c71880ab09ca47dc8268dca8b0f007c01085ed01be035c29485872a9d17b60e581e728ee38c22c3c0e91b965514a698e5a8b07201c727824d2826372caa5831509ca38c42c18027273e549a2c1c807049a393ca098dcb0ca6526c72395372a960c542728e3103ce03642959521261a046a272c653007a33ec67f84cd01562c6caa387990f2e480438d87b91cb61f2441686090c0e1394273805d24d219242b685ed0b02160c2c386e70dca19842ce879b02ae0abc043554b849a201c72795372a96037406b8529004e5534aa7ce31031206eca93554d899a2c6ca98554b900e393c12694131b9600f4a9b92511cb6194ca4d8e471a0233f426681ed03d6079c1458e3101562c6c3cb87b90f8e139493484fd0ada1604302954b00e23de2aa5c1ed243e1672a9bc8071c9e194ca4d8e47049a504c6e5953700e6551418a80d32a8e38c4a8f86050c8e20b47df9549aa82524408d554780e6133405592010c0a547aaa2c53f00e600f426690c92662079c1128e3116361ee483384e4aa6f201c72786532936391c12694131b96396ca9b80d329a6550e71895272a834c34203953d837614c40c55537900e393c1268e5b0ca6526c72395371c62523ca935537a826534c6e555278236548632986cf1ed25242a69c05d007a13340558b1b0f2e1c6c3dc87c701061394a909268900f093426695272a161444285880701c654dc00f804b23b238146f0951f24a202aca69553781c640aca098de11c0a02ac039853f24a21414a69c3150c0a194490048078a1614440718807009601448ec94d30b9a4dcc4018fbf2a6e15846ef54d39bce534c6fe5277aa6649dc44448078a161444071902b2826195ca9e80730a7e214c92885030a0a072c18a85810c0a17342e290ed100d54fe0558796aa7b13346f385cd16361fd4a995513aa2616d2a9dcfe50c7553a632894e895af15d456b502d82de40b2a9ac5cd2a6a1b3aa9cc1cb10a554de80b9532a3b3007c01080e303ce06e48ec55358f7e3d54a99c575033e16ca816c5d9205954c63dc86cea66f0c4499b51fd823247f2a97c2f32a5b1b6c31d552b8fc648baa94c04b2825549e126950b0a22142ca938ce719ca370ca6b8e4caa4f144428586572a4e01cc29f85030a0a16342c5860d0c1e54a464d85090cae133499787e30fc23efc58d9491292a36f46e28dc109663fcc0dd8407060a119aa94c53f00e6140c2c6850901d205b48048fbb0146072c0f681e7212e338466a85f12201549e26e8f7f00ce05b47dd8e452a4b17c417782bca9af03a40b680a310a6494416a94d6aa4315b4a9052278db6489a4fdc5d913f5548e36d81a30b69544632b9510aa4316040ab859caa3f14fc282551d85d218daa89c6d30e09535e0f59080a3ff1a7c1d2409b81d2019c0b6809a849b0934a8991ff29ad546e8148eb0a3ff47fc8f58ecea3ff47ac26686cf0f821ee4413865329222c6c08d90291d3d1fde2e79319035e1fda82ac1d120aa3f6a83fc79720fd479e01e8f530be20bbc15687c323ce1c948ff51dd807a0574367857503524772a8cc2f31fcd545e17995158db648aaa6bd51329ad1eae3d5843aaa270934a855511a5221522a87c7e5245d4a16367857503524a143df550d879605caa85d291245d54268148ea6aa0f0ab40fc55058a4a40e2a7ac05d29e9540e0cc909aaa03181428254ff8bce3fb602883071fd953f636d900c8e1b048c38654fb8cae526aa7cc059210d53de129830507360a22a7ad0a30fca1c7c84354f38e32210a8acc0ab22b2527aa78c4531865535ea6b8e3c9f7701347dd512581564492a77c48508a61322a76c2cd209d53ae21681f8a9d317c485454e7823a00caa72cf950569538e1c5838f050d538613b83eb08b20e82a6bc24d23d54016802834a84333e5435a4159832216ca0a0c49703b2085c093821880cb045c03281590b0e0502a59c6e30e05521e0a283d0a0f70bcc83d414b8296521aa56c6e30c91526e02485f105de42a287cc1cb21f152260168280a0231f849c04d9988d2432424284930e0911a624884830e09093612684690a12330e6618ccb0a1a36e2661c5110a16) (ReplayFast.packedGroup 6 0xdf40fb8453087e0632b07c6510cb62db40758067281e583c16986250bce06cc40a561784ca07e2b07c2fd05f63b92aedc39704dd566e01f80451c853cee3a0957896db2db479d959b05a6413aacdc4dd203e46b4acd8ce119c603acb0792512bb60292aebc65b226d3cee09e94571e022db4acd8f3b235a391a79dd5d701d6019c79d55d796da566c01a804d1c6619442a687e30f76575c2734b6d9e0204f4a2b82d316d958367e58f5296db03acb0680a302e205a4033809f0046096cacd84dd107a0c9c41890cb0a56035c7d183012b520b9c337936b2266122c1e881f7054a05fcb0b850b16da046ab0bce5316db17c41cb81a716b6184c5b6560dab3658340758f3d21960ba4a74c04929d1335e66b8cd507a1585602695d0ac271d4c40185c6ac231ef4274560f9c8e142c722560da3d638f2b05c59701450cae03380eb0656035c242837cab130c9cac455ab83ce56aaae4d5c924e558260a281f6a19720f419390caab37515cacd501fa03e0ca4075853d235a0b4c32e80a30cde157484885952ab1581600b826eab370c9cb02466f8d5a198c337959aac0b03acb0280671e7a036c295960786020b82b02c0eb064e196c0d982d300860de417486250bce02d4397872d104e3d54abc9549023551dea31828085730b0c15c83d0a6cb0c949b24857839a215c98e534f8d9e1efc7aa87450aea51dc08c953303964d3c097540d80da5032b01c1050ab9580608f818cabff101c0c755fda162446aafdc53b0aa957e6ae595f780d64242afac1ad036e39baaf9c1d11cd1347e68e8d1f0cfd57c6302862286d30da41af82e0abdf010c05887290fc61c9c3e2873324ff49fc2a355ed8e661f1493f55eb84ae0b9aaf4c2df0c52494aaf3c5e7297557960e6931cabc714c417255e19f36129aaefc5e726b149fe93f95dd8b7a3adaaedc32906564702aeccd0f1e5a35caaebc5e72ba9569e18595a6abab0b4cad955d3897a1c2aae8c38b071e0a02ad3c4bd2b4d573e32f9306ab9b0c942548374ab971ab431155c99f8a4a22ae3cf2d2b8b0c54adc55c381e6555a9a8c40726460b7c2989350aadf0c9cab74ffb87163feaae0c65d0ab156fe15394baab7b0b1c19395b8ab771f1439355b98cb656c2adbc65b0c3956d619390c8ab67196c31255b1897a0dda145c28b1fb156be32d84bd06f556b60f3818eab5706ec12055a9871a0e3c17355a7858e196c1bf52e187ca4b82ad2c64710661fa491755a3864e4312ad0c3c50c21567e07790b509760c9c1ba5537aa6e40027d3c4671f4e1182acec7bf0e8a04daacdc6030c41566609e8df8ab2f1474acacf550b6d564e0368506ab2317dc3068626a6b30b149ac558f85720c8c1ba558d8362046aac5c38b071a1182ac4c30106e9561e17f82e4ab0b179c7f750c18bce4302ac1c4bb2add45962f39164ab0304041628840aaff1aac384557d86f60c9489b557b8ca218daabcc6510c69452e8a5818eaaef0b1c32d88df22e955d63289338a4cf499c2a4532d836e4cb2931c0a724c555ce3a5872724d955c6ab686970c495456a8a8822aadf0c041bd556d8c4a188c2f08602aad70bfc1bb5569898e559e384870b2acb1afc24886eaaac717c431c55618cb6557e2ed92f8aabb149c290855aaab717f42fb867eaab301cc28155578cb24c1aaaac6a50d4e1912a5dc6590c49500636985a90e16125410d507985ce410483c515b8042456a854c651215144e632892089acf066c58d913899f7173c2da424d849a33ec6b38d8b1b1e5004aaa94bb05d20bec17e8ee302364026129853f00e6547c30785030b1a4022a46c043014e1334a46555599f6359c1268f851d9d5006a008cfb1ace0934a5d82fb05fa3b8c08d91d92aa73ac4930c043014e13340cd9260a80333ec6b38ecf049a52ec17482fb05fa3b8c08d82531b1e362c0218fd9034a1cac38f87432802019c0268fbb059a0b24140815702d20e4c840812d291e046475855518be245d2a5dc4cd049a029c021948ca8033beca5d94011c0d553e30286452a9b1b8c382554b8bb21c22aa4c57524f5551e25f81bb0489551603993372a3d3ce62868f388e1b1c3404155438f2e1e02a9bc72b2a2b1ef487852f39e6e44c6414901d2615359e126804322624c2a0cac19525e6359a888c58f0b3d3e167ec872d1eaa47226b3c195213533ee1268043099a33ec288850b2a2a359c70280730a7e140c282860f0b1a18147c291112927029ca46c731016144466598cb505d20bec17e8df71c02094c804d3a3073612dc0b791109f0b194405681131bda524c9284d67aa2a093426680672a6e14fc28485030a0a1634a46809b282603a40b690090046494405181cb03da079c15082d5212e359c7c2548d849a5454266953721be142402180b105f64a246a2948d1d7d54dea8a8cfb0a160934328953701363b842f882fb057954de328850b29523b32a8ac6572a2954aea5a8726aa4f1a5c3015515849a010ca69d43f261552d63ed9372a9534da49c0539fa87e02c299cd2150a914cde3028646a3fb18a417051d983ce5502826c7292a5540ae90f82449ff70fa41e84d67814e0ba417d8edd1ace35947eb90090a560b941fb84071d42066c8fe4f85902234ba795c5d9097e092267dc82b0499237e2f38624900f0b3431244e5809a3caa145c7290fc6484a126c24d0516))) (q (ReplayFast.packedGroup 6 0x224153941309cd0c8612e8321073a396c78195511ddd11f62f89536873b03ac190839d1c2258b46ff439d873a478472c439d89ae03ac190805700e63f8401b81a5015e1c9c3ed839d0cb612f4039853f0a12547c30695590b02162c2e78ff32966170a1cec037034a02bc3968f5528e90c86190830b2b790c8608d82c704ba0c8472d8f0305fa504ca9b432186420b1c32d832704a6431417f95e906ed0c86039850902360b1c19082e905fa33f4193959128ae43249d28d9f05060e7433f43218236069c1638333064e094c17f945706420b7a1cec53f0b165562141c39d0bfa0a0a190c38d04b60314284807321924e942088d9f22660f4c5968b4116b20a4423e83210efa0acab21c7090dd219fab20c4c3226d58fe36d957b104e1fa4851563da18218cab1ac2fb227158c63289312ac5f179c30295b7854e56dab14c2c72ba105ee893817aac270c3c7b356118a1e37c2af0c56d22d90976780825ca8af0c9c129840f05bd4296369870084bb4294a2b80eb1b9638f412e8b0b1cb1097685d825ca8af0974abb9456a90b5844395545798d2097485290bb1db1429690690a504ba515c07590bb1b8d515e84390a504ba42ec71c480f8e32203c2f950a5a14a49666268fd8a14b097407590a5217637c2852c25d217600dc287865122720bf48528ed103360c9ca478e9aa18717fc312425d84ba137492c90c2a5cf017428587e30fc21f943dd87c50e3e139ca1480850bce1814153861ca4b30974906c50b2a1525e6285882a84bb09744bc8e471d8e31a605391071fb125e607589791b8200fc6f581a5015e31363948b098fc6536a4bcc50f00ba41345848e328ccf00dc89c425d92f209748438c4d05f6143c3334c4da10e143c906866789ee194432d8c691c6e199c1cb8c4c98d3104c19984bd18e631a41f095e10d69483601d84cf2925421e287805d1613421c287963484bb097471e82fb1c7a178e870900084bb25e490684f704ba05742f18b08a1eb13b4279852521e9178e67e8d01097a196c973857b0bc617d48908ff30e061b1ca2b45e38cb613dc312861b057e18442f184cf24b14b9e97384ef0a4a515e26794af2c514b9e267802324b352bc71883270602101c16f4b5b81be0d7406c4b0999fa196c333865b02360e5c0e481a90db62dc41938b5b0dde1afc3708f730d2e4b9cb1844eb83a2584c7ed425da41a25e4584815d0076017412e82e9064e4894395871f01020a9cadc425d82ba0694053803b00ba133c05a87270e561f1438f874301020a9c12e811509aa13dc075865b2b96189431190910c0a0f2c1dc8071053a13fc0b980330b0213ac2cf4b0982ba069401d811b039258c417b839716120d5c92c872f0e4e1cac39687710f8a1c7c3a1876306f204dc00b856d04de179c27684f30a3e007c06f81cb042a172cb17466787521a7c3334979a41a25e4a2b466787520e841f5861d0cce0ee43084979899e03acb128c9f1b7e326c328948512f20ba419394bf1b7a58ee20393232c730b7c2928629004641c280dc40726460b7c295901a92f31944a638651104e20ccabd95790da6179c25e865b12f21c0aa42c6511b7e371417c86db290a55eab1bcff30e15567e3989000a307072c8c15457899e03ac6e594571be94836075959f1bf63bb4761920d1c8558d638f87e524254136287904d24d9567eacd80eb2c6a567c76c8e390ca2143cb1c559f81d6566cacf9634a41b143c906559fab3e58dab1cc2fb241158de02e920d1cb21944843920f0a91567e287959eac6b38446f88dc70ca23f6417d81a50e5e1ca47ef881510661f8c36985e7264a172c32d870112f325e430d5633854e4242b18c11b03920e5c532936b149d58be02e865b0b32168cb0dc58102ae13fc04091a98c0a0a9c31150c3ac36430cae180eb1bea143441591a8a187570c07590c31bfe14344158f011c8d430e78080eb2c5a143402e8f532186421ab16c5f11b9658ae17d9536ac5338c4193962786024c8ab0dd61b1d863b64079853d2c4a38e429b95c0ac4b029cb11c2fb2c43441c800561bab86586ab0fc30f037a48eab0ec0ab22312c26584936b1685586e780959f9dda133c72c9457814e0bec39893b4a827196c46f523187ca0aca8d6c6db0b7146a67808e3c96db1a6c1d440eba35a03aa1acc2ff2b3d0cae027941281d70d641958b6d246246a41958b6d01d635c285cc81f2af103ae5b680eb0a1236a42678067064e035c0f390b91a6946a61958b6d1aa646a4918cf0119e146a61958b6d28ae36c46b8804105a646a43f18729246146a635691a927014846908863486b303ac033940e86570cac03383592c3313540278fe086b30e2c5b6806701d635b4a2b8dad2c3233b40258fe11fc6194429380bf20a20c3c1ac8d91072e26f2b0ccb6d219636b2b07c1e701b24b36294818ea19717343289332a173011417d8d66a03f0104966480b8eb6202a41ec04f23820272195cf0106550de602281a7072e04b2195c13d01d60cac1748f3d21950cae075806705a63cf4051817102d242e4295832b064e581a195c0eb00ce503c5b6832b1c72407c72c86511fce3942195c0eb00ce503c80f8b6d2b36029c1958ed91dda069417d80b50e4e20f429f88491e050cae03380eb05a6028c04f80212c1e196c03380eb02e205a485c85290656470419480d706f2) (q (ReplayFast.packedGroup 6 0x61a56bcfb5051652cc6a78ad7194e532e288950a982f19ec335838b04b60e5c17c85f10c06305a56bcd4f009623f46ab850b01ee19ac33e857f15ad52ce8b68f170ada179c1818fd329660644a6586510c65532e4128f550b9a16e2a59c38d07161b4c36d8d49097a118a935c6db26993ed6528828b19b63ed46a794b324d5532617f91eaa967013c16991c51a8248cc397882705f65754a09c5e72af147161c7838b238949ae1458a5119b6341c653803724d61c9c39990cd062a1cbc413838f071a0b7c17483012af61b6c6a44fb599b6341c1df838f07860e341c88fb503f606cc93287271e1a34a4af1818e9f6b0ba466d8d07077e0f0c1c6839103f63ed469483010392061a8f5c2c52c2929461458a511e02336c0758ca723a706cc7e3d0e3189f1ca45e0c7e3162f1734992474f8e9e32ec2878da48e9f14443a74b0d8db62bc2528ca5105152b0eaf091a694a33c042a0808887f300fc7e3428b9a8a0a2c65983f919ca3f64393872d1e4e3d547ed8d2f14a2019cb0c91c91b0129463998d45077e0f0c1c683911a2207ec0eb818f1d6e14a48f78d8487f30fe41458cb30a8247821fccd45051632cc02588fd1b0a29441fc85cb077e0f0c68881fb03ae018c75b8735202e2b0c84f81290b652b0e1c683910322064c0c38d2e91fb0e3c1c884d711f90a2e6a2838f07220574145850f0a2236146c084d71586014c019805900e606a48ea8d10958735141fc85cb0516143c6c2815d00f6150467281131fb206943968763042a072c0eb88531a210a2e8f58d8115860a2c6724ac389aa057401c838f0722014c019805901062ad638f950e94f7019cb0c4a5187f235142a08a5114f604446598ac30b224b5c6c2850f0b2e0e2c55a4ac394f629442a08113196635141da83c3071645b46c0851102e62ad60ae8b1694f729446a2854114f62ad45618d81161a3f840258f8519c92c366a283bf07860e2c033806d1a2207ec6c281d70a162f02561d61922da019c0874ab58716135c26a89b11b0a142c6c04a7b94a215b453d4ab380da586253dc3f90b9635142a08ab30322066453d8d2e956735141df838f07860e2c1c885b30ffe40745598d11021e07ec0eb91cf0096246402c8032956703840338ce52c324a246c04a7b877e0f0c1c6839128da061c29881fb01a656a2528c3f91a8a19ac33e81a914a205746598a7b0ada15fcb0c805900ce473c6884a7b94f60efc1e1838d07160e4455985751b025864027806709de07ec291818e94a335140d485cb076a0f0c1c58a510b2e05cc55985751b02586402c8067213e344253dcd45077e0f0c1c58d2f03ee074453d43f99a8a2c3462783f90ba20efc1da84c9082633946a28ac308a60e2c55a8a9f05f607e45774ac3835a29b21fccd45189e3394586838d0716474ca0985d3035a2b0c55a8a6d08da1edc3d7879d07f251d60ba81c2a82717445654c4f989e35fc1df83b50992474e5868d45071a0e2c2e98ac3156a10545654a99860e2a62627cd450ba62c34335867d189e474c6c0857f0aea2b828e9cd45071e0e4426a8f6d00a600cc0de80591a5e046403391151a21313e5868d45076a0f0c659817302ba295a586cd450a820ed41c783c3071a0e442e98c4f23a60444659817303521d240ae8d81161a232c02980b72995474e0708d110096174c0d4941300b201b46c292931b0214e48e9545782324452a09c66b0cfa58647f08d810afe15d45084c4f9a8a174c2a0866b071e19f41c58391021e339408980672c323604ae48d8509ae51fc0198d65012a15fc2ba9175189e09945ff53a5816e07228f0c0672c3209346c051ada46646ae79195789edf0664a64400b80163ea26dbc51110551a5640f87f50c6a16cc2f3856d09e50c860d791ac8113097407583210ca236dc04494a91b9102266db825d01120c8492c865127021f8c3a98fdb1c5e1fac3b387e50e3e405c2e8803902ba33e40d491a719f63cbc10d856d0da6072c24a865b0d2a1c0c28f8529226613bc010818e9b6f0c842e893251b3701cc29f85050c0a55642c0865123552d6e2f386328aef3f643968763034a3dba190c25d01d60c846e58e13034a14fc7ec95590e4e1cb42c087db1eaa4c6467d85cf02361b4c2e186e30cb612f4381432183520c840ae8576961f1a7c33f457784ba396c29f95590b9e16042bb877d842a17143ed875c8aef072cada432181120c842bb46958cb61a522bbc25d1b6e13740d28fd90e561d0ca18872d1eaa1c9c053874b234e33ec269801109a215dc36a8d9b0e321f2c28946958d2a0164038963301011a5606f8b5b06524242190cfd90e4e029c1908fa91b350c8604481a51fb21cac3a194310072057426e825d0a261f3429f80730a0a18147ec872d0ec61cac3a1872f106640740d280a70b9e08540e580df062a193435286e50fbe134c00c84d1025e04b434a87ee81130c8432880eb01121df4a548dc68efb1944325d3810fc60e7680b91c881130c84328825d01121d24a548e5681130224328839d19da0574039853f0a125564282860f0c1a16342c585d12702192c371865b09861c0c3848ff30b2a072472881a7161d0e760ae80730a7e19447ec81a50e5e1cb439488330ec61f8c2a585cb0a0a18143238645062a1b8c86481cb0426125485f4089807a144432885490fc61eec3f2871f02ba) (ReplayFast.packedGroup 6 0xba432b8b0d1622341c99787e30fc21ca43998fd4962317449929369161b02e432b80cf19b6333ca879558959b21143594a8d8dd61c0204bc097012200ca528cf130c4509be01e92e6819f09bcaf180cf01720ccc5468d4f1b4a195c5288d19032e075c0318309018e364439d8785063641ea528cd4f00960ccc1df83b500ce03847f18fe1017e0c245284a8d84de578c05c83330a8219ec33b866b0cfa09345468d1f1612142ca7d8d0e951b19ec33580cf017209bcaf18a8d161a096c30183330a8209341df83b5032e0c242648acd15b7142ca7d4acd871a0e2c6ca85f10936312c62a8adb15992c361998541049a2b5c5848d7295af142c54cc0630cae2c42546c0b906661504126826f2bc6355c0cb850b060e53ec6a04a518992364424d888a84df09bc1848a5084df09bc528c0b906662a640cb426f8172033c1378a8d14a20ccc1df83b509920f0416b854105d22c3456b82ad1ada144412686571a1e4b04588c31b24792b5e1c6838b15122a2c20a8ad6961b36446b48ad58a2253ea528c333077e0ed426483c105ae19ec335838b194e32bc65b849b14a2180c5664a8d81721504067826f0666044456a80b7049a2a32583c42b17c12b5605c83330a822a640884a8d87860ed40b983c106660b5c6a78d6d19760ab45464a99876a0f0405c833304de0b5c0678541078609346a78d6d19760bbc156817302ba2c42137c051160e3f8454c830704dd2a6605c8333077e0ed456a84c9019e2c346a78d9109360bcc54c4b0d81720ccc2a0824d16130c1c0cb4b07871a47c256ac05104b6033c1c7838b0722104c56a803309ae1d3c4d881f914152b560288311071a09bc569c0bf159f149483a426f81720ccc2a0838f071a2cca067c54101720ccc13780ce957f06f4a594aaf8a1e53d2554c65726912a360d48b0684df31341848b7f00ce065e1e083bf071e0e3419882de819f02e41378333077e0ed42648c4d0a720f041c7838d16122a34067806706620b7c174865727021f8c7df828b0c69033e05c8531066615045bf830705b602e424d82e9076a0f0419982d715ae1504067811115520c6c65082ad1a1d033e32b849b189a19ec1e0838d071601cc30880cf15522abc55f8ad1159e10843218ad30dda2b52067c49b05d20ed41e0833305ae2b5c6268073161a133c1c68391019e02dc0c78197195e34b4a5e923e832f126c1c582ad1946065c1cb8b66961b32fc1568d72951b02e41378c4d0666150432b8b0d16fe0ba41838a8c96ff31341c7838d1ece2cce16f80d102212a3665b80b91ad22a34156803b06364d2468a80731b292c3632b8c4d06660f041df838f071a578c0338d951a2a0cc47ae82df0e6a0ba47df910e961302e41378333077e0ed42648c4d00b20e3c1c6907505ca0b9c17483151612195c54680671a2a40447a14a8d9ad202e402c83330a820f041da8cb705ae0ab401d8a8d06964d243c18d950e3e01cc0408d15040e481a584c38f071a0b9c18a82e505d241d4626805906660f041da849b16120b5c56b8b0d195e195c83d877f0f0a1ccc3f4923f1ae601cc7a18d0e961b126c1c7838d05ce0c5402c82ad0cae41ec3c0877f1f7e1ccc5868f4319412c361c6838f05ca0ba4173838b01a22944abc4b09862a3134af180671612576432b920520f52c2632b93b10f0a531a546c3bf076a13241c6839117aa2a345f680b70222033c5998187176e05dc6984adb883e02dc5bf4ad7871a0e2c5ea8f75016e2a32528ca8d04ca2aba137c26f20163502137d0ab01723524175865706660efc1da84c90db618dc411876d0cee19ac1c6838b0dc2304456b8f6d03220e5c5288017008a09ba56bc38b016e0e5c0da8b7094a30e5c02282eb0c6a208c3a195e102690a2e2f3904681730a2c5288ad701722e045848ccf05a647ac68780f70cf619f4335867724e2347c0518b0d1a32180c28585f115b52c3607b86771ece4c6c18785971ee634542e98b0c96132c2405c8b810e5248cca648d0ea4e3578c92c8cce989b13540298fe0970302e46268ccf230e343c65092710a2234648b6856d0ba606a4a1c80b91942313466785111a3205740d4916d0ada461c687803b025e04dc08c83971a062e040de8d14a4e332841c7839124261f8c3f287bb0e3e3d4c68c84d500a653e40195187861a0144b144c4d994200dc8c38c4d0161461e6db8d1905f642ec68751278fc649c43f04fa981523f643938bc58e663ea48c240b9a4b219ec3358bc5224e02e407b804b11fa47ac8c3805900c658647f08d730c064ad46d251eb861a47aa05cd115178a2e04893838f072258b40de964500b2018c02d8cbf196e135c019805300a202e465d8c17195d5916399838f071a0e440638f4303960c54b19d027031d58b688a8bc51702449c399838f071a328c02d8f43062a071418782de970352cc6518b810e9234ca5c0c6770cd60e341c58f6d1fa60c3c1b586e11a621b6c0d78b7d16e210545c05615a17a45b2aedc0452bb557a67b38f6d061e07125e2d50f178a1ccc8934bc58cf619ac1df867d07863adc06390d719ea016464d88fd2c320134676857f19c2180c2f8857503f62f12893c5d32b7944560e680a90232445498e8011224d578e02588fcabab02a43cb55bd8fc24c92aacc0cb20231ccc808550f83ae333aa59c3bf07860e341c88fb583f6))))) (q (q (q (ReplayFast.packedGroup 6 0x11dc7c043ab894e0eac25156c1847e1322b5fc40f20f12ff6156865517f95af6294852b0da15aee7cd91ecad734aac76e8e48ad6f01b40278165013e164c30a9592ad6b484c90b91849ed70934b3c8f6aad6740448c256b18a72429e07090a69e8b00ec1568f44ad5f013cb56c06d01414c0629b93008b1307442c4514f8bb2453ab36c5372cd94b1e1ef92c6906f41ec41b55cd86025732ac7c2ff2b1d5aae2678b1aa9df0884a77406583aa01923a8c0390ea159e6073967898ab03d462a4bb7837e2eda8e2c05523895aa623c928e85070b2c141527d94f649f2ac3c2532b0d4f4e1f293d2870f05141c34d5f8172357a3aac19f0ea95a9e0789556a5fb14f429b80e725f94be632e92f8ad4b17549a956a381fa555ab50c15d2c1d4e1e0dc9386ad3f46141ce8734a77f175408d52a18232067c95053018a76039c98091889e3f0ab401b916f1e3e1cac00793beabb315b4aec569d8ba65a6e02d81d7230a1ce43b18f2ea70b4e14868569990a6072c444875310064dcab4bc1e701de214ab4ac101281d5a4e0d48063239d53e6a7c8f5ca5ab17fc7e7521980b6486496a569181fe555ab47d1851e5248925e2c0a9178916267ed85d1032605742c4514f898a453ab46c6510c8d5a2e2e7952aad13094ca3b56878a1657bab42c0430a164822b41c06d059a17fc7fa8851a08e3f3c28f8850ad0301b4272567f81ea05b4a2254f58fc653d43f0567d81ea05b42bd809d2cf701a482b567981ca0932b3bc2a70bfe3fb28bfc549241e45fab3ac6d32ce7131c32d913cace31444a7452218a1e4882b37d0fb1e6d3f0679b8fc11eb959b607c8558acd70c1c79056698bf24482b33c53b101159962bd84eeacc7014c7a4536f8a6a4dbaafec2532bf959862c785a0acbf013c04e565d82061964841534f808e4d3a839c30520e5596e2ba81b3252959665518aa70c562a82b2bc1b31eb1407e0db901eacab010405845c38dc6170ab29c44105c959460d98f5eac9f3ab40ef8e82ac9b0f5c15a52c9891e4b22b25c0290046027a8a0d14122dd592605491f6ac8f123c1984b6f891e2dbab22c7d310993e9e1db84ab09123e9aa42c043290a02d2b16c2fb05ea3b7a88fc043223e13a2b14ce4b05de390a9c7d38f1e85583e0d491d4abbb077c4448f251d6d5766a3881ad239e1ffc000901d244556061848fd29f6700fc2b78fb328c155660d2883990723f62aa4c1d70b9a16cc3fa87ff1eaa1ccc3b387e70196085c19f932eaa8b04648dd551f8bce13d2a87c1b52a91427e0ae909eaa03093408654f98caa4042a7ac7530e66215aa63c06d0a0a185404f54b38e6a1f1c3f1927ea71706fc9c554538efe0d32a1cc65329214fd62e9865727024e6e3f1901729f94bae01b80b4a5cf06f49bd4f599eb202ca963c20724950ad61cc878f0569051e0a2814701b138ae0cf8e2aa56b036c24780d8a51f1af41fd414d8ad605340905271817236b2905d20b2851347e05c926324e247c49478cbb006e4ad439a87290162438c17e81911a3e364295ad1f124c64a3c65d920721994a3eac080b8a4e3498c8f88d18a40f0c54902c38f071a0bfc16f51f180aa0b1c8e24cff82ae33fa8f5c56d02694626039951ea21f577427d50ed8a224b4490b8242a1cb0ab47b1507b871e0e4426b939aa0af163c3ea4fd58ada355e0b6910c9a9304f405c4d4181d6093268fc38d071612ec1858460976f0e341c5830f176d340e39987250fca031c96392d50396055c2e590e4994f4bac9364c558a7206e48534b33871a0e445994c4b810616045eac1570fa92ede25d846097030cc4ad44b7f871a0e440f38b338376061a586c38d0722583a338c56d0537173494b40cf85d20c9c16f40b9853602e41998541161a09341c7838b05ea2ccc0678a7b1ada0134338872f104e0b34a0982868ce32c340678b3301720ccc2a0824d14f635b4a3f852d1a9e0a6c17a80b3251e0644a368d32819f02e414d82f5019e415c3f140cf819e02e4199854102260a6c17a8657161a19c426b807324a214fc2828fe1062a181401a80b121da1cba338c0b90cae2e0405c86570ce12cce05c8657053645bc39487e316fe2ccc338d23f0ce12cce5998b0d019e02e4199854116fe044c928829b22de1ca43f1865717034e046ab4b7f853602e41998541161a093453d8d4f0cae514c8b74b3381720a6c8b7872f1066096c32b8b0d0cf619ac18a8f63054e2ccc53d86032312191a599c0b90536195c18a8f63055a45bc39487e30ce34e04653429b81720ccc2a08b0d049a033c676865714f6326c338831516660a6c670803b055a0d2c9a4877f19ea1f74aa24b67aa02191a14dc5410172033c1998b0d049a33b432b8a7b02262d9c338831519b60c1414d8ce90fd21e1483d4b679666326c1c7838b15462d9c5bf8ce100aa0a225bfc33307820ed412d82ad05ae2a125b3c5ff0c324fd46704b33871e0e2c17482ef19c22c4602a85ff051119c658680cf01720ccc2a0824d19da29ec06780b90cae0ccc2a08b0d19b6044c64d9251155e33d214dc0cf01720ccc2a08b0d049a33b426a83bf076a19c41e1839128fe015464d829b247e01cc67a4b0d819e02e45868b110636333a588c0b91622341c17a8b330fc61ca4059928f032252cc6814b3381722c4432b93811a0d2c46586831b01712c3605c8333032e) (q (ReplayFast.packedGroup 6 0x2cac7fb936a92e35c042429703165606444b8818b26d614c47fb497197fe08f40c88ba512e25c142978525213e030c00f80232ded5c16595970305c6427e9b583ed02be2ffc37f82770c49409e8138eb303323b42813c1af03463a6a5ffc4b117fe5c04242970316560fb41d2869f0cd24fa481392ed0b32204c864909f2976043a84fc3ed074a1a7c7f6936aa04f4dac1f68173009a06441d2866927d2409c05e80bb0a42148c139818b174a5bdc03692e4a04f06448138e2a97ff0644b8084852e062cac11c8bff204f061c0c5802d204d2ffe9b58e2b172701445694ae983222e4c84f4a83836a046a53fcbff0b5e302253eca7f15d22a0c2dd8a7c95d316f42df8ae8ae030fb4b80570387da120cb80cffb0cc60e92b7bc3ed00664dac0268172ade3089c24281f6974b0fb45d2536f844e4dbaae4c42516995566472829111b952d681b912e84a309441424e2b836606d471553c985224b8296fc29124620f9434392de971309746f94b7584ba38ea579c6110c4112c632d84b095cb2d2c5ba8425171912c67e6869f0cc60e2c31284b11e0d29fe5798ae50b8229fa5c2c2ff206d2e0e5c18b890b522e129b7c48522a94cfe35584871ff50ac61f292df05614bc624186ad05423fea929ca47234945567da81f29f2b3f3c0b94ba5874a19a40904b79974a2de42128b4e96572cac9b54ef18b5e16b45084b938b5e16b45704b91a4621a0c7ca86b096570fb42408ef10992094c17f8e8096432c845958b910b822e7a595c5bf0b7a2e4a590cb23164216ec595432980e20ca406b50d9a13e29b42d48a6aa13f29d457185ab15e13de632986511df13bc69f483ed074a198c33484811de20b6413b8ffb047a3de4307909e9ef33de403b909f8b1e1662778c48107da0e94331869f071645547784ef385e60bd47284ef1844e08c41f683a50902198c7fd866524a619a411e93e9031214a42988f7b05420a7c75585989d931b6c0da857517193aae282858e9d030fb41d281730d3e4f22724c29701a6591a700c3f325da02649b6479f88de1e7a048d4b5267e380476480911de239247b681b91d5604640c885cd22da15b42d991b90fea3a043ed93732d563bca724ce49213e5bec779509f81223bc47008ec9267e427c08d853b26dd427e8658e488123427c08d96f701223804764933f10813eb6206818a812302447008ec9267e43640278faca1b34bc408d8ef121b239249f5c5cd2dcd4bc6700965d1d910246036806901224bc42c785651c02443476452f19c021f5476450d99c023b2499f90d91de23db462a81911d5604649788e8102da536c98d965f0ada15ec034858f237216842eb811aa37320042e691b8a1732c6c85c52f19c023b2486c832b1de143667008ec921b254a474050d99c023b24266804b01524fac978938703223aac08c90d8a7d702a408d8e011d92012c9f594db1de61b3c42487b8a9b705b40369298a7d73804764933f0a164fac779507987ee41e2700ce01296b046c84fd33f2aad3806a6d8ef1213e1d24700509fa9b63bc484f8e810ba64cfcaac8e492512572439394b51de5556684f8e8129b63bc499f804b106e4a4c77954dba9b6496472454db8ba64cfc8b5cf6705d242f678b85e72bd9427e85e909f1de6018c0d491cf22d64d5284fc1a90ba6536c700805b213d536e1ce8ef1267e059485ec15703520e7477885d303ae556410a8e490ebe45b480b90bca67f5bc4a6d8e4901c23a0407a8ec901f2046c99f8ef1073b0e74a21c1d70ba61cd43f188030196510c9c054dba67e498c778533fade2536c3f19017267e392407a931b1d925be62b695d98352469a99fd33f29b75bc4a6d8ec9020603d408d8e4902da19c488654dba9b63924b7c8e812de2013c0ff810f2bb2423aa6dd6f101f2536c08d56fd8352473ab7cd6f101c23924b7c933fa67e1f8ab7cd6f101da046c07494db1d915bc670096f11c925be408d8fc72de206cc72456f9ade25bf40ff81090a7a5be477896ff8a6a2022b7ecec92df23bc42eb96fd1de614ec83256fdade23924b7dd0e124d95be6b7892631c915bc670096f11de25be408d80e71d02016c05480fd1d9213348779184adf35bc477896f7a9963802b78d6f102365bd678b85e722da15b42e68159abda4c9417487e31fa6405c0ac56f39e7648bab78ce0101ce3a0402d80fd2d423b22b5ac50b2d695bbe29e8808addb072c86b477d835205740e5877cadd7016c9aa52918e7a46ba92bd29124ad5756aea8734add3012c07080bea4ff075c8fa4f1d8f721ef439987c50fca49fa5b7c27716dd1e7e19b8f1d0f3e127a569c30715a552162f89484adcf15d494b56e5872e0114b02d60502695b8e1cb8006adc30a5c19851ad8be246b2b6fc6a105114d3e0cf934e84e346ac059426b80760202003c271000e09aaacad59510492f4633286730c052efe5e78bbf0c822f42b6ec61b057e1842b6dc3c5076e0b5ab6cc30905c15b5e0708836adab1d2cade56b580c65ad2b69c79d2d513c968ae8f2521a1202e444880b0b895b4618481c4abdb3cec992522180ba48821fcc047015e57b41fc548585f65212b67c42d245157b6af68726ad9b00b40c756cb8146027cb64c06b23815b1e2d385a5216d5b160e5888884c70a4419a8262ad8719cc33a858f079618425b7c3eb2799129e14b8b6e8947) (ReplayFast.packedGroup 6 0x3ed4357809316412bf626a84db0c052b9604683ed1f120704226844f0096030c2928ae3887a41ca35ec0431f7213a213fc4d909aa15fa13ac27f04ea1a7c1c591a526be2b8c352c6d1207911461f68f8901190ac626a8602847b08f42cb81c1089a12f437b8b290d7a0ac42d78b2308a21ab43528c310c7a30aa352c5af15ca06a46a3445196462ca415885af0d7a07042568597089a3fec146845100f618bc3524af9a7a60f947ce4ae586860ce46028bdd25e218f460046a597ae30bc9e983e510961dec32982b688a308f457c42b18d7a1bdc0e084ad0b2e11441f6838b0562320c3528c031e3618f463c46a58382104c228859716520ac421e8c5b0dee2b92158c6bd0dee070421e845105622c9c63242b18d7a1bdc0e084ad047a11443528c950d0e2bf47fd86ad191e07042288c95089a30e404683ed1f124f140b9825b181e01ec1a1829305612bf60e08451192a113461c808d07da0a349e28173181e01ec1a18f968d4b1af459486f70dfe070425684bd164a210c0e084510c8218f457e86a5188a4bc46464afd811a070422883ed1656310c605827b052e0b5c04c8afc96570e2c9788f1b17bd2c963ce8b248d7b2ca437b86ff0b2e070421e845108262cb459588430f3a1af42d78c93164a318a35ecc7f18b21af492a83fd02ea5bc45e34b2d992216bc63d4b2b8382165c22886ff0d621a1c3418c7c96530704209844f0dfe114421e844d0dee2cac5948bab175e2eb4b69884316592ca60e0844f089a1bdc5948b590c8218f45a092f116a12ca60e0841308a210f4227844d0b2e1bfc37b8b2b0c5e2ec45c68bb329ca425435e879d16522d8c31e92f117512cb634186b096572d145bd862f16f92ca623a83fa964f190462092f10c7a3182592c1c108a2104c35e83fd24aa05d4b788bbf179e4bc431e8bcc95cb320c6408ae510864f7a572c6bd0f3a0ff492a8ae517912c8e9e2808c95cb05d4b784ae18d0e1ac252fc04721e215d4ace44b1836612c2049c1b3164502360e083ed15c20704226808d01261a8452f4ae1897e05ca54ec0510175024e04692b103820fb411c92ed02e6024c7f74a7583523e822d5c5ab1705089e0768d40811b02340e0844f089a114454e83ed15d202340b981c1089e11341288f95044e11445728b2515c212c453a4b258c6218bc37f8c770b5e2e8a591c1a91f1d1a360cf8e288b571a342d785ab18e11a3663685ad18d5094602580ba811b0fb411c8173011a024c97681c10c4a1bfc2cc86210d5a11341c584ad2832094430783a70cd2204a113c1c1089a113c21e845108262c8c11c822725da189437a81b30d1912a60898d41021d089e591823907da3e5411c83ed02e6024c0e092ed02ae0e4c17a82fb09523fbc01f8edf0aea089a254c38b09520dcc5674b2383821144227844d153a06cc53a863114dd2a765538a630b5e2a7258fc4850906077258ec2c512e1297e1f68a5f074d2be61f6817295e301ec0b94ae9897e0702572c44f08a21a4253fcae514fe16b42d48b3495cb300c60485ab167d29fe53f8b3695c714b40194acf959e1892570cae315f2137c56f4aa18be22a82567cf1b0c3529c6087808d01bd29ae0ef927694bf0b344b8d06d09c91a4657490d8896306a471c4227836649b48b9813683833e7c34882270b5e07021fec47707f907061f684b103820f142648239047a2bc411385ab0d230fb425881c1078a132411c93e915c60fb425881c1078a132411e93e904722b842d6822787da12c40e083c5099208c411c93e914d60fb425881c1078a1324118823d044e08e42d48a6c844f12c40e083ed078a132411c8227046208f453a86f114bd09ce479803283833e7c0e041dd80ce035a0e0d33f2e0212144b88bff04e607041f68acf02be29c40ee8b25174e16fc5ca41dda7d22cac99f970108d612144b88bff04e60704538970315ca07749f48b290d2216fc2d48b8e8d234fa42d48b1e83bb2e2c5bb8b9d173e1a443208b990c862e5c30b8b2317362cdc0ee8b9e95cb2c745b285bf16bd29c65678bff04e607044b89701090a5c0c99f84b116561bfc5388b1d16ca17042ca8b5c94e30fb40af8a71174e19045d14a7188d62b943458b2d17562dec5938baf03ba2cec13b96db013229c20eec6bb070a0772596c62b15cb2ecc5b1864117592b3e5ff8273038225c4b8084852e064cfc2588b2b165a2ce456786ff15ca2d5c3168bac95cb18c43158b52959f4fa45728acf0b522ca259cd3e916722d5c5a585a90c562d3259cd0372d712cb65ff8273038225c4b81933f09622cac5bc809107da52d45b08ba7169e0ce419a8ba31672190c30b8ba08d1b2d5c5a58b59168a2d54596868d2da6210c9f24b7997fe09cc0e089712e062cac1f694b516f12d368358b4ca9cb1a1c3468bb0838308c40e0509f87ca098a352c3e52565077614886a507ca4f94421879d0f2607742004ba5823638242878efc96532e7459485bf17652b3e5bb95c9173909ce5ff838b2e020f2425981c5174a25c4b818b2b26d62b3c1f6817300f60e94340936b00a2096c84f80c3017a09cc04696f711ca241c46e82910d620f94a724bffae0212145958bff0a4a14c40c5818f04623f34010869f26d6072484f8fecae0f00b417357058b9e1734767509f84ee4bb405f4a77ac8a145a52fca6d14be16fc53b4bffae06))) (q (ReplayFast.packedGroup 6 0x161c0718949194632ec0558c4d1ece0c24039841f197e1b6c267922a929302e407186770cd60ab46b68c4d1ece0c2403986e1083e35cc36d850f15bd250612691c51976250459680510bce41ecb188da49283093465d80c5017211dc59390d50a7e01cc397872910661f8c8c493250c0a1914b4685bf062a3ecc8a68d3288eb09c40bd8475198e0ab46bc91c51b5a09346638d2304861cd43949007161233f223ac4751672348a23ac2710c9e11d4025804f009a33f46d695511af111d618d80c508ea36b48e288fd1b6a2c8c7ae942f0e6a179c8e84475857a179c2f894e31af1118607a8840883f35a41568cb684e3193c0bd8271082619dc335867d0716107c37086db036a2dc460f91c51b0215fc764441f8c9e05ec6c58271082602e433b866b07161b6c370957b103e20a480e900119ca06e46978b1b138626441838c1e84e3362c05c81ff192e0e0404884bf04e206440df81bb19ca34bc8008815007e30943938fdf16361a2c35d84d309a21fbc3d8884507564f9c4f742719b160e341c5846082f7193c1c6838b02f6362c05c8271012212fc20f846188ca1184369957b10524074184900119c9107e04880b903fe325c1c08191037e06ec6728d2f2002205401f8c250e4e3f7c58d868b0d76134c268894f0fde1ec41d542718cee19ac20986e10db6107a0bdc64f0cee19ac1c5817b017211d4138841312821b845a2841f16961bd437f8221072e2fac5f285bf1769107e5a2841f17f525060c889411292104c33b866b0dc22d141a487811f7e52424a4c4130cee19ac1da838f071a0c5418d95a905be14ac4a48307016e1b8468780dd168a1b6ca778bfa92930c4c8e28476928302cc39788270f0a18dc5a0835088ef333c1268cec84e302e41c7838d08ee0c544a081bf097e252418d827105be0c146704271ab52149429580b9037606441c6838b016609c439785e7104e18dc3698463060a34b46879261226a44ec6b6494988ee250405c81bf062a0c6c4a48ccf12ab1734999494984b602e40df866b0cfa09344a48ced2b3615fc053916f26663fac39385a912aa1d2a4a4c0b9037606fc1c7838d05ce29ec0c880b90a56149489a801f00e625246518c9b197e02ac4a6d10722dd252601d934919ea412c40a4941862a02e418d8d15049a56a46c8852b238a29ec89a8d69196e01cc01d894088ef06441e083bf08ee25246b491c51b2209341988d1517a64d0c54380b719d1252623b80b9071a0e2c0df84bf12920c1449d893908c61b4c9154949aca2338223bc4771ec602e467481b91a62011405591f71b22014c6268059271e345453d907b196e25069a48d9488ef3d8c0c880b9037e06ec25f8cd5015602e40ff834b0f021dfc7df87970e0e18dc4a7924512d111d623a838d07162c1c7ba841f08ee10842138b2e88ef0e341c58be1086a2cc223ac38d128211d45f68b310df61bfc5f985ad17dd11d64a0864f1292259c4a68b3708ea11dc1a487811f7e1d4c31b86bb11120ffa4a6c64f0da61bec31b894f129a43ea59bc9411292259c59b8f8117f52cde37a96a91f02303a4b3c7a1108e47b45fc86fb17f22cf460686ff0b5a301a4a4c38b17c62cbc37d86ff17d216b45f24941817207fc1c6838b12822f842368be707c2251e25089438f66211c35a4941817207fc32783d5128211b425087b30f5e211c3ce91ed12861b4c31b896712d243ea4a1cf811819250605c81ff071a2cc44a08bf3071a02e42d685d917dd25061ea86ed166d05ee327838d07162cfc24a817b128e07fc4a48b07023611943768637103e25041ea8943166f2fd45f896bb2499250e1ea846d09421ecc42391ed12ce25a43a54941871625044a1874a960f0e341c58b3708322c1a59bc38d07162cbc20a8b30929319dc335894902361b845a24949832206fc59b494782f62cfc3278d5f093625244a34b3799fa00fc7ef4949832218dc4128f5519f5251e08d8495071a0e2c23286f90b9e06a459b417b967e2d3c5a0838d02f6357c2ec8bef08da2d420bdc495071a0e2c3698b41023611940c88497093a1b5436c8b530f420fec5f08949128e2fc40bd874b03f234e43938045037a02d467e4b5382360e2c3c688470d6a259c4b48be70e960e6439394af008a02d469c902919f92d461c6838b17de2f9460386bb1b4247b25a7cb3f092a1b4c33b83bf0b962d363758704967f2cfc08d864f169a253c4a6907e969b12fc37f8d5f03522d3422985cf17b12d362e78b36967f1b6c20f894f129a48aa20fc413077e0ed41c6838b0dea1bec37f84c9181e2fcc5f48c09083e2cfc11085bf17752d2e1c6838b17c610845f64b45871a0e2c8188b41871a0e2c20d842d17c12cee9859655008635b259ccd4114f636b259ac1bf1ed92cb602894e296574b0491e8d0e965334648e28d0e964f32ec6768dad1b4a143c01b9208964b350453d8cec9647362c67e8db51af245046914ae98a1e016ca0384e70c5a152491e917f26921f8414883e30e660acc06387750f2711ec09d879295cb14448bf408d811a0fb4574817288a3149411ec62920e107060d98dc2811b05b411e83ed038211440468ae5097a113421e827b0bce17fc272903707164bc43118659021e12a48408cf11aa6360c6d882f5034a09c211ec3ed03822b94256823d089e10f41c5802700d6019c857933f26de) (q (ReplayFast.packedGroup 6 0x339239bc08f00fa3594126907b00aa3602138cac519ca01f46b282710e6e0154594473789ae3f82138cac502f632cc672807d1aca007c138873721a234ba588c38f071647142ff82a705120ba48a8473782f632cc02d8ac500fa35946728271018e072c1c68391031e2ca429192f484e3016c39a87370e521c7c8038ffd05d20a9cae8417b80fa35941c8883f1b0a01f46b2804d011e362c1c7838d07160b340bd91c50502179c6c082e90a16011c27387c3203a09c45928ad2811f2c44672808f24c63602594c82b1b012c4603e8d65161201f49bf8d64958b01f46b2805120f62c22047c07d27ee359203ec08f00fa01b4b0c8d81011e01f4af18b1088fb0ba423e407d9b0a023c1e083bf071e0e341c8807d0e6a2b146c08a7b1a220cc475b81cb05ce14c40c781df1a5d2b161e0867b0c22096c33584dd0c0600d430d407d958a34446c287bb011e29ec6c094071b1614f4394807d05d259545948ce4958b3efc394808f00fa0ba401a83c1077e0e3c1c6838b018a0cc4173852b2caa33941848d7f164a2ca46c586512af62ae42108ac49653023c01a966c964b03e407a8b24962301f42f88ce505d254da047c07d05d2023c1e0825b076a0b5c6c580351622237cabc4b119b16209c3f48b1684e302c4672408f8cfa0f0c04792e9101200d41e0825b076a0b5c33585352ad9023e1e0825b076a0b5c01a867b0cd60efc047853504e2180c198861f25ae1842047ccb304b600d41e083bf011e339458883312b5214aca204b11814e4b5c9cb8d851a8a441c912408f806a023c29e80e70ab1023e1e083b505ae00d433d866b0786599c30880790c3e3134301407d8cee19ac1c6838b00fa362c05c8b11011e33947b38fd3046606fc6bf86e1164f0be4608408f80fa362c01a82fb008202c439788272af2179c8d0807d1b160bec02080b10e5e209cabc8b1104b655ec2f3803507820ed4369862b2cb22f6c16b808f2c312c46594807d871a0e3c17285252dde065a01ac6590cb600d403e82e9164e35945888b299b0209340cb4b1180fa0ba41c7838b16212c9e01a865b1b1602e403e82e905f60be46728091037e12fcac54035964e00d432d807d05d20bbc1798ce11ad2065c32c824d1af235b405c81bf1fa52c9e17a807c806b01f417a8b270cb601f4174838f07162ca415386190c2e0a2401a805100aa326c6768197231233d402e850d0d9e3d1c64d4b298cb601f4174838f07160a048e2805119da065c32c824c964f01f4174804d059a5742592c0b91b152c8e6bc82fb19f92bce57982fb05fa35a2583c0fb1ecd2bce67082f919d12b7e3099188950f03940778a7d8112357a4f7c30108c5270e1e083c300f2313464d8ccf19ea428c4b4c0a91293133c90a407d8cb601f240cd10721a911de80384759e463cda230c1bf271901f632c807c883f14dc9be40d19612339204bc31b271d01f603e861701a2025c6c5807d054e193c691831b271e0d2c000805b00c61e046638db50e52578c0588cfc81a3025c03e91891b6a186406885e319f90356800908b1e71034678b824d1b59025e327807d0c2e186404b80d107820ed416b82a701aa0144183947c81ab03548c4841f1936333c67680390a224d2a20fc03f20021c9c399841f1b0232ec1218d18883f0f041df8331227214446598819194103563a78b2708c2011c89c40d1878201f41da864f0c2e186404b82d700aa13c42928fe3083e462406a80d12b51118664d8cf500724d2206ac0b90bb219dc1df867d07861bac2c795a901aa29f220fc3c1077e2e0204bc3c1077e107c15382cd0172025c23b84611aca33948d68d8088c325242308475199d1186800872f0e4e209c23049499a3235b4a0e8cec88ef4784126806701d246245928b3b1b4a2c3439384cf163634ca04bc0b92a520f041df83310cd619f405c857f071e0e341c882e70a5e025c8864475ac923382230c9671291107e53d9047066209c629295a880fb193c138847500fa02e420f847712d248bc3f187e10e521ccc230496993de1ccc4b495e3245e1f8c394900112ce333a4b4c9691386011c85485e702f527be3f08548938725a4a748d0f1eba35ca4b4cd191eba369223bc4770171107e05c841f08ef03a4420441f81720f041df8331083e207c4148733203a11844a08d190a163474af1900108ed25064b3881e88c311848008ccf1e9e199e02c9618883f0e3c1c695790bce05ec4a0866720021c9c4b3841f1291259e399800b1e9d252668785611a31250623080b88ccf55e42f3838f071a33842b08ced083f4a2c823417b809a538a03ec47504e205ec32783c1077e107c198807d1942206440f87270cce400464d4667aaf2179c3338b2d195d206618d838f071a1ccc3ee8f4f1eba5a3402c8cbf0c0a0b9c29585048ccf55e42b085e71e2e32ea03ec039055a01f485193130a1e48243f085e70e66090c40c407d855a01f4333922f0fc61f847df87332af2090c2f38819999e2cb4687407d855a144403e8b291e9e0c6c39a873b1f7e20ccabc957b2d1a1a2c99387ed8bba20643f685f2883f11d4138817b0c9e09344a0841f12920ab4670894f989e43524a4c0b90c9e32bc64d804522de3fac39787290da6209c41987e32af24c942f385cb1292462430286452d1a1b8c18a8705219208ac92849498cf60f04579441f8172) (ReplayFast.packedGroup 6 0xc34162804d163a2cf6b2580a30bce0a040ab839314bd056659e8e2506062d2c74d80d11d3e2cf47128fd3038a34ac6948f170bea45b4890856d0bce12f432d86dd0e16172c0ac4b4b81a23a7c59e8e25168a179c2f88e95058e3fb25a2c511007a51525a0c1b321c52cf60688b339d3e02b40498fc69663193c8d440d181a237745988e9b166634ac082865d05a657dca074b3196623a5459e95511c492cf60688f411bb903465998e9d16623a5432e8b3d1d3614344158f531c4a1ee429b80d11cba2cfe0548848967b19745998e9d16623a5429a80d11cba02a459d8e25220e2cda59dc0ff2bd12cde17d90069667197429d8b330722389429a80d11cba4ff40828ddd0aaa2cdc2f384f1261e007c9f84b3796623a5417d90070e4e1ccc86683150e5e209c05486390db61d2c74c801b06023d2cadc4b3396623a5429d83911c4a0bec0538e9b099a1cc4b2a4b31a63e38949fb95771d352cbe5ad8fec965b14d42784b2ba50e0362594c6db22392c9e054874a964b0e0c2388f351619080e101924a964708349214a7194e2044a590c3e1041e49049594b15891e445a588c48f290d2c36347842d07312bce10884a095d3380412d81f895a7116455fc23527492a860bf80d303e9054e0a992b6950f050c0464a81889647e24f7c15701451fce36d957a8cfb0b4c86d467b8ada547a1c7c07d071a0e2c33d84bb13de0b7c067838f1b5a29f465d807d0cf62edc67681b3006e1b4c559467b819e0b7c33b866b1b221b8416f80cf0db60e3c6d68a7d197606d433d8ced21c60bf439788272af519ee16f80cf00fa0e2c57980fb269a35b21c7c38f00f913f628684fc8ccf04643f9439181fe4a3216fc2df072229f4067866b076a19f41e181730afe4bfa1c8c07d05be0e3e083803521050b7e03e8ad315d2046c1808ad315d2046c33382df00fa0e3c067867b0cd60e44ad3860287230e2c9718d7916462a821c7ca7d00fa2a1c08542df95a62ba408d86671abe033c03e867b0cd60efc1c783c3071a0e2c579830f0c0635e42f883911a722afc78082df1a4607cc0e68a8117860d741308bb8957f01f41878a7d1abe331c1da83c302e6057458a4391871a0e4455f81bd2cf2063429180c08ccf01f45db866695d32b4c067807d15d22bcc6bc8303182d2bce8c3807c95d3199c569c07d15a62a1c7808ad300fa02e49318a7d006a326c5748ce12ce20ba49408af295d301f40478ad38ca201f49318a7d15a6333c64d805b0a22583491e920719c12b4e32880b914fa033c03e867b0cee19ac1c7838d230e0c0c5db860305be0c543708ad30a222cac288960c95a700d41c6838b195e32dc2f88c5294fb29f4a64807c94fb033c335807d006a0b4cab64667819e36b49318cfc819f01f406480ce82f715b47e740c9819203ac0bd813d0172357c691803f24461c9c3998667230905ee027908f006a04142ae82d32c15033e067807d02f603240568035077e0f0caaf81b303f6175401a85350cee0efc33e83c3071a0e442aa852925d21bac0c781c316411cde2b692fe82f714d401a80d0819f01f439b838f071a033c0bd4381862a1814b46417b80fa03248f883810e6e05ec05c80ef01621c9c05380350ca2270e454874a82f70324056838f071a331c01b832705be0ba40588a7d150e1c9c0bd8d39218e5aac6da473780fa1cdc06489c315d2331c69191f1006e02b41c68391164602c43938733219a2b4c86b4ae98192347c1c081b315892b4e0e58315031e14c4ad449c380fa1cdc06489c3036601f40648d1f07020324562d6751567173488e49c39a4634e46638f2501911cde06480b91a46331c6af83c180b65a3a1c0c037008232ba0bdc1e721fa0e341c895ac81a303cc7a640c98192034467e817b020a03cc0838cdb199e326c0c3c05b2d4105ee06480d119fa00d498340d19e020344626853907820f0c5a4807881a3014c1c7838d0716578c83d80d1060643747a482df198e348c6af836106ba404c6bc818702f634e20c3c6770cd60e341c58abf0dc22c9c08d417babc2471a068c0350cee19ac1c580fb176e461c9fe86e1023649ac6bc40c98172158c06480b919ea431c0648cf51566326c667805b01a205ec39a8c2082f7333c0688753183a0ed41df83c3078203444448cd681a3016c2e68bc1202e03440e580c70e6656f2068c0b90b9a0e341c88b33030e489c67440c98192034402784f70ca2270a068c0c9009e014c64d850f003e133c05c80350cee0f041df83b5078603bc58686eb19ae1944055879726ba1f1c63a92688193133c05c80350716032406880eb02f6338464d850f070233545bf8ce90b9a0e5c32889bb26b90e0605580eb1936143c138c4cf2ae905ee2b180b881a313dc1e083c30e6e352403c40c989aa023c7f084f707820f0ca648078811f0c9c902407d871a01f46b2808f1b1602e40648d11049a360402a80d119ca038c56940d180fa35940478d8b019234441268d8100aa05ec65982711b0a143c02e8b108193023c6c582711b0a05ec659807d1aca325c1c080d100a2015467280c91b010346138817b018a023c6c58cb31b0a01f46b28c9707022b146c080d1019300f428795ef01921eec5744ac584e20f041e1817b018a01e439bc4d51fc109c60bd8cb3011e362c03e8d650e6e344413885111b0217fc8058fd10ce2)))) (q (q (ReplayFast.packedGroup 6 0x39cc0188025050a035615382cd01aa373a5dbcb550cfd2ed62bf85fd2dbd2ece26a8e7109ae39cc290852713ba2ec62858baa975f0c1c7354ba789aa39c45d48ba6975b42c433f4bab901239d25d4c4d51ce2135c73980250056142c2868e751e62373a5d3c82b0606385a5d1c1b524f52e862879212973f06f41878fd2973b0ba48b24b9b82923aaa5cbc48503f52e56148833b05652e3e23792428e935a4408d874901ca03dc07d8e791bf25a747604749ad22046c3a485391dca2e3c6fc804b172a3b04a15850b0cfa3b9a5cad599171f1d2429c8ee52d22532c08d4749ad22046c5a48df90e923b045ca8ee50a222e3c3678e790f721f0c3de805b1a052e563a48ec1169237e47b68f01032206e473c912b1d451d26b48811b0ba61d248b58ee48e935a4408d8b490e9237e25c7d6910236161ca9a8ea2971b3c743674b8b8b9a4b6a58ecb1d2c9651dc0514b838ada4fba5c0c2f51e6e207c4148733203a2df67a7800126152dee177809096f30bbc5bbc2ad15512dc6287914496cb03a493e4b63881a0c94b1943fd8d760ff25b0c3ef052e0b5a5afd06925392d76295880884bf097c09a440985c20b8c12c840922412d669e0905f21e12d5e2bd908e96ab18a42049072966729940fc8a728f831a6c1d24133a2460a22068cb571d362ccc3e0804b02b20ba479080d11d2e0bbc74a82cd16aa404c7f68e9d0726179c036883f0aea43c402380a1022a1efc0ab874502652d5e599815901a23a5c8058b568f8305640688e970f822d5e1778e948f833774599815905d2034474b87c10a4a14dc29c90391d3e3a6c18a86570a223dac62f8e5c8f832ccc0688e9702b20bcc74c87c100a237746958d2916ae41c474d4b5781a23a5c0ac82e9166613347b587951cb92cce0ac80d11d2e0bd47124a9b9e2e59a48b647c18c52102483a461fa56a07da0acc1591d2a187c74d87c1201638923e0c7c11d3a056474a861f1d364fdc74f8a9b1bba143c02e80371f864824153864f2185187e30f8e2501a23a5c54d8ddd007a02c439487e30f823a7491f8e9f0a1a1cac3de84e70bce56fc06a461f82b23a54068861f1cba0c1c7b5461f8f823a7459987330fc22a6c6ee87c11d3a034474b923f0c3e3a7a54dc1591d2a2a6c3e08e9d2cd62d568058e9b01a23a5c74f8d411cba2ccc39987e116a7195ca344b3381a23d7474b4a9b9c4a029c3e08e9d0126441c05947c182b23a543e08a9b281a053441f4a9b8f82056474a804d059a436c54d8e5d044e5a0c74d4a9b8f82056474a804d059a436c06880c5021e1f040ac8e9501a23a5c166894129fe3cda3e0c7c1166637740688e9f02b23a548058e9b049a1444088830715352cce3e081591d2a2ccc9bf8e5c9667377430fc0d11d2e194c1218aa906361cd439d82a71f7e20cc79b86470bce181432c861e8f83056474a8e250f824fdc74d84cd1bba034474b90df21a92b0608495568f832ccc6ee45598c2e3fb20acc0d11d2e056471287c11bba0ab42ac8e9b1e2e179c5608e9f16971734af64ac19e2e034474b8ac11d3a4c045548e5c9583034474b805d2aae039c72e8653012d2aae90d88249553194c9ca45598f8237742ac81591c4a14442868e9f1d3a14dcb3347c18f823a7c0ac8e2501a23a5c55480e11cba25042b0957921563a6a554c0d11d2e1f0474f865702b23894025855915523a6c2858561049a3a744148e5d21b61e1c18d910a9553056471280d11d2e3c5c7b385e71e6e208c3b683091d322a3c72e904f054e5b8a547c9411e6d1f060ac8e25009615640688e971a5634a497d80f920b63a7472e80630636194c7ae938f0e6a1cec1538fbf1066028c2b086471d3613e48b685930cb22b9a2acc0d11d2e156474d85f11ea61f044138f368ab3034474b8b4b1d3a2aac6ee803b055a15645548e9e8ab32d2c74e8aab1bba01740688e97055a0564712853900a62cb45608653012e397429e85590c322a3a560c05d01a23a5c156803b01ce021472e871b0e66090a555c1591c4a14e482385e716963a74267805301a23a5c6958d290ca62aac72e905b209e3a7c30c9579140a43ea555c1591c4a14e482385e716963a7403180d11d2e0c6c3298f5d247a1cd439d8e9f1f7e1e1498b80f91e4218ec1a68e9915560b6420d8ac09697056471280d11d2e3c5c2f38b4b1bba4bec74f95790e824b425a5c1591c4a3c5c0688e97055a194c5a593951cb92d2e0688e972602462474f86150c262ff20acc0d11d2e05646ee90070e521f8c39387330e5e209c15680ad014e090c32985611e6e39747b18e9b0bce0c545a58e9f0226428c9288e9c96971ccc0688e970486397429a84ed1696212474e4b4b8a7a4b5c2c8906482b301040688e9702b23a6c5a58e9f169f45bc39487e328cd2d2e02780d11d2e2cb42f392f282b301040688e9722621582068cb531d3603445a78e2481a3034474f8b531d3613340ac8ddd05a62d2c74a80eb1cba02a407b804b21b63a74875940696a705646ee8e551c4a2d2c74a82fb008202c439487e316a603449978e9e96a703443288e9e96a303dcaf44b4b969642ec74d4b4b82b2377407580d116960b140268d2b1a522d4474e806d232a05a441f82ff04a640cc0a68e8122e25094a0c4b5181a23a7c5a589791c492d3e06893eb1d3d2d2e0ac8ddd01ee50d474d81db0322) (q (ReplayFast.packedGroup 6 0x8cc9dd4d0b887a09d2352c52f0a5a0f2424086a49a13286426f8a3a9437283c51e84df1435341e49484df12413416501861712a508a624982292c11340e67289bf0b2e04944684ce989be2892672c4d509b23386350857e99af26d40958a1082ef05dc4d98125119106760d98e51033a38b20acc02f032214b40c689d91466056449a4cd58a5a00bc92f4cbf923204ac4904cbb891a0b9a248c4912dc131b622f803118d932de315898699470094015809f04720282650c52f2811324e29080251925325eb169628992b38ac4374a37946e18c45244c93818608cc05f4c918d3215fa647c4db09ae3c42646c02500563e1a641c0db0456037a640c48105cd31fe35586bf20792c361ea8b0c98fb4f641cc4c7b871e49c263cc2ef130d31de012802b233530be2968c2e98eb0a643084c71914a18f445b4c6d88960b92635c5fd207931964d784211391318e8d989de98c30f549144425884a105c20d8992884b25ec21289f298bf105c20a8974986314bc618441d883a25dc21989d8883b1074210899298b74dac4414c598a42009405f84530179314e29080252711313ea7a93808f27222c459842d11051dd63c987750565313600b826887f3142c1fc4c47a43e0fd2622c16d2531310e47889c9084e27ca620c06d0a0530e60cf8e30986300c41724c2f805e0624223818e985715d493c90f098435c1c0c64c1fa2da3c5c2b685e72a7616da60ec65305ea025c18d80011ec1305e02796ca982320ac6e04b1187e62c42346c1b30d19303e1f09315181b3e6c5f14c0b871e0b7c0678d4e980b120c1b08c03847240ba600c4310856311a5ffc3111fa52ff60d88e388593094c18282c897f306d45fc4bfb8d8a1b821d8c68324861acc1d88f9897f306a40d98e3697b301a4a73478f8d1e09841cc878f17b12fd60ba8fbc96c3113c7c9435b86b62d825f9c347093d2fc69ed884297df088c069810e97db0f8435a4a8182fe122c5404b6f88b62dba5f5c3e71f312fa613b933a846308c48174be787de0d942644be583fe51d25f1c46f093d2f861f4844d09912f7e1f084a51f364c525eec293056d2f6619a93d0840b4af405941778256049c45f415982ee08140ac4bd783662f5c71c4693812659e453a42b58d26099415a4bd7832638b25e9c6a7052a1e4a09dc13b26512f3e35682a107a12f3632b8e34979302a43cb9442978f4edc2e34bc38a6a4a0a5e0c2430636472a5dfc2791ef52ee6027908e976f1abc2d04bb3a2ce4cba588c29716212ec6021930a975f12fc3854bab897e44f25d4c23b01412e9e93a916e973b05442c74ae3a6163f1494e495f83d65042389c7331f6117b635786ad0a0115e69858f291e9d15ce1768f1e851f18148c4428787e616820cdc2f9072e0114abc9103026904ce183825302663fb206ac4d51ce217a406a85e7050e39b40cd8e1705ea1c4a0cdc19b0612066c147852f0a4200c4012965301850a1e0cd84bd051d066e147852f0a4200c4012819b17522e9c70b92d9017d066e73785e91cda0bcc1438e17033625f2143c2f301aa179c2f484d50e2639c20cdcbaf1cda17a426a85ed1ce1035614780d5050e39ac0cd8e6f12be0be44c38ba709920fa41cb89b683370a3c2978521006200940cd8e6d1752385c18780bf01860d8422082e683370a1c73580d5051e14b401782ef130e114c21f830911fe063470b819b01a10a1e14383050ae50a1e2bc802500620a3c143895f099115e61478521006200945d485791c2e0a141b78f64850f0fa41f7828692bf0a3c29780310e19035614784d51ce214bc01880250be239ac06a8285050e15e422683e912bd035626a8e710be239ac147852f00620fbc16380d512bf1324386c48109060b9a06ac4d51ce217c4735857305d20c4406a8e168ae70a3c2978031004a2b8c144428f8bd20a3c73584d51ce215cc73a870d0bda39b2386c02517523d2470b45738ae617a426a8e71051e39ac02494548daf0c2405f457389aa39c414785f11cd50a3e2b9828f060e385c2f484d51ce2010c5ce45e989aa39c426b8e730a42149c5d84579861a2ea470b428f8ae6179c26a8e71051e385c021857909ce1f0c80e930b0bd115e62b984d51ce2135c73984db0062009426c802b1a16341c2868dcf059a02842fe8281176e3f32147c4d51ce2135c739828f0a16143473a8f211b9d0a3e0128521017e030c018828f1b9e03dc1668e6d05021b5c4be428f89b200942fe84d51ce2179c12d84d71ce600c401e805d09ce1f0c3928085054e0a042bf84d51ce200f42f384e70f861c943dc84d51ce2135c739805d004a148401e80850186132c4be885d13ee1b5c3868579051e4b845054573976615cc70b895f060e135473884d71ce600c40128285059a373c286897c92bf15cc70b85210062009417480c305120a1436b82c71cd91b5e174852f00620bcc737844505c915ce2b982f50bd32ea4736457389aa39c401880251a0a34245dc8681175239b406a8287073e1a6c3508e6f09322eac4af896d12ae25ac2f486d70ae62eeea7986b29773136c26c8d0b1a0e2ee433f4ba989aa39c45d4882a975739b426a8e7109ae39cc2908527068e5a145d54bb99772135473880ad09ae39cc5aa95f5174e39b406a8bbb068e5a14a5d8e749777072446e40d589aa39c426b80d51ce52ee626a8e7109ae) (ReplayFast.packedGroup 6 0x21e415b823111662244440879311160d0443e82d9115e1a0c3f84793846200c4012802b005e1e4a448c031004a00ac017833b11161e4e37a86ff06d322dc3c993ba86a7143479a42b784621964459814f10f208c40188025005600bc45783e50d6a212c427877b0e2e365415b8b9106d24eec1a986f510d322dc3c9c5bf10e616ec5ce889a86a700c4017802500564eec12d814f10f222bc1f288b306a6222c3828f1510e635cc44388910f2610bc434887c912302441d58be3041e220443782d9088a21f4130888290d3148401286cb0886104405e831286d3096c45982310c9e0d4c26a86ff0de6222c45b8473093e1e4c217841b15fa21f444388a31a2a38ac16c88810c86482a118c14f09b61364118836910f222cc455888b07ba1c0c45786b5109e1c5c5f988871f061a7c62d461d84fa2bf21b4c23106d2113452888b286d308c430e83e906d20e841d2886904b61a0444093c9115d187611883e906a6120c26483690462053c26d84d710f222cc2ec8701115e36847898b910c3a096c8974869829e21e21b4c14f10f222cc118814f06d20fa4455834310fa11340af8ddc846308c432988aa84630d4c45988af11063a54448886918b2104c7648793084208c4240888698b33ce445788b3029e21e4441826127a6213c38b887d07ca0d4c26d84d70122188c62c870311163c4c5f1888098b314b40178c5908a610fc437818d0d1922460a788791b2a496c4484f39829e21e445988af1b2a2e4279ac50b1c0d3c8622389d09d9322cc441843510dd35b66b6896c9d5728ec4db842d13cd316e6ee88b286d321e445583471115053e1b488b3029e316c459836914a13a6e4c68433137936464ba81f9131d316e13c8ddc829f22cc74d8521004a316c1ad8d91029e3b2405f414f86d222cc1a9814f1d55316e0a788b306d20d4c62d8eab8626294262dc8b31d360d4c2908025005602fc16c8d91013a1fc42418c5a829f22cc1b484db09aa053c33586031bb9053e7908e9b06b6316425f84830a5a136c26a8025005600bc79a86030cc6053caff81c31d553cd645983691bb93c8679088b31b221fc2790ce9b06d222cc16c8a5194a222aa78fc4db06ca09ec34f82b0961f136c26c838b161d3c6e4bd842d12e931966bf8c648fe31fc44454ee18d561c0a764c88b05b21fc2755c09310dd3a7e1268f7895fb1a7c57e4e9b86d23a6a74ec4d509ae3a4c748850d0be2376c1668e7e9d3722044558c750c7e229263ac4db09ae31d274cc3e70d653a5e1f383df13e13a563478683137d2cae59580da98b7148401280bd18b208c2253c29728910da61b483ef0dfe1bd425388b68bd3135426b8e890a163a2a253c617006a00c4012802b005e22949dd86430b7e22042dd8873094e226a1b4c3530a42009432c83690bd202fc43e8bf18a5e13540188c97049a45e22f4c3690056149c44585e901b60b644598d910fe128de35d846d08360fea3f8c8af110e0f84359846d08362fc22f4c88b06d2186430b835300620094015802f0fe222cc4528891115e228c6c883e10d66210c40b879d146e220414a846f0c86182c45b831b09f21bcc44d93bb173a21cc10592430bd2104c2168c5b049128de14b835f0662122445b8a37110d3a0614b96468fe31fc44484d158be23be23f8c7f10c320d4c68a8e2b114534564458617114a0d4c1b484f9116622bc44d8d9107c234545ce86b32db621cc42796e10e2e22043218f15116e1bcc4504e5d87c212943d988470d661a0c3428a3a9c930a5cb6d83309c57135426b85f11ded3896741850b1d0d2e7626c84d71739345630b802509b200ac2938b9b01391fc644588b306d20d4c3f888ae996f135426b8ee31dc2142c76f47f19b22186430b852f004a00ac1f094eb0d66212c3f888a51146220c2ee83eb0be6345435092b10746027422182d7052e57aa51bc41b2d510da61b48277111622cc441825b29d622ba1b4c6191166228c318887c86cb0d944c98cb713190d9651b862f0c5a28ea1aac46f07c25b3a1a9c3550666136c26a88b306d222ac16388af0d061ac442787171bba18bc301887d0d3e0d941a98883111622041ea842d17c53776455862b11450da6297803106d1365626d84d705220a4c4408f1111490df603d8f9686ab22cc32d88ab1b2a0df438188b70c8222041aa8a518c5e21f21bec65b09b6135c37b8a5106f936965e886ea9b43136c26b82910526220478988a49b2b22cc32d870b097a00c4017802500564eec45585210a4e570444885430db6046a6c8c4db09aa1a0434586830c0628e26c5c173038a0514a614d85828a2e5a6c0c84f0e2e2fca6bfc42d083626b25f9c3dd08da106c5f94d7388da106c24f4d6d928a10b44a84d698db639426b3c6db1c6d1a9624386a49543087c5504b9587ba2e5212ac5f704a935962ff9088884f14ec28243fd884e0ff26afc35d1c91352603b93a698f70b7c63d4cb385be3602248ca7d19650d7e1af84909a8b14248044d33807e359a698c651297d34beae590909a5b0104b1a408983fe02220c9c19320a934ae26787969a530bbca604d1f849a044268ec52f00620dac170478f92ae267c4bf878f13653456451889109be225a674cce914211e3e1eb878e934b0a4414989a49a23077c0684d0f9c56238211bcd0f046e08fc4374d0f80620094015802f11f6))) (q (q (ReplayFast.packedGroup 6 0xe361c6829113ba08b44ff8a0714160f84abf85270a42155426d8031004a1364015802f18fe3fcc34b869b140226c48f68845109e1e2c38b8f0912fa105c4e582d9133a0cfc6078f150856247c5408272882f47b44278717082a1edc08d94fb03f10e3614889dd140e282c26d84d509ae0e2c1c6866b05be26c44e5833f082a267478981f904b6180c30d429185221bc414886fb082d115e0a78521004a115c22a84bf112f030c2544417941e281c20b85bb89b6135c31e8f111405105e5078a070c822672148c14f05220d842dd43c9852e188a148c291141a0f245058683090e053c20b8c03118e3a64421879d112e120c2644897829e14b40188025005600bc1158233123e09cc0c483fd1e32272a241c4d909ae0eec2c74417941a0f2437a8a07090e12fc20b88c70906220e317897c882f0a44506822d13fe164c2d489f6852328341e48a0b0dea281c293822d0a4215540a784db09ae105c5018f13133a168411c847912a60cf41488af900f6347c2ddcd1d029d105e1e4822d0dea149c2908555082e11e42d0448380620094015802f17c2114c4d8812504e511e60a7836f013208e468f44178c0a0f2437a8622879308b44ff8a0f04c6283c4ff85bf173a247a131c5bb13f108b61318883141608b450783c907c20f9c1ed89dd118e26c40468149028a27e42e0891e8793282c5038a0f029e00c4012802b005e0f244ee836f047e1bf41f78a0d0d061ae435988430f3a19044ce84830992104c317897d087e114c4e5827308f2067c7de43c99416281c50784950e061ad4421884f0f3a1c5c44b8413082e272c1c686c511460f244d848a3882e272c507842912fa0b644ce8c750c86280a1e4c4db09b21a6c1f593cd0cfe09ec1e783c9159d105e20a841713622dbc4be489788e6127c19f8345133a25f416c928f139508b64418a0b0dde1bdc50689dd0d060f84359884f0e2e228c44b814f00620094015802f046a08b4139891f0862080a451c14f06660d9c1ae897d133a10bc5f14897912e098c50388830dde2834451814f0c5e25f413c8e00914718ac503489784c6281c44186ef141a231c44b89f70c56282c3778a0d0d061bdc4ee83e10d66213c38b88430f3a172c26d84d90d3a3e0c4e586bb083611b47de92c724ed225e4638a0d140e04a44d893c50c5718ac50048839416098c3128263140e220c4ee86fd0dee283c320899d0baa053c1b08a0d047e098c5038031004a00ac017862f095225f405b888704e61a742d789f6910f1354183956c9107254c1f28263140e0d1c2a98a0d0dde283c23986b5109e1c5c24f84130d2e220c4d8861d17f625f420b89ca9107104c34b841517f6272a2a9c495140e136c018802509b200ac01786d327a63b84381884f0e2e2fcc4e586cb1f062c3c34e89b113ee10b49eb8f91025611c44be8273123e111c2084263829e154c44b895314160f9437f86f90de627745068a0f08e61a0c359884b109e1dec38b82631402221c44142639416254c1f285e704c61884327885d09aa132c647899d172a0cec99c8d149137282c4a98a0112fa427c4ce8c8f0c41098e0a7836306da2674131897c912f282c445c2a71a0a053c37f86f90de627745068a0f07c21a0c359884f0e2e190c4ce8d5f123e17044fc85950b22231c4fb92c70252104c21789b117d225f2443c64f0df2283437f89dd068225f430e89b1293653aa441c49f085e10b44be861d1361220650b88799416137c51c42b7918e137c466414f90f2181415b814f0dde1be463888aa90fb0e2c34d867e90f321e40a782b70df222aa43cc8a5056e053c37784db09ae22dc3208f11110121ce20a96a890df274c4ed864113311fc643e89bc856f1fc44598031005e009401593bb056e053caae886f11060e2c34d8c7f0e1121be15b888b115621bc0a780250a4202fc05e845f10f2105432b811a8fe31fc4018802f004a00ac9dd82b70666053c437888307161a6c63f90be90df0adc44588af07c2053c8f6884f0e2e3c543db8873110e2a04437820f08560eaa43ec9c709b6135c32089970c7a3c444dc4869882a194408d47f1856e222c459955d0fe2053c43e845f10d2024408d8657115521a63f8887d1166225c0ff886910f2053c22f88870d8a2a0484e8873114611c45ef88ae90f3221c45582d9067e2202434c41510f2053c3f8887d08be1b8435f886890fb0adc459957f029e136c26a84d910fa32cc7f98c590d362fec44d4c599166225c0ff87f110fa136415b957f029e136c26a8cb31fe6024462f870918fe1a5c5288c5b130e31642388bde98b710a44de862d136d31664bb8a81122929464df8429131d265624291ed0d661a1c4d94981932a24542e089809167053c376886891430b644d1487d90fa0d14455489b812221f420b8886912f1fc40a781c90a5e31b243cc14f0d36220a434c86911411fc63f8852d09aa21bc43c8035196651b4455955d0cae22460d98c3890f300c4017802500564eec43c82b7111621bc209814f18fe22dc4578473164209fc44b48798dbe053a3f8c14f0a5a3254a36886f10f2220c3f886990256225a3f8c031005e009401593bb0fe2053a43cc031005e009401593bb029e1a6c3f8cc7f10d11e4e34c8c7e890b1a6413f436999ae23ea15bc14f00620094015802f0de21bf41b44231890a05148aa414f829e) (ReplayFast.packedGroup 6 0x292c51983e10d6a210c4258845109e1e743e8878b0e2e09cc3098a4106da0e1c4ec846d094207fc107820b0422243449a88d309262e7451184f9071a271458786b705210e36199814f279e096c700896d06820ab44c98519016e150425443878dda0ccc355814f09b613643658f83161e1a744e28a19025604a448688d3045e2ba44b683410676264c16c89aa86db1bb419986ab029e14bc209836d13b21b2c58789c5085210ac4c9890d05b202dc4d5831306762efc4b6436d882a109430e89c484e708b401a86ed149628cc1f086b5109e1c5c422878b10861e7435584db09b2135c51d84df143209cc4e286a11f0619fc4ec86b70dd20a44209835fa7d20e941dd9660852311b47de84a102ea07fc1058211126a5824469427387c21bb41998f09132609cc9e7826512da0a44250846f08da26ac16c89d88523053c0ff821115d2234a139c38307c2053c01585270826126c2158415121a276436582d9082226ac49a80df067625b430b8a4117a6234c18d822f01a904fe01a822d027e27cc3c9838718c504fe4f2822d13e2087c13989e724ba210c422884f0f1604fc1c6835e827f279c26f89df09b613643658f83091a1a844d783db27c625ec16c8291133626bc4f384e109be104c21a907d11e205fc48e847b029e25ec47880b7135e0f6c1c186a30666193c01292dd054e185c1a889e90f020a545e9808b0f3604fc097427393ca1a0c36984db09b20db210fc03509b6136413989e513e2087c1c389f30d060db635888450f160db47c1869d0b52277a1b6c9f306da0e362d48ce513bd0db64d784db09aa31942d493cf13be096c882421f84e6279411689f1006a053c26d84d913ce137c4ef879313e649744268715071a1a841d78f830c6225ec1b686850826310c9f4821f29c2231448e895100fe3a5c0b1438d806a137c4ef879324ba21143c5838c875f00d43c989f313ca053c26d84d90d423e0c318897b06da0ebc342c0910b5a116447843af829e104c9d28c42871b27cc899835f935e3194148c5f1279d09ce11684db09b209cc0ff86ed06be28c451983e10d060a4451286b309be21144278a110f161c5c6b989cf1f061a844da842d27c62f8c4508984852328c43768a330d060f8401a86ab029e0a443598a11109e1c5c6b989cf0d96123458789b5085a04a424f8be306d2232c23889a3124e034c0bf93ca86bf08b413984d704160d7c4988b9d14420e343098a3f09f2196c32c85d31df50e361af8273041624c410888d1028a083c48381ff029e4bb40a7852f09b600c426b865b0cb218842548f1323e50d7e1398211041607fc1f086b5109e1c5c34d835f075e0e3220bc14f004a00ac32d86590c32093408881fb028a02821d7c4930cb6196412681fb028a16821c6c3e10dda24d46b9913312350d7e5ce8593117509de3788d0684e700d4116827314620f8413b829114221a1c359884f0e2e0d7a1c3c69718fd0d7e1d584a50dda11bc2368a331346273c21782d913090a4651883e109b613643c9869d14663e0c34189cf0d663e6c6b9427794620f8401a8a2509be1a1450887931cba1acc1d7847108de210c49389a3102e2e746478a1d1efa289a139c6ed04e60f741f08e9707aa25ac52588d1137e16a450b92b104ee09ec4c78631147109ce376827307563c54252841308de11b414889ab122e266421886cb08222392148c273094a11b478a814f2266246c5ce83870b4109ce11687b31036211c3bc86b504e608b451c84db09aa135c1488a3f0c2e3c4c4b5865b0cb226a45ca8f8d0a223452148c35f0a1a4c9c148435f97ba0a464b5814f06e2135432c824d06be26a414a860b0a160d4c68a82cd196d09ce37687b3108e1ad4525877909ae184c51f827305222f7430c896a8523144428686591db509ce0a7861912d60a4c9ea88d1045e098e2d68906845b08b44ff829113ba0e341318a0b07c21dec20b86ed141a226c4a18031004a00ac0178d7307563c544e584130862247c365841104e5226e50689dd14160f840a7852f00620094015802f03fe083c1058273123e124c0a286b5109e1c5c6b989cb0d9607ce0bf841103e6111c06982e08ef727744ff8a0b07c200c4012802b005e1c143bd820f04160844139891f118e491c54089b1132a272c7cd87b68ef7283c2398a0b07c212943d98847256612144fb4263845a0a441c6826313ba27fc50583e10dda283420b869b0d6a210c427879d0e2e226c3bd891f2496104c21693e913611dee116829113ba0e341318a0b0dda283420b83e10d6a210c3ce8145029e08943bd489b829e07fc105891f028a1dee976895306820cec4be899d05b228dc4e546f1973a166234dc4d909ae4b9220bc5a313ba1bb450684db09b2105c216841b1362272c3508f82882f27fc50589dd0dda283434188c71d32213c38b884b0ef608441f0814f09b613649228b8f0942247c4ce846d1396357c7c182d90d3a226a131c9dd13fe283c2398a0b0e0a0f8420b8263118e08444a3426393fe283c34d89f70b26098a34dc3e108e600c4012802b005e4acc5908843109e09cc38b924d0416247c54096d31395105e50784d909ae105c242869b248e26c420a89cb1502247c40985c113f11a6e2098031004a00ac0178273085610644d889cb0d362fea20bc4850b450e36148822d0e120e34148822d0e15)) (q (ReplayFast.packedGroup 6 0x10fc4868291031a056434982308687292c209870b097e12f429385210aaa053c012899309523e44061896d088211e41a14263890e053c29784db0062136408d8263083a3e0c34e82e11432301409488d284c7053c1b58c03046f14642d1421f827e1c2c24385270a4215540f9822d029e0094015821f145a0db41b4836b1806232c131843511f608dc1af426385d20e4c2f3814f09ae046c094850b04c61af405b8e5286d30da4516436d8726098c22983698c5e2612131c51906d1087e0f9868f027e098c52383db0d6a21143c5821f08260e6412d84db05621a742d48a14843f04fc1318a47045a07cc1ed86b5109a1c54385839309ae087c285851106da263474d8f9103f2382c4b282ef05a602421b6c22d0a2204fc243814f06d6300c4678163125e08ac26484830b41098e09f870b090e149c290855503e608b40a780250056150c1b68263023610d42108433120e275c4c78233016e1b2c16c836b17ce044c2088a710141098e385838d08a6098a1c6c62f131d0db61168543027e1c2c29385210aaa053c012821f097a12fc1b6843f0882225a1b6c1f30d1e04fc11691ed108a1e2c1ed8543043e104c1cc825b0e16149c2908555068611e41b684530a3216a42d688f486db104c1c984db09ae0ac434e86231e2616a43c743438e1614bc018829108a60b92148c3930a3205dc47a81291171087e09f870b090e149c290855503e6053c012802b023610d42108433043e0dac601829106da23aa148c4db09b23e0c34e85a2843f053c29784db0062136420e8f830d3a0b844bf8c05025222f20f9c13f0a42149c10f8291090e1bdc2aa81f3137a26d41a183af029e0094015836b180616b4473836d84660d7e05b8be70142044a1a1c42308a60e320f9c527027e148414886f70aaa1aac0a78025161e07cc1f4869f09ae0e8c13d82771a5e5b0c1e5808d0b410a4610f813f0d560d0c1af89af161e1b2c4e4836d04ee1094148436d89ae0db21afc343043e106c4df821f06860d7c20dc13f09ae106c1b6c36d02bd106e3558b0f0d9604fc13b8291085e106c4bb436d87720fac697435f843e0d0c09f84db09aa1364211835f18ca3e0c24685fd1b490d7e4de83e10d061acc421879d029e0d7c1b38091067e265c16c836c884726f41d7c62f12e90d0e10f8343135e04fc4de89bf1d2a0f8435988430f3a104c1af84db09aa18bc4ba82790c061a744d985af11ce111c1b6ca3713590d7e4df89bd09b6135c4a28623068e3c4c13989968687104c09f82770523136c26b8f1318ea0a444f68a47134e259419d827285231aac5878c7509ae136c78986cb0522266c4d48999127e36049e9429198ea0a4419f833d12a10a4626b84db0d562c3c308828d18ea1ba436586b709aa0a444f889511722096c6d2429184e6275c4b583dd0f3e18744c742738d060f8460686b2843f04fc26d84d71492292c4e2821f13e60f84139841304ee3c4c63a89ab12da0cfc5f18f9b27bd09ce13982778d3e136c158827b0c4509ce3558b0f13e61b2c4ec8a4909b6135c789861118ea26ac1dc833f02be0ddc2128090843f1aac58786cb13b21a7c09f8a491496136c26b83e9043e104c1d1815f04b609ec4c9896d0c46108c1a18f13121a26ac97792df1431087e09f8a49045a053c29080250a4e1bdc51985550a86046c0f9c4bd097e11342278896827f1bd4379822d04e604fc0f9842d083610c413b842f043e104c14891331afd0a4626c84d706da0a44350835e86db1aac26a8b0f0d962f4413e8976852308b426c84d719d20ebc36584111a0e0a4426f85bd1026287a148c97f05b2267c19d94e112ad09de35584db09b2239c47586cb1f062c3c350838683e709cc09f82771d2a07cc1b683e1052223ec4da8ef1159a1e2c58685f10a322892148c27304ee07cc148838d8b5a239a148c13f04e607cc1b683e10d6a21143c58b0d0b5a16a447a827f0d3a17c447f41f384e609dc09f814f09b6136414884e1146226fc1c183d50d0a275c3658f83091a1a7451c838d03e61ecc3d7878d161a3c24132898f12d6111c16c8617082226a451f8f0b12622f4c468438d827e053c238846f126226a46478d5f0c4107ce0a7852f006212841c681ff04162344498814503e51a161ea814f08da1aec28c8a390c6217c44c78b0d016e1e243c5879d0f623ef45f284a08a33135426c90fe89c309cc13b8e95027e0f84359829109aa136487f8845027e09cc13b821f0d0a14644db88430f3a053c36a85f10c62364405b84e1135a11b47de8be524851386365844705b210444cb84e112311466422878b10861e74199814f161a096c28c82ef130e28dc05b8f2106251466422878b0a311a163c58a25136a14662f88b0c89c3082c5c7447b9dea3da4a4a4291827e09cc13b821f0aea3a54199814f004a00ac50b89b307c21acc422878b161a0a4430c865912ae0d044bf80b70952540411780a0852317c4509427784e608b409f829104ee339467485a9142e0f8434186b31086213c3ce8717146e0ebc36584450822341c105924a875f273426f89d0871b3a5c5794277852209dc43c8ce5142d09de09f829104e60f8434186b3109e1c5c1f0822d19ca0e1c1018276870f23d426f88fe86db098c5184291852233942d142918c2613640158527173633942cc4273845a04fc376821f0d56) (ReplayFast.packedGroup 6 0x56426b8d2f029e0dac1dc83c51806132413f910c844f056409f814f0a5e00c43818701047e089c3868be6844f053c0ac813f0e061c041b5822709ae34ba11dc92111b216bc49a422787720f14b60417789b6135cad0902e82b3055409f81590e061c040bb8227029e08fc13c84bd095a2f84115c43f005e14b4229818d09b613541b98602844f1c0c25e8413029e08ac2fe8ca1094e089c1ad422b89b60ac412d827b1b2208ac0fc8291149508ae4e2862f137905de09f81590e021c0c0aa84db004a572c115866b02ee574415841778716053c11f852d08a651b411d8176845704fc0ac8703097a12b4380814f047e0554297852d09b61364017822b08a62f8421f818d0da219fc1b9c69d02ef05dc4838c53012505de2298177046326cc4e285af11cd05de229802f0a5a10fc0c6814f09aa47b4421879d06e604ac0bb8693139a286411883fd197d0dce2ba88f4845704fc0ac87030e02053c11f841302aa148426d802504562bf4158869d18621104061837319aa024c48388dd1f22239a1b9c97f12ea04ac470436986fa0ade0a785d51a3d08ae015802f1a16516a0acc15509b6135426b86970c060564163830b2b723c443114159827e08ac38481550d2e136c26a86030a42149c4048158856b136c26c83c3079e3fca0acc5d9049a053c29084a902224dec18882cd02b108ae29085270dfa12f42aa84568407053c012802b09522ea4a80415988ba516a0aac1550cb2149c0aa852128c905561018485056e04fc101822d029e136c26b81550e021c143278373049a08ac1c3807b02b2164c04c86211b0a18441e5828d011a0da41d182b5143e170449443a3936a16fc48c42b5856a25742df8912856b0f5c15a4369949a28f44e3961712dd0566116813f056e055438287010c9e053c1b9824d04561044116813f02aa1c140a7870106e60adc327824d045614bc01884a719020562115c14f0a5a00bc26b822b097e08cc0c480910236142c2f48eb506362eca0acc13f02aa1c140a7870106e609342538203070e01ec3808617006a135426c857f0cc61a042d0909702a20da4358884d0e2a05641d189a30b7e245a0acca3511aa056449b43a38c86289c2df892a86d328fc5268643135105561d78154867f110406141558406165c116813f0406176415b84110e06196c2ec838700f60b3416a814f095200d4297852d0a42136c01284d909ae0554061833f0be20da4350916108861b4433f8d7d0a1635d21b4c36913e207e44d7436986d207e44e389c5117e239c2398b2282ab1c0c32d85d9070e0b342c8814f0952093401a85cb19ca055465b85f1147a28e44f389b71e1e11cc9144155829e02dc0c882cd0ada05545af8e9d18f239fa0aac14f016e135426c802b005e0e8c285815502350e8e0a780b7032215b426a84d9005600bc1d18155837a118c2bf81f50cc6055420190968747135c08d95491da50ade09f8203045a053c15b83b10e060e8c2088371070e0b3432784d7083617c465b82f3083a142c9fa8ec4883b3f9c763441b99ca3aaa208c02500560284ad9838687470e8c2cb820287630e8c1d7c6ff07310e8e09f82b70e02053c3828373070e104c2978031074630146408c0287471c040a7870506e6009426c802b09ae02841f784c9078e59821c3cd1f029d0ade09f85d90e021c1426b84d90bb2053c11c85a10b1e0f2c15b814f098a0dcc26d84d72a0218446498621060e0b5a15bc14f046608e4296802f045606241b984130056328c94c8fbb06262fc468742038406176434d4203845a04fc50d83990746196c6848881029e0ebc32c824d0952080c63186ff19d2137c0a786310b5a25fc05b8386840708b426f8683029e14b401783e108e61acc42787170c6225fc05b83870862080c2508d07041a07d415b944b03190ebe2ba8a1287470e6437c869a87330e8c31242b7856e23220acc3e702c504fe0ac813f07320e8e63a861a8733056409f862486db425c31243699a06241a19fca3b13ce28e446688ff07c210c410683b0847719ac13f421f89b6136443e415982b21a5c26c84d70dde07ce13f92e482b3135426c857506da15d426a84d902b243fc50c4159827e07cc0ac86f7043e104c2ba836907b6136c26a91ed03f2213c12d87170476180c19f869d142908ee8f6884f0e2e210c3ce81f904b60e4c0a784db09aa135c301869d133e3c4c311835d047623240bb92c711ea24845508a3713990da626d84d513be1a740fc825b0c050d7e04c9376847708ec574433f867e2f8a10fc22d03e6056437b85e7043e0da44f9835f082a44cc4ec43698dee0da41c6c4d509b215d41b6d0ff142d0da634783930bce053c015852706be10b421a8c6511e21b2c16c8411046a02dc06f899b0baa043c085833306ce01ec7d28d6c86bf135c9df83438bb2142c76982638aea43c40d491e8843f04fc0f981590dee087c13982910bb2098a148c38d148d09ce1c984331e35098e09f81f302b21bdc10f852f09b600c426b82630c463c4c1704263829e136c0fc825b05621a74131862f05de27b4139809106ba269a131c14f0a5e00c44bf8129117a2ba41ae82e0843f053c5248a4b13e6264c1f0834508523e44914809112da11bc1ae89aa82b307cc09f822d029e14b429084d50a4e00bc2aa870b043e2924519854304c612fc1a182e908a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264ae583430b3e05140b8814f013205541a2828d043e176426d84d91fe618943e0813f0dfa053c29684d5005e1a5c10c8bfb04b6516c113818d204e080a0a2c345043e05541a1859f051a17642968177056a0eec0a2833f1b162fec34b8398867f04fc29684d5005e062481388d911ee170448842b589ae087c2ec83430b3e053c0b9c17325da0ee4697417789b613647f982b5077a05ca0aac3430b3e0d14146821f0bb2053c297852d0a4200c4012870302aa05dc1b7811325da38041e7823106224dec220844f0da231ac144417789ae05541a1859f0e060fc410f85d92a1a34ba0aac3430b3e053c04c95cb0c4618942f3821f0bb2136c26b8f1102ee04fc381814f09aa03dc1b584bd039212c40aa4177827e1c0c0b4808d029e026424a8157043e17641a285cb09aa05dc209833d067e3b640c981a91d7608b410d81bd0ebe45f472c433f8caa291c4b289bd1f2257b219ec345051a087c09f85d90b9604ac26a802b0a4e135c77c8ecb1dee0cf47128e8d01be15dc72542b789b6135c78983c8851b04ac1a1813f09aa0cfc6ab9270843f0d0c34d412b8686136426b92e5140e087c1a2828d025631fc50786410b762672095ca07141a18ac506821f140e176426d84d50c06220c1a189f71416053c13c827d12a626c42a9812b13ba0984479421f94161a043588a07056e0d0c4fb83610cca19ac0a784db09b21a5c7f9821f140226c4095812911e6231c785862d12f90d861a189f7029e28341b0841306ca26c40958129086623cc4638f0b12f90d965068a070d3e18aa1b0c343141a27dc0a785a90b5e27fc47985d906c21a7c569836486c328341a189f70b5e23cc421879d140e26c409488c70daa053c317897d1e16098405b844713ba070c4e5846d17e90d16290852728c90d0e28c8398867f04fc26a84d70e9e36b219ec4cb17910ade50386ad0d56280c31e8a0e851b04fc26a8dad24e2195c1c7426f84de151a13dc33b134d09d650c8a150c5e25fa139c06326a9098622993a484630eec8314203920e23c4473820303f108ae49e822b12ca0d144a8422d9206237419e88e484570d0419a899a844f117c55f421989b60e8a101c20311ce10644d642038856105447541f3949227cc1a3896c82b305644f98273135d05660ac89c50852264a0acc42f1e35055648688e10c5e240a09fc15902aa196c09f86970df2136426b81f2827f14842938809027e0554101822b0432053c2908025005612a468f80a1044e08b42408c03087e0cfa116c219004a00ac050813f029e1c142cb822d016e08c44ef89af025623c2118c231137e285c09589068463086411b813f02aa08ac118813f0e0a0864344815902aa184c16c89a506d20ac419d812b11c908de4a2895702562372116c219004a00ac050813f0e0a16540aa822b02b200d429084db09aa00c414080c30c0619bc3098681045a08dc1b9848b082d08de03d8237147e263c4df8a5105260984b264237829e0094015823709122a84a0c8981051a0d041b4422d93e627c44a889af12f6098413981f8844f053c09f8155040608ac68f8219004a00ac05084a9049a14bc0188227045a0b9211bc9a506d20d0449e422d827e055411581590bce08b40a7852d005e02dc0c682370e0a16540fa837306fa0e341ee86b510861e7413a88e7122221cc475427584ea1064600427589ae0d0c08d423789b2135c37f851925c908ae0a785d90e0a08e411b42278406055409f8c310c0e053c25480b7062208ac2324203843205542f3813f045a053c2908025005600bc26b83930c3a2bf410182751986028464681570952030c0c88a5e8407055457e861d0d3e08640ac8035027e053c01582030e0a1a9421e83e9180613247dd8c932a01080e0a78521004a00ac2ec82031a3e030c05084451f9908660ac861902a9056609f814f004a00ac0ac821904f6188c11387030e0208fc0bb80a1056d09fe46e88f1068e240a113c227006214bc13d95cb02aa1a5c26d84d9004a09fcae88bac84ff09ec26a957084f70e1c16a814f013208640ac8155027e136426b827f04f60d8434e83c7222109fe0aa84db04fe0e8e26a9526870f09fc0aa821902b204fc0a784db09aa5b6ca9383618e061c041f796c084ff0864113815902aa04fc2fe82cd059609ec13f87090bb20ada13fc14f0a42149c37e8555049a5404649811084f7053c38187012d820efc3524219844e055409f84db09ae09fc311838702aa0e8c13d833309b604fc13f8afd04b6188c0a7802b005e135c1b08611051a08649298a4d0c8226a210cc3e5043248c21d1c13f02aa09fc113896f0c4625940a783a306c2190449f43a389b6135c1c3cf1106ed09fe0a784db09aa0dbc3818697058e180a13dc227027e053c29784d50062009415382812ae24b64381422782aa135426c82270d2e15fc0aa82270d2e136c26a813f04f609fc26b860304f2188c0a783570c220a34ae584d906660b7c33f86c504b618740ac87090baa0e1c4a58951128a21a44b24387870e27c44ef92df13350e1e1ee82b30ef21ecc43787b70fe10df64f089f50b82247213fc5210a4e202413f437392b225bc2e0891286b70cf41a3899a8563255c4ef833b133d0a462ec811084ff04fc13d870902aa136c113869709aa180c13c8887040509ee0aa84db044e1a5c26a860304f2) (q (ReplayFast.packedGroup 6 0x196c0fd929d0fc2132c58d82070fc6405ca7e8ba504061bcc37f874b10ca218c430885b0d7211cc36c86b110861e741fd840710b1081e09f84d509ae3ae42878de48407132c42f8796835703542e881270c9e2174265935c805f2abc6f2402b824e035432c84d7027e135432d814f0a5e132c0158f031dee174494e87e30fc22c6c39487331d7249fc74780e11cae45bc0d58eeb261a3bf2015c12701aa196409f802b09aa196c327814f005e3be410180e11d2249fc18d873b1066191c27c8272840704fc26a812701aa00ac32c802f18d23962017c1270c9e17449c087e10e664634017885f040506ae0d582fd016500be32793810fc6405c39487e10cb600bc7ec9319027e053c26a8e5101c217a2101c4cb0e9500be1018fd9005d080e09f814f09aa132c0708b1b040340a4732402f827e053c297852d09aa132c018802f163638b42038cd5031e2fbc173402b824e196442e80d5024e04fc0a784d509ae00ac78185cf0cb627fc77c86ff1a56212450589dd0e6a1c9c4458f5d12a63a441a080e120023962015c1270c9e009401585d30a9a27fc3f586f90de61d9c5068a0b141e222c05081570b2e16544fb89f903e717042d7821482b3250431a4145a8b25a3209cc50f1efd035606a8139024e04fc0a784d50cb2196c77c81f31cb205640748c8d028a3a420f9c13f09aa135c781814f0996038c0948e9082b304fc26a8e111df2135c7818e5902ab029c40c413981aa176409c4145854e307209cc4cb0b9a217cb6a412ba052034206ac4cb024e04fc32c84d50cb63b2c09580d5028a1e5c093864f09aa04fc32c8ed90fc604e42a54145827e135476c84d71dae053c053885d1f46143c0708df08273135409f81270cb2173476c412b89aa04fc26b8ed7099604a6054806321de3d3a093c13f029e135426c802b0a4e135c1a1812b043e0d142ec81450b0216542c78b9d02720554094884b0fa2049c06f81f30402080c6f88c7701ee0562101c12b068a04fc10f85d9028a16041a1859502aa04a442587d10a4e2e74015812701be07cc1008517109e1c5c2e5814f09aa00941398dd71f7631dc0508e7b01ee0a9c7128657253a0bbc9fa88cf125e1fa49639202840304fc26a84d70a1e3b5cb758e8e83e704fc26a8ed90a365bac7484127868604ac10f81450b2a055426c84d7027e163c09c83450bb2053c26a81f306ba0564093815d1ef2233a093c3430256087c0a2859502aa04a442587d1027e049c28d412995c21ad41f388c8824f087c0a28595024e19444674127868604ac1a2821f0bb205142ca84d909ae163c09c815503e6053c1ae8159173a049c4908201040e23d44ef82610dfa09d2093c12b02aa0d0c1a2821f0bb205142ca84d909ae163c09c81f3029e0d740ac8b9d024e04a4101821911b224649e28ad3125218b448a4219843e176426c84d7025605142c781f3029e0d740aa8b9d06860d142ca813902b2080c10c820711e226bc9e28ad313ce18b44bd4219878e1bf4118821911ce2f8478f4219829e098422789750c5e2712101c92f120626f410389ed089e08c20acc13f09aa135c76b8ed902b2143c50a88cf17d64f820f9c4d909ae05142c783cb1a5d055626c84d7043e05142c783cb173a16541a285d9068624c40aa8d2f11a2291c50b814f06ba05641008207120e27c4118844f025226fa0acc13f09aa3b6432b8eca82ab087c0a2859511a204fc5ce8931148e0d140a784d50056149c06f815502b2081c4f8836f1ef105660958345027e087c2ec8145173a24c42ca88d10a4e00ac06f815502b226a4523814f0a5a13540178e7118ee0b4c0ef8ecb01a20ce40c481bd274a263a0acc13f029e135426b811106de27c41038ed72c223b620aac21f025605142ca88d1027e2e7449885d909aa009401580a112d601fc6f881d71bad051610f81450dee1bbc1a1859f068a1764095814f0a5e00c4015852702aa056410182190c4a07cc11380b70216037c8d882288457502c9e34227866604fc37b86ef0bb2053c29684db09aa13640158527005e0c0c08580df045206347c1869f0962239c48688f1120e0d5447241f3829e044c0fd80b703e60ac42d7827e8433053c296802b0a4e00bc1b38113022202dc06f822922660632101c159028a0d0c2cf814f09b6135c78982b706ae188c30d827906bd05660958345043e04fc0aa81450dee1bbc1a1859f029e136c26a84d909ae328478982b70c46186c13b83f306ba056416b8ba50bfa3e0c23141fb827e135426b8e031df205de2878ef682ab087c0a286f70686167c0a784db09ae02643118f1302ee0554adc822b040505560a783430b3e0264312817102aa1a7c13e83a682ab05dc26b84db028a053c1a1859f0132188c789807b043e04fc37b86ef0bb20d1426a81fb185e086411380f70962070c0aa88dc844f149c01580df027e053c26a8a712c9e02dc11d4219829e149c199821914e202dc11b41fb89ae136c0a2814f0686167c04c86231e2605a410f813f0dee0d142ec84d5092607ec075820304323de44b2421986b609ec4f642038686167c0a286ab02ae0cf20bbc4d709b605140a783430b3e02643118f13027e18940b4807b043e1bbc2ec852d09aa00bca318ca1157e08dc0aa84b1204e413c0c68189091a07ea0aac22d121a241caac8af8828b0d0c2cf814f028a) (ReplayFast.packedGroup 6 0x15041a1811087470a74737839985e6195ca1e86db0cae405c7df863b0bce13d42b6838d8b9a16c21c3d5150c750df699786db0fc6405c1b5c5cd036a16d21a1c65706860df41b5837d070e0bcc29c8657208e179c1c687351eb90e367df952c870f14e432b900b208e3b042f382ef02b10df629c8657053a39bca4882f310461db4805904722da39ac2f3856d036a576c00b819a8687195c14e837d06860dae1b58ed286870a741be83430cae0daa1bec6571ce639bc7388b530e8252421b9c29d1ce64834738435b8cae0d6a145c091099e194436d874b103e0a2c319436b928252421b4cf5d1a561cd21b2c1a306b70bcc1ab43439cde2b5c768429d9e020a72158c56d17150a7615883431ece0c2414e835b0ca23d9c1848f6d03220ba402980b906ae352c8df4361817246fa1adc1c51ed90a7600e829c86af1b6c60f43438a820934158801d1dae3b2c7bc8df10096133c6a980b9068646fc0684343809602ac58d881f0fbe52443ad8ed1061202fc28f96c5201d0ac600e80e1053b37b46f984cf0caa4cbc32a87e30fc23efc58d949101a240a46f741238afa0ea206ac2fb05f238da00ec123003a0a7428780d505620cf628782b392d248ba158cd2d1c2d0356091801d00760ac414e805d0a1e150406a8b7484df3f2ca034123803a00ec158829d024609bcb1885e70ca2482c30295b726910a8e39995c684df143c26782f9245e1f84137828d963604aa137c9691cdd093e58d80d082473c04158401d803a0ac485d81231c66413414e4123803a0ac414e90bb0ca2350c69f833300ba143c85187e10e663c04735923d1d6e00e490582950a1e4d248bf83e30ee90076328801d04de38e46a68d5106860ac414e850f0a9248243f087e50e661c7c41d828d1ce10076137834305620ccc14e850f0a8209744158e17015219449338ae50246017428784cf2146482c9a4917f0fc60a4c1f1801d0566177c127877684df0ac414e86510a1e09bc2678541058e0a8c12e8e7101524ce2151c50f007a0a8a137c50f1d860cf4327826e867b00f4287920b269258bca2742b1853a017428782b1067a00ec1ab8e3501ab0bec8a89209166203521abc03b16e20ab45e69348867b0cf48268e34867b48fc3f187290f764354719833d0072015491f87e30e5243547df865726920a9c2ff865729220d567f78e36867b143c3678e3885630a74158833f06790d4e2a09704867b143c267922f0ca21f8458d80d120520244015963e85630a74158833d00723afc328967726910cf614e82b1099e195c85187e30fc23efc58d949101a2402c8148ec08563143c2a082b1067e3b2c12694071e3a39b2158c50f0a820d4c76582b10c9e0cf2158c03d1d7e143c158934886a700e432b850f099e15049a490a3054e1f8c3f08fbf0f761ccc1a98fed0bce139c58d949101a240a476843539d8609347ae8e6a868b0bd49044343806e00f471c433f8a1e2ad4101426f8b9a09ba19ed70504dd0ce62ba9266856b1b6c559429d853a3b1419c828d1ce60ad471d854100f6042c05492330e4e19443a5865b11510ad619c829d01720ad42888ed71e2e179c5a585391ab6014c838916d1d8a0ba417c8f671da618a4204832306ba0d8c69742b586720a34739805b053a3b146ad80b90ca2583491e8ed7062a014c29c90ab22da41c415a83030c520be42048ed286730a747628ecd06722d3c71d43398672144476b829d1d8a3b3478b85e705de2d2a19cc29d1d8a3b3401d82ef23ce195c76b8339241238ea19ccecd0cae3b1417790ab056b3cec2a4429d853a3b5c28882b5105638ea15bc5a304ea168215ac29d1dae00f428882b5058e014432890c1289d0ad614e8ed70a2200f42a08ecd049a195c739934b05630a9c151d4ff289d0a7685d8ecd0cae402c71d82f5287e401a146c5411e022dd4056828d0a822dd412e8db705f63b5c85d8ec4851b15045ba803704ba401c3978729104e1f8c32893252af6196c99685cb0da6574c769427f81d62e2213ec1bb080e51ea13dd44729060d2a13cc6a107d60e9a0afc45b02bd09de0ef81a1231509d634e906e84c350349ab9249177218542c996ae84770c247b3423781c62cd2119c40f20e108c61cb94d92bb508b61a98efb0a22381209bc653178104c609b8005026108a60d285d128b9089e3ce93c6843f009414e82a3006508661f283db17ee4f146244207878a1baa101c50f1e8907ee2f385b70ada4c3a0d5c4070376053ea2f82e6827f0b9c22182e0824f115426440d5a85256ec80340c384660982046c02b1dbe00c61798ee480570be45bd4025824e196c0a781ab00560354093813f0a5e148426a86591c223be401882a7055a3bb4012831126f6516c2229074804b049c09f86590356135477c802b1c2203540a78031055a3bb415381ff0a42009408d849b05e60c1c061897b28b61bfc9778231011a168a018c4d7027e13547818e1100ba193c29780310406046c0fd8eed00760bbc0ae80810e461e141a583152db1080e09f84d51c22126c17983510f061c7c0ae84d7027e13547818e1100ba00e404041fb89ae04fc26a8f0300ba148426592e71d7600e40ae80ab1dfe02020a7c02b01aa07fc0938659029e196c08941ab8a8200ac06a8127099617440d5865b03f64a743f082030df2217c3a54203827e135426b85410ba2))) (q (ReplayFast.packedGroup 6 0x1156827809d0c2a18642c98afb15ba13e4573415982b21136218801c886b2e7c0de81111ed910c605484cf21de4632215c3dd1e662e520acc01d0ba605642679087086234c499287e31f7e10d4215844d1ba637345cf8dd5089f0be43f9444d9f7e150412e8de12052110e01587f3012110ae00e85d308564c92220cdcd2052375221ac4cf1a6215046e88ddf04ba37dc9fa90291bf110ceaf094d08863133c00e85411bae09746988e031bca4fd4217d0291c110ac6158916c8463069c118442d8cae5aca215c7e31f7e0bbc8559578885300847ff44258a1649cc024944c8847371404882031c8110862b691ba883b018c0d793550833475420c91ce883706bc3d58cfa88331604a6242d98076057491042a38b2e164c56c42039742483c101427fa05237920b8c1af0332378a0acd293003b05c40ac8e3b003a0a8c6ac8d550ca20b6476b90bb1d8a34b417d827e85b305c40ac93eb1c750a8e0b88ecd0cae056471d803f29a509fe28b87cb014e00fc9368feb0e4e1b5436c874b09a6134438c421f88165af2102c30b2b6105c60b882052176087cb1282d9043e05c400e854104fe106416986511fd23b04180926d05461c9a20cd6251cd51056ae696ca843f05640b88205043e42ec719421f840a0b640ac817119be0b4c05c821f064a105c60b421f82b2081416c817119be0b4c02784cf01721054ad9865b0c46179c2fd8d2f2172095c10f80d1023e5afc85b441585d2105406a441785a60d8c1919090882b0b4cadc42d982e2007410281591b7e42ecb128dea82e308140b882d9082a05c405396231d7d10560b884118cae25521fed3411eb900960128bd887f7009485643f9804a2c521f8c025150d054e0128152828700940a143e3804a51fa1d8c0251fc10d5601286c0868700942994033804a00ca16cc67123450b56883926c82e300740ac8dbf02e238d4102804f0bfe0b341a2835482e3056471a84cf02e204a470b4171803a05646df8e351c6608140b883b0849f0a9c16082d50696367c87b417180ce0bbc32b8cdf099e02e41a183e30a3e148c2928171054e0b0416a83f101be0c5416c90810696530c127877e87e3337c05c8d9f01a22c6c9c8417180ce337c7fa816902e2420406f81cb07e2587406843f1880e57ac6cf434380ce195c0278cdf01720f8c291852520060faca0c82a705aa425c1f880d121722c6c2f3877f1f9e0d0c1a543f1880e367ca6143eb88060cbc17143e3a08e179c5a543b19c6a38dc1a2c6572922209c3f4946686870c54204420582b200741a18205068a25e46f8802512f203ac73880631aa602e4b128ec3009a094c9ac8b55059250942fe85f70cfe42bc019811f01a22f5c11e4345803a05641a18205068a0ec46f843d78b9a2b8a1d8c3b11d8600fc166804d1d960bd4985872f104e5614abc43b19d960ebe053894c868b1504126834505ea39b40d983f8868b150412696852d0e195c7364205875e08142858ed105fa178a102c20512f23b4417e834512f203ac73894b31f7e504c9ac434592f203ac738806305fa3b0c020901f1f921c9c39987c5221d08161a28ed11d960bf432b8bfd04090d162a0824d068a195c0488e6d05fa5a1a1a2c0432d0a0d1417e8090875f25e46f843a3858a013458e434382b215047d1834286a70c5499a43439c72173492b428d861e09441628b93088a4082145d27909c509c61d48ab0847b046489490ce82b308f40ac90dd04e1048e0918ab084e308f40ac8f67061209c41a18ecc84e308f40ac8f6706120a340ac80a904e20a2c1a1c34304e1056611e827102b20a341a98ed7099a0e8c1878251032206f42ba804701a22c6c08c873f05a627bc09743a3899a0a340548ed306e706d4846435381520d4c1878d2b0e6a3cb416995c486a7012c05c83531aa60b4c1819405038a028e79e809f01464d94b6443538a1650140c8857517150a76a5e922e84bf54145a4415984e20a740ac825e853b09c41a183af01210a3611e837321ba0dcc14e8e6d07ae0e8a138c23d053a00746f9835321ba3db40c88f6704e20c246f7427186b637b211ec01d051a03dc6f9829d1b9e0f8c81480d1061e133c03180a9195602e41388df10a72014c85d8deb047a0ec2138c50b04e10f8e14680f7003a0f8c6f943e59092207a1f1c3e31be237bc3288303217637ac17c865b1e2e0e5c60c85fb07510f8e6f786db0a16583491786511bd61f8c02882c71f7e58f21a9cdf10a162e346e7428d853a1504088835307c6097e14e8e6d01523b3403184cf051a14e4805904722da3afc2f3856d061240a47e980d10322011458d811921721e6439f825f0e210a363288ecd099e3b2c146946887c70d4c14e854102b204421edc01b242209b21ebc3091fa606448b6856d0b9a2d7a0acc65707ae0f6c1f18d5b01723c5c8b685e70af605641778ec516aa18021f1c36907b70a74739812b099e14e480590471cd6179c17790b887af195c1eb902906362ecc068436981520da21ebc29d1ce639c42678b53051b0a343f043b1808a1d521d3c31b25410d4e14e854102220e9c04886db076214e4805904706a645b475f85e70ada00ac1e285b907931ff43fc87710e865b921e2c1b501210a2e29c828a87630e9c048829d0a8204441d7c6db1d9a3b2c2858651245e58343f18ebf1f7e0b3459743a7853a) (q (ReplayFast.packedGroup 6 0x2dc05684f7005e161c56d86570a921f8c7df9029089e3a2226bc0b7015a13dc017858702420acc73d95111ced13560dc80fb1ed9048615980ad09ee00bc05b81b91fa60ba462a858702ea1354090922f0fc611047df844e89ab3744090d0ab2c6102de05684f7005e04842b180b6898b3c046ea4121816e542c2628120874b135475941219e020acc732407981f63d942928b13061a01447808253218a446c19186750cca0b1c8108fcd074a0eec0908033288a01e226ac2f90db60e5c264ca9716da2a9a05bc0b72a1602b427b802f099213148058eac8993132480586570a921f8c7df84d51532399226ac0e31626524475944c9899e54fc3f192d0856306fc5ff42718ba60072091c045036a0bac1cb8c4d05d60e5c80a40b7aa1602b427b802f04e213241588ea10566398407182371eda02440c8916d0afa104c1cb83a902462da405b82f91829132e0df95808993133c14e8eac84e302b427b802f2a162a6426284c901ea132c29c8b350656397c1388e628993129c29c805309aa038c11b80bf05d213246ef8ea30cae58fa264c4c9067e378a26ace5f067e3732265d5291cc913261cb8123824645b2158c19f05611316267829c84e3411c1cb85fb04e1129e6f2833f1d4912161db83a089075b44b7444738db616c2212d5052031105e2f3839325c50b66285850f1bad097e2ff8fcf059a01340338424805f028c267801d05b200bc5e4825f099e174c69893250bfe38543f19017210e36ec8238fcf0a4a15b4190930d1c39097e12f84cf1791097e9498e1e805f0074805841700c6174ca2b94f9264a1f8c3f090170e663cb418a9293005e097c7568423a05253f4048402f8ca2108c163802f1fda408481485fd1f26196cab54423955e380a20bc4cf1a62108c239830d01ee4a4c20b8e6488e7133c69892931cca3a0c9fa84788847174c99287e50e3e4a4c9bc8dd6882f118c1d142d98146133c00e80b90846174c16c90871a624c943f19017263201542ff8417089b015464f8dbd1b8a114498642d9899e02e42a0825d05b233c472590871a624fd46e38e2d1ca210b6026825305920096a4780252101109620a8ff48847007480585d3099e15048438d31264a0b643f19017263253b420cc42f1bc9105e03382cd1f9e028420acfef27d241721e4c5891cc90b6612e824c8547126c56440a3889a028a139cdbd193e3714180963a849f117c385417b8bce05ea101c301080e4d120acc41904e5028e0518203049e05641518e1919a6013c00e85d301724c943f190171f7e113c70e845105b20f2470d42d9880e0c0499182e5082e3cf2151c01d1c2a06642e981d129721d7c4018215293e055c2c0859f0ada4ae48dd4159840603ac127801d014602e41518e3f05b203ac673804f0ba6194499287e3202e3efc0ac844285b303ac00e84cf1a6238a2151c203049e028c00e82a30ba64a743f18fbf202e4fd432b80b905b20f2617795ed0bce5be47e742d9809e338c7208159a37e06a48d3856d1f9e13bc2f396c70a4a18d4174815885470074101824f0146174c94e87e31f7e405c32b84731c4e0bbc31a85e71f9e15b404991a6849f028c00e824f1c32109470f424f803a174c0518541040635040758e4b253a1fac3b387e31f7e405c72193f50fc2394417784cf1a6257b4abd824f0bd617bc36a840719d633bc0758e4b0ba61d2c25891a70ae205043f78661108a1e8c570840113a9080e00e85d30146080c6dd82d91c31080e00e80a30405093e71684251c4d080e2a0825d0406421c6e142038a82044c9fa84230ba64a743f18fbf202e1f849fa8657099e093c17782031932327469895ed2af636f42f585ef0daa101c0d4874b234e22142b8919d07fd093e5578dc083e7019c1274159880e4c8c17280d32d99028e00e80a302b245b42b6969282b3028c0ac81f30a7200742e99047054645b42f38415085a45b42b685390ba62d248148091005606bc1e48320885b15b41b04415a2da15b42e9836116a23984a6894d50fe90d862e9929d0fc606a49fd41f38a7200742e982a303e60d845a48e7686c34fd423641f3a2da15b42e98e5f03322d7c5a88e76814700740ac81f306c2028cb5a84152052107421644658db6174c9c087e3202e4032216c1f30ba6024407b8b490606149499287e10e663cb418a91bc882b00740f9806328ae174c75682d3082a3acc17c86db01ee121220ac01d00c6515c02580f705a634d405c841481474a4c76f806328ae3a9416980f71ae2012c05c830301450d86031842d003907ce0f98465084a120c1b08e8308c63a2498c87fd104e113a1b0c42501d6360c070804b06c1118e07b8462890b0c0c5538a9f0dfa1be41bf4483884a120c21284cf1a623992241c4cf01d634c475644258be21092232d29308af39ec0758ede83e74fd423282ef15b6115c23c85d3253a1fac3b387e31f7e1f8432b804b01c2019c2e9957b1092229c44e809d0de616540ab8597116a22640f9889288f340a474444578172119456d93f508e63acc7328d350612115a232d3f50a8211cc232846d1a8240a47724473899e174ca5e929c88db40a473c44659cbe35047524463861e06f412842a3a2da14e4823804b01c2019c827809d0c2a0a8a22dc067165508c602282eb0461115602580e100ce115222bc06701c2012cb74851f1655) (ReplayFast.packedGroup 6 0x16c66278eae8b13163c143457fa1e21feca5b4543872e06c42a1455385ee154a2bbc5cd20d24cba2a9c2ed012115260ef88888a8f06448f54543989a04d2299c7730ffd14be0d48df48a5b148475b4527819e31ea290c1d71a2114668678ea889f74ed49618ed889c7461476c444d8da644f2214d0972831102e14c82d6873706fc08d438f9d76515c76c4359a8c2488c068433d9c225a8476c42c3872610ea159c6750cca15fa14ec03d1e8e139a0bdc2fd05ea024209cc4bb04a60c9ca1283592b1e581c161852b16e5026e1238b11049501ae166816d00d610a4202408385ea02cc3968f550e5e209c041927a805f5bec0174079836e0242035c2cd009a05b47dd929f00d612dc1cd8c46805f01e40ff84f7005d01a602682cd02da01a4050408382f654ba03cc4f7003a026c14e84f7003a01e409e8083027248bc3f187bb00f20acc19e4083a176020a14ec083058e0d6204dc4f701360072139cb551c3904e62a084f70271026e04d8079099e09cc2858651053a132470f429d84e6143c328829d010617fc02a84f309ee05b42bd967b1f750a760418079099e0a746e1433d8d9e387a139c651099e0cf204dc541049a020c03c84cf0ca209cc287809b1b86371c14ed1a30ada326c2e684a716be02ac0da844c84e701e43288541049a020c267922f0fc63efc1398e4b053a524471691d91ca109ce041809b04e5062e0dd840b031509ce26780790106194413980830bfe194490586050072138c9a4433d8b9a27ec2534273a45e1f8c7df8dc3053a5244051cdbd23b23712041c079071e5bec13984f70146020c27d80ef067a386227dc2730a1e133c4469574871f09cc01d80830ca2482c9a48605054e196c311427389ee5bec051808300f209cc09e8dc084e709cc285960c84e7020c27b96fb014601e426784fb01d60ccc1c786511b8e129c99780ab0fc63efc193844f04e513ee04184f72df6028c03c813d1b76133c27cc0a909eb1734b6a415980c60562270c6db1eb1136e33492e4895f0e5c0d88130885f179c2574083a41a01e427b8083085e5bec0518e3f09b613846e144e3854e1882270c03b00ba143c91787e10fca1f1438f8c4b24d1136e03c8651099e0cac26bce1b099302a4253c74b272110be04180792df6392a19fc16f02ce424a12cc6d31755020eb7d8082818352a400e4083810613dc05180c100f219549ff8dc70bb2115470f80e90b9a4cbc44e89488183030404182ef067e13dc051832b0bb201e432b81ff099e173499787e31f7e34aca9f94912af628bc6de8dc503ce12fc491924513c5030604184f7014610bc27b80a302da115488687d50ada15ec0278079199e334c2288657099e13dc2c785cd265e0f1c1e5815302a21f8c5af833104b254fc0c880c11c2904ee09d866088f3405c5d144558152195c99787130fc110be19f82ef0cae01e46dd8063063625049ad844f2af61b8c6e286d30c0d020e03c8e430caa13dc051842f1c320cac6e0850f00ba428c3f087e50f8a1c7c27d858100722f54041442f8caa4e4c7ae42d9807e2b8a13fc5810b85066e2e88ae28183053c2079121009e13bc7e78523018242da090d1210b45047e229845f2279030608f8188816f03ec0dc87ac80f302b427b802f00f259fc0604079816e030405684f7005e13dc07d87ad037201e205bc0ad09ee00bc05b81210182150427b850f0a16380c0cd8de5033e09fc16c80e309ae2c4c5d2427f899e018ca9f87351e9d066e090850f0a1605d413f8454816f030405b81b90b0e406481484250a4a41d424496e1066240847f683b923fd048680580c1815a13dc090802f0336158c07d850b0a1e133c23c933d061e06fc011804b018214942178de501560b941fb87df0eb64f02217c50f0a164cf40258413085d11e609e80fb0a16143c2a084f71bf62e941cb82f90db60c0c264419b88f2066c05684f7024200bc24884a689b30e5c99d8a64894f142c2878dfb1c060b6417780e30b0e129c0cf84d71c1206fc1848a6289af380c32b839888f302b427b802f08f21246622806982da01a488693ad0fa900c6015803088f3066c090850b0a1e380c23c84132bba106223cc12108ab13dc28586570a820df45d243998db607962e69363265d066e0f280ad09ee00bc0cd84cf073203d47b382e918aa3c5c2f3832b217239821ccc0ad09ee00bc07a8f6705d23c5c2f3865722da1a7429c9177037e0ea462a84cf08aa42e472f8e6310820e5c30c8ab883cb048405684f7005e066c26781e50a7245dc0df80910db603d47b380a905d206448b6856d183e150c90e41e5815a13dc017819b01ea11e47b3419b824202b427b802f0a1e07948b6856d1e2e179c1cc84911bee374c6f08237033e04640cd809089233c5c2f384cb09ae2d2a1ccc5871ba6161c0ba8399088107960f28121015a13dc017850f09961244aee8de089230794248812089af00ac1798df88923143c1cc95dd1bc50796090850f015a13dc0178f1722da014c29c81b9017a17d426b8491196a5b1c890857b03ca103c0c5822520ad135e0dc8fd308f30ba478b85e71f8109be0da83568243136426b8121056602b427b802f04de02dc2c380fb037211e417c81b526c1136609082b3016e02b427b802f0b0e3f2c3678e7a89af048415984d7016e02b427b802f0b0e1364b068e8289b3)))) (q (q (ReplayFast.packedGroup 6 0x384a0acc74f00be00040ac82991b6a396c777906121aa0ab40d9872f0e561cb43b887431eaa0e0c2b685430b6e096408d43838bb244340ab81670ae6179c31296db1eb50a66000805f02b20ebc2b6857b02aa17641c1861b0c4a0a6416b83bb0b110e0e2f385f507050ebe000805f02b20ebc2f3910d0c3618940b7840a875f01743a783af1c8e0ab4886815704d6474438e43af806e4354393872b0f8a1c7c02e85d9221a586c2cc43838e9e33f47238d010dfe0ab408d8a830db60e5c1afc5b70a66001a10cd10d0c36189414c835e82b3372c70983af1bfd017e000811309ba017c2ff91a3012f194c2b68add114e2bd457f925d10961f4428d851310921c9c3fa90d52bb238f202fc00109ba017c329874f02262a8c189841302262a8c30d8625088e2bfc14c96db05ae057c30883d307e60fbc427867314b22b4438b86eb02ba4934581405f8002179c329874f0226229c454966e8003025c0ac87150ace578c8b6856d1e2e179c805804f0d8e1264329806d0bea013c00091712b261ab430a91212832017c76383ff05de0c6c4b3849528a5017e2e781d717961d543da84930916210c64496d318b90006027806d04f21604357858d0b265ab484b846b00be3b1c177800080bf173c0eb935517961d546438c5100be01845cb884f0d4608641c1879a82b3025c0ac916d009e59f20acc65302b1126673a8e7f0b821ff43fa87f90ee23c9c3a18fdb046212620acc159012d1a0623c87348933046c8148e6882b345b42b68f170bce402c24c868105d20bbc7e98eef1d8e39fc0c881588d033cdc40f88250e663d542e080a924fe212434945c1abb239d224cc5392d625ba40c882e9183e1b6c962447f8a72013c838916d01c2019c827965f058247042cb8b1f07fd025e3298096885f05b42e0426d88fe183c21440c38af61a3c3ea40978d92030a000c31b009e5ab4153834b012e1e043bf800f00021dac3ee826d085e191a1e1c0a71cfe1cc48b740c38932030c1e1816d0e9e1a0467e85c18b821f52340c04f0d120a9c0b6803f26161cbc3ea87850b820d2c18d8d228b8317646ab804f0d120b0403686af0b1a10a4259913d07fe41c47b9851f0d010f0e24c80c302da355c3ea857b0ada05b43a7804f0d5e16442c783bb07860f1c0a8929f054e170472d8e2300c6025a2e0c03f26161cbc39687851eaa0d4424a8fab032211342db44998656030a22cc4b307fd030e36480c284f34ac413c80a0888f2b745518aff0a3659140af424f849e46221f3c6b523da2b841f3813087ff1ba438440c38e9e013c03d84dd08b2146c6138add0626043c59c806701864624284824fa5ae183c2c6847f0851030e56e874f184e0ffc2e585cf1c7a06cc5c380c3049d0ffe3a78c27082631cc24c8e5b0d2606b4b2b9297170e1b5457081c3088e210c0ba8c570f3a0ffa24cca050e9e013c3b98e3d0352212434a44598e9e1f4c42684590932137459c853f0dfa172c2e786810b823fa408d46fd96724624307806d0a12013c96b858d085211fc1898c3515c230b224cc10f15462bfc0afd25d0d6a1ac48f6868315ea0f4c55c815f1601116622c85cf1d8e38f41d7869288b31f4c426874f08b2046c18986db186630dc37e8c351846126435a44598e9e116472d8693035a4a5c2b68fcf0bce205222cc4cf0fa621343a7877308b2262461a86b10d0648aa3b9c0a7007e441c9854459809e38f40d4869510922404521845923da26ea3aacc8724ba1ad48f68c8507a63e24628474f85de0bd47234741860e262a041c657036e020a0a5c14b206d1bfe25f86fe8e2b14e407a86f08e2745e4810470d82ce16343ea42218a7e01cc284907b24a2214c8c492b5065a3f5c1108615188d1bfe7f9913c8def013416686888ddf0b3437746c780da16442cb85070c2a5ab22b3c04b2dad09d629c853f22da3c5c03985050c1a4b5c13a85930bf60d561aa85910e021b1c2b383428deb179c17795ec8de3411cb5b93ec88a7114c38546818bda31047f8858b0c1e18347f9870b095a12e4340447f8b16462430685091fe6366425685910e0613cc37490b683fb07f4815429385ea194c18d8b81183a3d3c42a8f5d23ea4ecc3238293264e017c23f881c8ddf237c87846eda872208c3a1876d02451b4609a86cba36a16da364c5ff100d1b16aea91f48d830664a5b91b522851af6814868689031204171402da29600b434e46bb821e2bb235cc02f1ded12be8b984ae8d6f08b477c46a583765802350c58b0a010f8601b80431c2100c6199803084330f8410c469d8cea1a72315c6ab0c5509d63578274851b03dc1464409ab52102234fc3051a8901260248f5087ab0f54592469d8cda5afa099c05102651a6e05487de87f70fec0fe46998aee046a349c01d1db501e603c8e4c8b3f06d477e429b9df60a6c72645678d561b2433f85690ace167a347c1530b1d1a260368f868d0f1484af98e748d0b148473881d11cc91a0603686718c5a1902337c5ed0c8119a675d92a11d21198671892a11c4519068c98e0d07a118f62b290fe8c5f0084a44462d8d5e51ca315c6991f1518a60d4857e8c3f40a475c461d94ca29bc1328a608c0f3d9c7e981b90221180e0399251229a044a2f4c1a31e19177e15380808b87077c2e692188b8338f45b28e588b7b187c06c45bb8ebe1d743a987331e09) (q (ReplayFast.packedGroup 6 0x25e248806980d2025c00083d7082200bc72b43d780d2025c12683d7099a00bc27c8e2087c302a4b6a4069812e0f84271824d09f6396c711806300d25a7c71e40699c4601a405491f71c8d15a60da8c2a89f70bd4a4684e387c2025c0008e5905ea3c0c2b48e9100c615ac2718f2909f515ae72c8f03014e01a44a68eec8ad30bd40538569220e13ea2b4c0a701d215a4776867b22dd15a607484cf05ea029c3299517299e2a8a1f7c5690ad606320b5c04d106d025e0b583ef0c2a093404b865709cb4cbc3f187e11f7e15844b38e1882d705ac30a806d0dee12a4272461582d6025c32b800107de4cbc3f0861512ce387a30ac657265e1f842e6853f188217848c445e393162624b6a416b812e195c2f1816b012e000430a83ef1c86387c5bc8dc68c2b195c29f80730c2a390c6e382ef055a173499787e90fc21e143ed83510696125418a90c924a2072c08985c72662467a30ac5cd0cae2e9c57180371bf505ae04b865702d6178ea8084f5914e133427a45438b9a150a1ebc04307ad05ae04b8657000205ac08685e31c3e371c2e6805b15da5acc2ec8e388bc7043432b82f51546195c2e6932f15c61f8c01b872927560c14704416b812e195c00083ef265e1f842f18113114e05aa2f1c657265e1f8c7df8ced28721a7c72843ef8822025e1f0800107de025c12683c31c8e592471143c3849a13343a792c30e4e2c9c1e140979cb23bb48b78727012e259c74840979cb23bb48b78727014e14fc62091890b0218140b5809701d2173c76c43ef87c201b4000804d059a13941f7868909510fbe72c82f507de3b6408784fb0b9e462496b87270bc318142c0809687df39641f790e71d210fbe02680e9106d0f8600085e10e9e0fbc34783e11c8e372c5bb8e2287df0fbc12695010c2a391c6e58e23055a190402d871b0f7209ac67f8ef48bc300042f0868f0bc613341f08e3d1b96388caea91ae87c3044c05383e10cf64c2a351d1c91ce91a3e089824d1cb2029c17a84fb0cf705ac39345e18002178408685e30c2a19043dc87f50aea0ebc878950f0b6e179c08d88910c4a5504740948e8c83388c054816a8c2b178c1f0930b0e5a3d540d98575075e16da2f1ce591d220f8498589670e4d1786000824d07df39641f083ef261517060c885768b13462496b860d0b161bfa2b9c5d918dd150e2ec8aec8007000c00484a6804b45b42b685768003009400085cd22da15b478b85e70cae14ce2bb81911fa60ba4af644e1aa5e19ec2394025800213842a185330ae6007401780251c8a0bbc32b85d12bda179c7e7856d035215da012c01d0cae4e043f08733005e009493f8e20804b007432b93810fc61d4c01780b927ea394c67c804f04a60b247ed80251c5d15ce2a184e10002195c2b9840b821e102c0b245738002173432b92d723121604302932f012e1f82205c10f009e173420586ba80bf017cb5b85930ae6411a2a1c00109c2150c2e6807b0cae00bc26e85d918de29dc3aa454389c2150c03445738a3e140a2a1c04f11fa10ba270c00109c2044c32b88a70b9a4a740b587e08a671044000452f806e2b8a27bd2d726e24322270c0010bb2195c2e684999452124e51596d488b306d42bb419382ba064a223c85303963cba205c597249e147c9f642cb8c2a3f3a0afcd650a4a095428f85ff1fa24624386857d0af6183c86182cb02bd0ffe0db84e086ab14fc96b91890b22164c2f08355056d0e0e29c86f0868f075c3da429983ea2ef20acc3050391017e9f6851f009e531c2794007835a173c94a40018002017c1a381591e2e179c29c8d65000e088414c8fd305d22a3c1afc2311cfd0a660c881bf02360bcc36d835e84433c5c2fd85391aca014c07182371eda0ea4110415982b245b42b68f170bce14e46b2829904eb014c83d8274853304447b382e90531056629c8d6522da15b478b85e702b10d1e02f900b00be00041c1834705d20bcc1cd8fd2868f000402f8f170bea45b42bd8383000e0d1c6bc8d7d075e1bfc08d81b506bf194c60f4347855a45b42b68f170bce0ebc265811b072e06d41af4007a2da15ec2b68f170bea179c6658dff198e1bfc17783af02360e5c0da85b7183e1ff43b887a9000e0d1c21d4383a2da15b478b85e702b20a6417482ef05e63f4c7778ec7023606f426794b085333cdc4128f550462576476342318ca60ab401d83db070505666ff8df50a5e469c3fe87f50ff21dc4793874328de08c4a6e40978fb61f742e290f9288d017e02f800109ba05642ff91a3012e35942928255234615ec2be851f0bfe015438690c30c360b2c15d860502be41ec66381371a45057e2ec85ed0cfe116432040978226025a0acc74f00be13dc00084dd02b20a6467e8e471a020ab43298aa91c46462496b860f0c1a162c2c6815f0226176425986ff226e0c4cb6d8bda82bf2bfc56e8aa302be5914289429982b20a6486a83ef8e5e209c1d7929a8533056405390d50e4e044c0b5c653138505663a784dd1b9637fc0208653088e3fac1d7811280bf017c0008159053217fc02a84f10a4a468c2bd856d0bb2430c30d82bb0d5a0ebc0b58cfd07de1f540b3921f09660ffc89e954b1ee6559499a43ef84a61a3a0b5d0d50e5a3d540b543af8da61b6c89e84bf02350a666e582f5053105be1dd816f20ad0e0e79b966f293a208a14ccdcb0bc6) (ReplayFast.packedGroup 6 0x1cb41c7cf552a1d0db62e8852e86bf2c6c75c42938f0a20cc3998292867b14246d4423185de0bd472142019636377a08ac02f1c41025e16696ac80d3090c90b929c809305b42ec87d50e1a355c5db858b19220e1c87f836c8003025c024800100d20d7c10081150cae4cbc3f08231022211cc11fc02f0cae00749fa8efd20523ae411ac1d11edd045632b811501c208c208ac02f0cae045400e82239d1e4fd4627861f1df9045632b932f0fc61d4c41f811508aa39c49fa8e8920521a1498e8e6484030d7c0248097000201a432b932f0fc217341c782230cae094c18385cd040222a4515898b047e08d44f59019068214948bc89628403195c99787e10fc63efc19e943916360804744438f8cae259c1c7422381c6214c57682230fad08c6454823086bf012404b8657000201a41af932f0fc20e6c1e984738b9a46242f092d688370c5427b43d38cae00bc00e8eeb27ea0bbc77e85cd0612178a1cdc657265e1f8c7df87e10b9a259c1cd435f8092173404b8657000201a499787e31f7e0d7c32b83d301c60cda1e9c657073739ec177844f0bc60c24744438f805e3a3c2c380e31d7222a458d433791520cda1afc45500910d1e99789670fc107ae7f690212052518a04bc1eb0092195c26680971a3e08c645384a6812f01240f58069012e195c99787e3202e00bc2e6824d068e0144584830704a608c40df937b20524e64212851f0a4a41d4244835f0bda4ee48c9850486bf54cc73342318cae08c46ea85110ae50d1e266833d8cae1322118c2f30bb230ca0f5c04900d2025c028824d2cfe07ac16696ad02ae08c41888657265e1f8c045883f0aea011c8ad42318cae4cbc3f087e31f7e405c8e48967287239ba04bc049012e08c468f865709e90cde45396d48463025c024824d00d2000419b833d0cae08c426683470a2228142534347837e32bc0fe433d8cae4cbc3f187bb068e37e45a285112622179c2b6833c868f195c99787e31f7e405c2e6952f08e6179c2b684df067b086456e43378cae4cbc3f187bb286d08c62e68657005e4cbc3f18fbf0f7608c40df83371bfa39f42e19508866f195c17785f11dea18ec2ec85af173108c632b932f0fc63efc80b802f0462543c77342318cae2b542f8952f1c15025e024824d00d2025c32b84cd265e1f8c3f087bb046250dc81489671cd634c472f42318cae4cbc3f18fbf28721eeca1b8e79090e3b020f5c6570297192c00e4097883a01a2024c0690002012419b809703d63b64028830704a6194c11884cf1152262c78182f300e6046c01990291d76074449680d3029508c61a382f3067907ae0718b1302360bcc2c38ebb01560c1c329898b2a2d025e19b80970002012470880691dda07ac76c82ef0ca6546408d83092052262c11843479fce0cf608d9029046352bc75d41eb8b0e3aec05580e305de36b46d88dab1b5e194c19e82311e0617ac2f7853f24a2214c03992b5065a07ac5b984b307a644dc2e5882f0dc61b9438186d3245613445dd8a44867b133c1d7922a866f025c00080491c223a4402d833d000201a404b8049066e3a4418d828b037219a219bce911c222de47764049849a025c03480491a3e0cdc6ed834700a239d42e7830704a61f5c0c886a30ff215d40ae857f0e8641140984347849a376c73f82ef0be20d7a19bc0970092347c0348337010e014418380bf0a4a40e418a8df5068e075c08d80cb20521cd43a9946e866f347c12680871bfe37d4177834703ae046c184902903ea29e2024c06900920934183828b0736194c26682f31312545a145c253060e4064212852520ea45e424493b90c4504a6a8787fb0d9d021e26687948093093404b8069000204a46ed8e7f055a0bbc024824d1a46021c08d81bf03fb40a40fe4087849a05ac73f4049849a39fc2f88ddb007a3a4c286805d1ea601243dc87c30f8a1c9493480870b02055c1d7859d0ada04941454129812e01a4094811b0002093419b81bf061240a40cb81fd897e1764386913d2a9655fc36e9571040e5b6c0fe4337a0520e3c6ff8eef1d5243443998336871f40a42f8841b0f220e3c75e441b8be237a41c7c1df22010cde286953082d71b6c2f88568812f01a40008097071e05ac19b94ed1d210cde76c85cf018a075c1a3811b062240a475d81f5033216ec10b8f79177a0cdc334416b81ea2c4c08d841b1d22161c0b58ebb1e0602ac2679516883703d47bc80a91626046c1798741162618221c7ceed05de107476c838f1e06159c3298e9124fe02a47f3873502361e5c184898a871f3b641c78e910836046c0708dad1b62012c746851f0dad106e17786db09360e5c20d438f9db2018c1a3811b20520e3a20ed4db0921025e04b824d00d2536c296811b083a14b408d84cd0ad5121e26684868ad71a6c814873d0d0e47d2296c129293239d227dc7fd09c7209ca1c4487abaa49fa094c4cd0152545a04bc24d00d2025c74984910d26173c0eb83470252046a1ebc73501950a662929178825340a493b8ebc812f09340348097053204a41eb811b083b39d42e790290d7a49dc73443d79cea173ca7e87f90f7a1bba094c4cd02510a663298298870f1c2c243870085330e1c73a8e7f0b9e0bbc2f883d702360c2481486bd05310f5ea7e8fe52a5d0e1e2668387015240a4877852c870f046c179841d1d8e17c408d86db070d))) (q (ReplayFast.packedGroup 6 0xa4c9364387875e0dcc024864f09ca05b46ab87d50c7a0e1a1d7c0490c9e0dcc0d985750aed02c617a829301610e6e024864f12a90e36259870486e710741b942938e5e0a4c3934207809200d41034373809200d432783731cb20bd4053838d040e5884781438d9cb23a4418d8b81183a179c15386210c0a191c41688350e521cf45be43738092355c2ec816d0b4215942b6864f06e611ec1c68e4686e705b41b9806d1f760f0a1c6d0ff070f17640b685a1059a3eec6ab856519c246621b9c5d9275e0f0a031c0631cfd0aa6a1f9232851700bc74242778a16509ca0340638a32018c7774163823222249e085b7025e04d425183d90f421d340b14275859a0c4a136c4b709560f42116c1bb048d08660209196840f1424a6b41d5870e2a320afce8703be3ac203cd31910421532024c2070092057c03c81d504ea0766136801c83ab000403c8ecf1b1e081c024815f0a4e11fc13a8e070b9e3bec0ea8eb103a307447ed90531e5d0756703805d0b9e36246c681a90072057410c871d0ebe0204797821b07ba07640ea916d0ada402c2d98ee30ff20aa43a1870f02621ecc1cb849e8433405ca6f42078002012403c815f040e08b410c826da2da15b40d486510aed086673680a92e0a09b4088821884db45b478b970500a61b1c136422d805e3a1400e81fd012240a4757945722da0034210420782be01e402480011d9e3a1c0fe811b1d0e45b42b696fd0022081a0afc079009200040af822d04ee09347658e9f0b9a366c9c042778002012403c822d04ee024414583731d063de41c0d6b3002213e21b9c4cd066e34c48148e60866f133427c428b8b9a3b2c0bb8e6c84ef1b6c13b8e6d035e079632881e484ef173413b9319202e510a13bc0a91d961334b6a422d9d9e3be41268e871df213340fe811b040f3a1c34d873d0eb6215ca8d41fda6322f143fa415f8002057c0fe824d0d7107f60af80010b9a00bc77b8e8502ef13341f0415f80f200047678ef91df609342188e8680f30124000815f0a4e01e48b68f170af615b42ec8177012212fcabf81fc82ef173436d838d1eaa1f9c992415f800201240af817700f2173411682770bb212fcabf81bf0a4e552c89e86bf040e0a2c0718853229e3f5a145c5d91d0602a47bc849284ef01e42e6824d2a16133428883e11ba508b611680910b9a17647bc8a2914560dca116c091049a04a426680910a22374c05483c5211905de03c86b900f2542c11681771c05057e20e804880f3107403c84cb02bd07f62fa86fe82bf02440af8f6d1ece064417486db1e2e45b42f3856d213216da0afc0910db6038c7438f1722da179c2b681b50b6e1ff43fa88270bd23ac430382e90c7101e620e807902be06fc77c824d051606fc77c824d0a4e07f20afcef9049a3a1c70386b700b654c439990cf2a3501e620e8ef9049a3a1c0488e0700b61b6ca8785690fea17c439985e91dc63d0c758831503721092024c00102be012403c8e350ba209dc0898651066d09de71a85d1005e3934328854b0fc21f6c3f488330fc6405c13b8e4b081613dc1c0918884ef472471a40798092057c00080790226029cb8282198ca222a4b6a40798092057c03c8001043109b632884928433149c10c82770736013c96b858d23121424033826c8737093476585d11d3e4da42a54277a4b2007210cc10f0432017cb8293332dce3de210cc02f003a3a142e881d7035a449c992404980020864024815f00f212fc2ec957f03fe104c29385cd04ee1624086427795960eac3d9884717da2bba10cc15f00020864024815f00f2000425f802f1c0a00dc0d9844d15650126000804902bd08660178e4c80bf0594036805e80930124293842f005e3f5414d4049805e149c0248ef70aea0a6a0afc15f000201e410c81131c0e3b3c72792250b9e1c9c39687330ec646bc7438277088e3bea13bd0b31c9d093e3fa94708433093c7678e4f1f0a3be476785cf1c9e06b410c927d02ca3a1c0ab81d71071093e2548ef9009e043c0338d8f0a4e093c10cce4f014e0b5477d415f800201e41cd82771c0e12fc72780a70432057c743954b227a1afc93687272aca48b442490c91df5057e01b815e8433393c1d781b324da1cbc39688271eaa16dc2b691a304323b8c2f382fb0c7109de7278e07006e3be412695011d0e057e02d85d9097e09dc75881bb02be091a1cdc00100f2393c1cd84c90a4e10ba264ce4f0736124677d85d902da0cac74380630366577401f918b1d62072caa3439b9df20934743839b1df6149c024439b8086018c13b8eb10bb205b4aa3815f839606cc8c54079800201e40af42b58d5a141a0afc09102be0ad4b82839b1c6a392c98c87f50e661f6c24881131b8600bc8d78e4d26e6386a248d7050a59057e24884c91c9614bc2e680910a4e00bc726854302be13d22a1c5cd021a17643288aec8a5f1734296c091005e3934b4184f59c7e0c4c32882f90bc513261cd84919df2393c0bd8091036e1b6c059872d1eaa16dc2b691a3221a0c4c771936b072e2d0c1178a9680f309340008079056a1334048839b1c6a386c0d78473815242321cdc47301210ad60488e4f1d9e05ec2e783fe80f30004293839b056a01e426e804888e705ec1e9c5cd07fd0ad6000839b2a0219442a14079805e024403c8e4d00860ad21cdc0911c9e06dc021817b016a) (q (ReplayFast.packedGroup 6 0x19442ec865b093108ce0dd935081af035c28784cf0ca24ce432d8a0481af0f848658f010a82149c2a08089003a03bc67c85cd064e42ec06b83e91c5e08cc729844f1fca548a119c32701de12ec180958906f60b4415f86170c323f5c31390f5265644843668408804f12ec07781e72b560ca490f9479004e101206bc1e701ae0374013801f0a3e14a4119818e8833035c06e802725990f862a08527219619441f0801d27021f8c80b802f04e2150420c8e2129fa3a2c21a84331ccd106632883e107020072205cbc50fc10f8601783e10ac638821ffc30d160d0f8601783e121760fa62b18e4487c3016c1f08563007600bc729844f056e208a1f0c02f07ba33e41808b170fc61f843a98733018e3d0c0e58315065638bc9e083f72c720b8a1eec0fb16690f663ed84f6874b00a406b42b78e3e59cc32d84c72a961afc7b986e1221a17ec11ec1570bbe56ca0c4c2fd07fd058e0d981a91c2d02ee0b18f0102c6062411e80bb02ea0c0c32883a51c12068c36d82b71bf60be4227881f1636196c4c543a5847a02ec1818dd701524cf40df801f004648d428f852505ca0b841fb831527821d643ab88330a3a5a3426786050a0a383a05dc30301f6379420c80b7037237ec91a80bb0a46008436d844f05f2063441283f7036a0e5c3d38438847b3c046f88dd7047a1944627423d83fa10620c4c1630a82149c11e8f0103110e662e69698856f0c0c07d8f6504a62e4c29283f7223641dc332881f16b604ca0c4c2b7031203ec1cc81910f5a0c0c1ec819f07490e660c483dd07c20c0c07d839922560e921ccc65107321d221f0c05b0152194407d8051061a3d942928253218a446c18a86750cca3d0c5da81330e6a1ccc2f38fbf0fc218cc99287970b5222521eec65107323a2215bc18901f64cf418781bf003e008c91a851f0a4a194425d802f056e0f2402d942505c20c541918f430e761ccc41987e10c8e4c9430285cb0a0a092c6d4921e856f194415b43d9833e3a921e4c19f1cc906268148651037203ec0178303246a02ec28f85230a4a008400f802303120b840e58315056e167c1e4805b018e1cec4198b66879306d474442b790d621b4253423d82c63c042a0852702c60f24738805b056e034453a823c87a74c94b6a87e30fc2134c268901720ee16d41e2cf810db20f121e4c5410a4e058c15b83c900b629d488443c58daa46721e1ce650d0a3dba15cc52b0a050ade780865120520adc1d0805b2d66194476894a5089d0ade814865107420adc18a83c306060f14761801d1aa6014412982c720720ae4ac891fd050214ac2fe8b610cfe55ac30986a0878b064418f831d0ca2174c9c087e30fd21f843f287eb011620cc399871f0ece55540e983c485730c0c0288253206e4d940c1803300ea0ae47f643c580b600e40ae9431010210ac10d43c3856e0c5402d8651084a5acc76142b780b60ada1d0ce7108ca3a2215bc65127263d0a141c2830cfd058e0b190cb1b8e0adc70f8b170fc61f847df8e430e66016c7a18315018e072c8c290d11c7238b4195844f1ca10cae101853103550c2e0dd830126a10ade0178e5703cb173458b81e50fc109fe381827f25ad0a6e0db8ac483cb1f6c19384f682c7058c14d8e51036a35a40f2429b82c6474c7048209807e081e328932c82db41dc39341638a82149c0b681ff0112058a0b6c02f04a650945aa830b219633c471c8e570bb20b1cac895b9064656cc90f82b682c7042cad341518232011c0cc857f21e244041048f7681eb49e477a40c38c76179c81184f2810700bc0a84063840e01ac027816d00c63eec8d180290185018e035832b040e020c07a80490c9e018c6ab856d005e0a6c4aa8151868e3882031c06b065605b4103808301ea355c2ec85a10af6163c0a8954700c6393c711831b0cc1018e0358049040e355c2bd816f009e00d40b685d9176e16842c783c7253e020c25f81511f56064415395470ada0cac209864f00f600fc05787270e561cb43998f270e863d540318491007e507473481630b6503d607a8b348107020c195806a8107020c103c06b009e081c0244083883a020c04883a10092193c048802f1fd239321d0c3a1083a393a1d0c0490c9e3fa2041c06b009e012404182078d1203a630b86191fe2147c8234083809201ac07480831aae15b4103802f1ca638841a4c9412871081e08d8e5b1c461a047ae40e981ea3c5c30c8840810701ac074802f01063a2c6cb8d93075d03a608d8d57150615b4936872d1eaa49ea035c207069201ac6a08d8301d2012401a816d1082257c795420780d635041a482071dee133c77c80910742161c75680ab03464232103c20700d50e860358d410692392c0bd809107a63be2035c34900d63be4024864f02da00bc77b806d29b63eec7258edf192e01049cf406b883a01ac26683490092193c26b93eb00d70d247278d8f00920e8401a83c31dc601acaa943c386923454b1543a187860d2426680490c9e0e8426b43c38692393c1a483a180920244021864f26590e6e1d483a107d219945a64387872e06c409643738db62aaca484349883a0e6c1c383730092193c4aa804919e2019c07480350c9e05b47dd88410bb2355c64b82a712be15b40ee8249062a125425f83491ca211e43c0439b849a0e1e1b9838700920e6c70f864f068d0e6e1cd8372875f) (ReplayFast.packedGroup 6 0x477470b429b8a820a6c199824d0caa532c19c83471b750ce6208829a84833c041f0421d8a220df432a803d067105de0f283e106fa009420485cd043a05dc6dd421d8a820872100d0df2511079607a83e106fa00940f2829b01f62c4c100850b1bfa17342f8857f033e40a46f34201a05203ec58981bf061e12ec1ba865104023c041204201899a151413b82010fc10a6e0f2837d053600921bad34f1bcd0a6e01792631b91090625d85cb0496091c96495ae83cb03d41f085410a4e0794814933d003e0c3c0df92350a3e140c282862d01f62c4c25d8f010c1e09047d3837b0c2e0dd2120d3dd243e09020f2c3e106fa00940f29697099a4fac27c8dba83cb0f84863837d004a4fac6de81e51b7508262f8857e81eb03d41be80250ca215d410441299a62373207ac3e106fa009414d80f50b9a04a46f180b71bf217c426280a9099a1d2c3dc90f0825329ac26240f585360f841be80250252161c05b86db099a06d42ba908d01ea02a46e841298db6133478081b5025210142398dcc880b19442668b1b103e1fd4a35863285370f841be8025083a1014210829b066e36ea14dc04305351086012837d07c213742a0969708123dfc6e485cd0ca209dc4068c10883b498c6e24405804a0df426692631b7a02ac202908c8813498c01244058342068c6e243e186fa00942668541049a13e46e943998a5603721bed4cb00490a0e1298b55060a0a0c9d1436b8c2601221aac02f1c1d04e6077813921690c2e17e93a8856b00bc747428fa20604c213fc65b2a9508d6803815d095d08a639781d990660a3cb464145a356401a063c6af056902ee29090d6804b009405d8e03018e05140ec8de10ca200bc7028229046a37b2114c0e3073107662c38ded0b9a4c943f19017084505162e68dd301521504b6a932500221f8c3f08fbf0e66433c6f090290c0e110c1838df6818f009405d90cb1b8502ee05d80250d72009405d8145018e00bc0ec8eaf0ca202ac2e6932f094e1f8c00c90170ea6548c04882372a0600720ecc58703b1051605d8025028a1ae40178e8504523abc0b8939321a108a60178e8500b600bc6c380530a72150429381712d664cbc00e87e120e206e43998f170cea3d0c18a8228828b009405d80c7805e39342e6830a817702ec0638025028a09fc76585cd25ae16043be91890c0a150486483151d3e520213fc0e30b0e0e647564145818e00947258037017615042e681451d96044ca959222828b173472580371b06150429381451d5a0684a308ab328ba1c9c369864f0fb64624307827f0e1a12ca0a2c5cd1c9600dc29f80731b061504293914d036649b49998ab30e4e193c8c492d70da61f6c150858d096609fa05dc0c7004a02ec76585d32d363a0a05dc0c7017600947418145270a3ab20a2c5cd00b606e499287e30fc23efc3998f43062a40a421284431dbd02ee06380251d061504725810d01760f0476540bb9c96173493687270176470a063c025018e14242a085272312051429c8f1722da17ec3098354828b15041b591890c0a044c0a2925086d74624302822102e20dac0a2c31502e20514997436b8a7e01cc2a0860324a2432499882250b4615b43468576856f12fc7f98466855320ccb4640c7804a0aa4063854102223d9c17485412e0a42f2154c025018e45b42b68541099602440da80d70aed031e15b80c7006e173415440c7818e386cb4e8e34818f031c15bc5cd056e0c2e0b89332856f386c9c28e28818f150408685cd018e00dc154c1710a9651743f187e1032206dc39487330122401c174926f26a2359418a90cd055239da0b8c54101af193c02440c79c3602a4b6a80bb8bb2227a012c0bb018e00940b88f0101ad05c6017817101ae37646f390dd01f609c43289325189e1f8c00e901707ba548c705417181ae00bc26a8271003a150421a8e0b27364c9206bc02f21963722012c0c70176009478080bb018e009406b90c70b9a024c2a08170843b02246df40d78176031c01280d7004a431c2e68541064e0c049a8819102e319440448dbf007e517206bd0c70a8219440448def1fd236fa012c0d7004a035c10e85630ca205c20bcc01902f105c62e6854b0fc6405c15b81711bde548c06842b78b9a585210ec4d522da15b432882098b9a152c3f1901708b237bc0d4943281af432c06b41e583be17340cf81191112202c8dc875b0b0215b42ec859b0d3623e410e892481af36ec06b86510152129c99780110fc25acc3998dbf219e3d0c6de83150615035e06b81e50ca20824a548dee83cb2fe42a0810b039221b46dd8bc91b7d035e06b81b3007e2b1206bc37d1b89031e05d80c703ca035a114c5fb216e5b1c82c840f184100961878fd30322194401240c7818e081e8b6856d0a72194402985c1236d031e1f082b7018e00dc1b58651040e08a4737436b8a820f8415b80c7006e042c3288207045242ec7608b37203a196c454869a818f031c70b8e1d0ca21192063c65100b6031cb598e36818f42ec2e693250fc61f847df8733089e031c0eb8e32856f0f843288955056e387436d90bb1c32113c4128f5506d50ade02d865121760df4720803b265e0adc3f2437d8ca20df21f4c5252cc90f862a082d10216432c1f08e170ca24e043f1865b114e22a43cb43e1962e0c0402d87e10e663d0c18a95ae865306eca5042d18b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4063804f08a2188c0b4860f08520c94240837681d31944001806d2bda179c8238fcf010a147c2b68ff502ca140c1b38371185902160368850804b000c2a080eb004901a6024800322da3c5c03680e90c263fd42c99592804b0124001918925ae01b430b86132875000e07a800300d20d542e6806901ea000c0928dd701ea009494e87e101ea259c01240838fde1f3428b40698b9a03d401282d900d2000c0178dc90b9a00bc0018cc101ea009494e80850fc61f847058753099640a46f98de70332015a034c177028a000c07a802508aa36ea00dc4cb0035015e055817d07a6073c383401b822208ea001c01b033603d401286570006020c00d80f5004a000c0cd805702a635948d1851f0a4a17b412a80690ada03d40128657199e44842e6837304e5054e001801b033603d40128657068e17349978cd1199a38643f187e90fc21f9417782ad1f7e1e14005871f041650e41a8826b062e0c640ce400382ee006c02b819b01ea009401781d91c8a17fc02a8cf519f2195c99780030fc61f843f28fbf00161c7c12994391ca60c14a7b8fef054e0aec04093a302ba055c0a987d50039076607a8025055a0bbc0cd802f003633cc67b86570b9a4cbc10587e30fd21f843f2831706323efc3c2800b0e3e50e41a8826b033b0f7c0ad815d21e505de2e68125a312181407a802503b24a7200dc0f5004a006c092814508aa094c18380f5004a195c19985410b9a4cbc3f187e11f7e50e474490291cca2c6c0bb819d043a06fc2ec90190532256a10ec1110d0a07d4438419d81ea399405580250cae4cbc3f18fbf28721fa441985cd1a2e346c19a864907921b9c1e9417793060a4443d401b828a049400d80f5004a2de40bb401b824a051407a8e7b01ea009432b82ad00760bbc68b8d1b0b9a4cbc10587e30fc21f9418c8fbf0ed6002c38f844f04d63a248148e650156006c58d4145a2da15b478b85e701ea009432b85cd0a650496092819d043a0512092c19d01ea00bc10e8eeb033a087407a802505de0ab432b932f0fd21e141a5835108de1f9438f87e30ed63efc3f085cd007600bc6d38da3001650e41358efd20523ae41af80ab00370f4c00d812504d1087610e918901ea009419985410092184c2ac421da5ae16342c591890c1e181429f807301ea0094017819d067a0ccc2a0821d01c6214c95a8049006a185c7eb921f096644346708c46843b03d40128657043a3b0c17782ad0b9a4cbc10587e1062a0f6210ec0f5004a195c2e8938103b31fa43f087db08360aa20cec19d22da15b407a80250cae15040ec80e3046e3db40c8869901ea0d6c01241d9805e150434980f506c200920cecf1701ea0094199854106d646220a2c0f5004a00bc199814501c6161c5898eb91dfa4b2c0559517060e21ea0a2c0f5047e0092042c0f5004a195c94e87e3202e3efc270407f80fe293a02bc0f5004a00bc02b825b010a395c86a872f1066209c17a8037005e368c6d38657028a067494d83170d160794a49864509a61344372880e810b03d401280850336115470f419d85ea051486a872f104e4a6c34588330f0a00bc32b968d06960aac0f2419b81ea253c012408581ea009432b83330a8202140899251062a066c71c938103b21fa20cdc22921a9021607a802500ae066c0ce803901090676676869f1de502162a080f5004a0ccc0cd804919da01cc29f80570cae02148c486050c2e087413d83152192180c89a81cb1c5a1a7c0ce88db2249087607a8025005e0cf40cd92d70b1a33b48c4860f09661764302865700fe0874b468645062a0cec371925121921c1411286d31182230c915421d9066528a042c0f5004a066c96b8ced005e0cf402b825b0cae4b443f187e91f7e20ccabd86d3010a172c8c4858d0c0a183c32284b32a99021607a80252de64b443f18fbf2af61a2c3f2871f0fc201cc29f83330a8208741058085062a00443018b1b1c590876017865705560794ad2831506764cc46418c6683cb1fb4305419b80e614fc07a80250cae00dc86a82f515c63fac397821d0451015e07a8025005e0ccc2a080570226066c72b836d0039066e11881e5066e00ec1568aa91c3e066c73841e58462195c928831523121814b46882d106a1ca43c390d503c9015e0ff80f5004a00bc14d8057129e395a14dc0f5004a08c432b83330a82043419b82ad1552387c7f4829a866f390c73d8d6f1ad60a4e14990d48537195c01d82ad1552387c05390d51fd64394397872706321e143a593a1248622b210ec5cb0da60c5441991891906553a02bc50903fe03d401282310666150410e841305360ab402b907b097e462496b860d0b1601242ec8ff30c2e17345fb820b180e2e3c604429b81ea00944a78e42843b03d4012821d129e394210ec0f5068a0092105c655200a4a720f2c34b055a390a0bbce7b00d317340344129806e016c2bc40f581ea11542a080f50666093410e8177099a1954253932f01561f8c2208fbf287103d607a81772052079410583370251090626684a68253087426681291b9d082e120817786720a6c2a0817706661954126820b1b7636fc0eb901123e9082e2a081770666093432a83390536010c17a930b15c61cbc393878510661cccaaa837506360a4c8fa834d041632921bac5d11b9d0ce614d837d0a224b443f187290a820ccc12690ed1762) (q (ReplayFast.packedGroup 6 0x10068ce840087f3380c65c8cbd01610fa66a88d4d01623b2a1f0d26304e10f666fb8cb1195a02c21c3c041070d0f4e17e80b4879314ec28293f3003e423a1e1cdf116f23b0a1d1c2ad02490e86329847a872314ec32e8390873b2de47624383abf23cc20afc2d3020a1974afc940e8007000c0af4381800630e21bec00315050dd6001958c86e7000ca37437180064ab21b6c0031a750dae0018d3686c3000c662435f8006332a1adc0031a79046e001811a86ab000c67e4347800634921a2c0031b650cf60018d768673000c6ae4337800635ea194c0031ac10b660018dca85a3000c71e42bb800638c215ac0031ac50aa60018d268537000c28a42998006144a148c0030a350a2e0018ef884f7000c6c6427780063622139c0031b1d09c60018e1084ab000c6d54251800636ba120c0031e0508fe0018ed8846f000c7484229800636c2111c0031d9d08760018eba8417000c734420980063aa2103c0031a7107ae0018de883b3000c75e41cf80063ac20cec0031c25066e0018eee82fb000c72d417780063bea0b8c0031b7105960018df482c7000c7034153800633220a8c0031dd905360018ee28297000c6ff412580063b1a08ac0031c8d04060018d7c818f000c72c40b98006393a04bc0031a0102360018e7480f3000c73f406d8006348a02fc0031a41015e0018e92805f000c6ed40258006388a00ec0031d0d002e00180631d9d000619980008007432c0018541004a015c03180b90016007401780030016015c0b8854100c600940a58100805f002c2a0800300ae018c05c8025003a017c02b800b004a01e4183806d005d01e600180e1051501b6292907500060b347f685fd20421f5c2228fcd288900be00196e905150076025809700da031c166883f1fda40840f59463029a45c462094190a56100c83a400b80ae05c42a0800300c6009402f8079003a192c2a0800300c600740178115005e4e043f082ef0a82000c031800b011a03842b393f51dfa0c24814887b06bd023600583a120520f0a00ec00b000600742b38e712a4a39aa03cc05f00ae05c42a0800300c60094b828079024a02342668d410be234c4af68e61205200aa046c12500163a0c005808d0016000c2b38ef7099e03846c1854100c602e4025845b0a3e429ca5781bd1d590236048808d1fcd04962a0800300c600742b38e6c822b002c0018e7b0ace3baa03cc00b0006150422b8d411ced017e02b8171070202a41a380030a82018c00582411d95015e001802500ae0a34092800280af015c00180eb004a03dc025867d022a0b4400e85d100be0c3c12881912526082473e405f804a015c00180f7009619f408a82d1003a000c075865100f23a2c02f8e7c80f319442e8850b04ee01e43a44115800603dc025867d01d6002c15a405f85f23f9a02bc025000603dc025867d05a61944168801d2d66016404f4025800615040128d4100ae018c0b884a9005e017c70b8e1b1c424e04b4087e32916386202fc02500ae05c4054824080af000c2a080251a82017c0a98003073a015c66981510229015e1ce8003009a00bc02b8e2082a7017c0018541004a35040a98e190be217440ff81630afd054e012839d00bd05460268097066629f4129942523820c8c6a4405f800615040128d41099a0b4427c8e16804b002c0128e390ba2017c0b88e4b270200bc3f487e11cae20cc3ed89671c3e4624302841b0c8d017e00580251c72174400180eb00be387a02bc057012d04062a080030666018c32b800b003a00bc9c087e30ea604049fa80e11dfa0c4454e8fdb037a3ae20a2c04d04a60cb416483f8824b03dc18683a2820300bc0058222818315d40a84093a5564a8a035cab70c262ae2012c0030016150403581010049015e162804d26b20bfcb4440258006002c2a090a100d5002e017800b00060094075865100ae1504031801d2dea024c0bd9414812715040018063003a39349fa8e5280af00bc005802500ae194400180eb0a82000c03180c080af00940058125000605142098541000603ac0318271003a29ec7268cf919ee391494e87e30fc21d4c2168e2f0126015a092c00b004a000c092814581c208ea092c0030a8203ac0318271003a29ec0338e4d19f2195494e82ef2bda1f8c3f487eb0bce405c04587850ece411c7e7851f0a4615b4a688e2f03e6101c7fa8157035201140979183042904465aa8a9a81eb03dcb094025804a000c2a0800b003a03a609e806280d312ec1808328804b00bc01285d3001601a40748e850a7200bc001900b208e1bd473e40e98ba64c943f1901729fa53d429c8651005e000c80590470bce57b41748fd301d206f40158ee681d316c41778ea680d319440178025001601a474294171c4101a62e9805f88164c92012c00b040e174c99286510fc22f1401794a91c41002e005800300da1504b4a8062801700942a0800b00be01a4087405f80be000a005c00300da009407a85410016465404280b90b9a03a417482c500da031c02782532066518c5aa811107d21802005d0cb001503d607b83828017009407a800a822301b4063811080171944001806d00be0b4c07b8ff50b9a385c7198085265e179c3f095ed0e66002c17480d52b8a3d0a088d16905c20c9441e91c106ba3fd207ac5d3000601b41698ff5010a179caf682e90cb6000c03682d31fea) (ReplayFast.packedGroup 6 0x45d42f392d2852704841fe8dec812b02c41498121015a031404a80b105a64b4a149c293099e02a4ab942938bce04847d480b104f62e04766427b820a573a13bc0b1024202b424f4095aaae52ec32c81090c360b0404a80990c224bdc97f40b19f5204840589263047d08f60e78315291e0532094c73124c9032698c811a8163048401f80ad025208f406482770162061c1d74277824202b493687270e66070c0d98bc502ca3edc21a90cc819308f4094812104ee032413d82b5027d09ee0d9803f1fb21c9c3998293231609ec7a14293a03a004434d427b8396048405681c3062a080a13bc121015a3ea41d7423d825206cc09080ad018a08f413b810f24da21b480e869a84ef0324169813f0cb6572a09fc301009e114409f8275864a508a09fc30108360b4cb6584792382506425a96ad07ea00a46978363027d08f60d98121015a02a4062810b24da07ee4368730825306cc090803f015a031408d81c905fa0c2c36d932d0e5e407432788270c72179c09481fb024200fc05680c50162043c53182750c4907ee0e490bb2b660b4c08d810b02961364ad94129815a031403d810b10da1a6a090c129047a00fc0fd805b0af209ec19581ff181649b4397882702420bf4149864f03621c9c39990cd063a0c7c18a872d1eaa1cac38f87a9067a09dc139814d066e468c12986db086e15f42bd9078867b07fc17e81b1007e42ecb39833d0da60cdc31c843b0bce135436d81b120910cde361904302c109ee11e81ff007e07ec02d857924da1cbc413812105fa1c9c39990cd052618fc0d8831d063e1cac38f87c50f52137409483970db650b40ad863908761aa41d6827b0bce129427f95b30f660a9c3e782991ff90a4e7f481218252046c09082fb03f649b4393873321ae072c8668315007e016c2bc812903560a4c0fd823d24da1c9c39990cd062a435c0e581ab025242ec270432b84f642ec19b4121825208f40fd926d0e4e1ccc86690d7023606cc18e872b0e861c7c3e2803f00b615e426e81ff02420eac3d988470f9e0f9c195827b06020dea195c315039606ac1958f27070a13041b5437b8d4e1aa427f829918510cae02d81ff03c60582149c0c500050486094811b03f608f493687270e66435c0e590cd062a07fc01f805b0af2302c0d58293039e0d6c26383010bb259cc32d837b168e1b74225822f20820482149cf2503f5056e17d926d0e561d0c38f872f0f5206cc01f86db072e10ec0b0811702b60e1a0b0cf71255e058211ed263015a07ec03d812905260a2c02d803f036649b47db87270e56072c399871f219a0c542ec96730cb6131c38486bf0866087419586e11ee61a5c11e910c886707ec09481b31f6e03141b8402d8cca19cc207802c825304a42194457899a1a6a219c43303f63c94ab0926d0e4e3c9c2eb8b3f08ae14ec83292631d5910ceab081fb24da1c9c39990cd062a1cb47aa872f104e06cc7db81cb03fe302c2eb80a9035602447f486db24c621240bd864f0b6e18e42ae856d0bce4c3c77b95fb0e1a4bfc2918f5b045e3eb220ec665083904a609481fa87f304649e087d90e210f6602a8b5708650afe0ab92fe8357101ca9e81aa83f707ec931803f0a2a04f41af827103fe0ccc60581b307b2052c17d90010e5e1cb441388331eaa1764b3984c70cb61b4caa586390dc6179cad9861b057e181432683150b6e15b427684f30b4614940118cbb243d0f660fd9263007e145409e90bb04e107eeb2e956124c60fe40d9803f27ee0f6417d80b50e5e1c9c39688271eaa07ec36986db12ce146c04841fb83f618e228dc65917551466990805516aa17e4890908e8a2f04f4257451580c602c227dd4391fca53f2190c4fb0641144e80e8bb08a230224168450f81d609740ce450b84ba1a4a283c23b02351416302944689f354e41204031823600c4161c1af05e60b0a018c11b04e200c40a882ad09c913d63298fe8858750e436d849b09ca209415387a705864082272c6532872126c95244a783ae129c8d744e19e4a082226bcf7322d913568d080808993329c06844c5830e0b4225bc0a925220b3a257d65d00c50f0676b83c11c1d05be2c7816f26d912ae7a18735202e16da015c11b00560bcc0a6429d8bce0a9c14e44a98baa1c2a253c5cf178d128e0ab8736893f0314560449983fe2b02249d65d1c6912462f880c0890302a40e6911888ff101c610447b8b9e4a1223cd0af283111ce8f795611be1119e0b5811488cb14dc2eb80fd26a5118629b846088b3018c0b14457a2ba3aba22ac2ad04d50ebe168822306520ce41d7444fa052073a223c199035a0aea221c20904320aea147c09100561b6c0da8397051e18e2220c40714a510d618a81cb040510ce300932087070e24162804d070510c6814811a870719741c1442f82ca031421a866703d510b60318270885729ac0f54425837e0c3c91d43f9807e0fe2211d02903d5100e26684050d361cf420140018c9e0002210d02904390a4e063825104aa0a4c13843e187c20b62205d4390db656521f1c3bd0815009e5bf802682730f8c216408f811e04e220ec6770d39106e12b916888231694352440b876a311a0b6c1a102da51820c5c5a70315080eb1385310405101626680a9080910262ed906487b759bc004c00907b502c60b1815306c202c2202d0eb1de9100e0a682430295))) (q (ReplayFast.packedGroup 6 0x2ee04a92bb0196000c05d95611b7d02ee1998003012a02a4ab093f719b2337471d8e3300722124695871b0f4a1cd42ea90650a563adc79680bb03c60c5418e81612c4e359c71b80d517f240ea066c5350baa5a94afd865f0241032e00185cf03ae2f143ae87f50352469c251821480c312bc3ea92ff0b02159427f816f2be1016620682dd053d000e04a800300b2077c0ba8381111244943ab80112225016602c80950006018426282d880b30254001806105a2075c15d80a9019a1a6c3a591fb0e7a1fd42c0927f263202e408d918501963adc02c831502fa0ae4b1340cd812a000c26680c7099e05f4008960f26aa5bf40ab85810ada5abc165959280c3000c04a82bb00c2045406681d3012a000c04b8355018a02e41a4818d0235074e2ec865b2ad101a60dd8068819b025400180cd01722e140c3d1330149033604a8003018a0ccc18d84af021a0b6443f879480c3000c04a82bb00c20c5418d831f0006025406683ab018d033604a8003017202a4066967302670c042ec84c70cb6029489b86bf03d23dcc84e84f30042008c5b140cd84b607fc119811b05f21b6c1cb80cd12e61da426388271826306c5ef8638819b0ea48af857d21e9018600180950576000c2ec825b03fe033419984c700c2193cb3980a52ace44dc35f846b03d2080c5b6811b0dc20e5c34b8c3f18762f7c61e40618006033403094ad0149033604a80b9095e2de416c40a5898e09fa030c0a9105a20d43cb873d2779000e001806101f60ccc29380a9014a0334099818702360c3c0df84bb03a604043a587b921e2179cad985d9013656ba0e9c3ab0265061e1038133814a0184001813302360f7434d90290eb6152410e4133819a0294001806101f602a436d830321ba054417c8397036a1d2c40f87a50fea18dc21d85b50c9e12542e5957c819b000c03080fb07fe2c4c05b811b0db63d94292837d061a0144ac3825307ee446c33281330bce0b1c1408f9306fe193c319881f104641dc3de83c0814b000c03080fb018a13342b180a500a22c4c18680b71eca046c10e85250db60dc4ac395fd04a63dec24483fb12650296266800300c2158c00c8011018a029418781bf267a48d40118525205208740cf837110021d5c39c80cd05c1029600180610ac613340a8811b05f21b6c1cb830313222db44b94061847a148403080d111121d5c3ad8739014a435c0b240a5847a000c5a88457047d018611e8521000601845a89405038a03dc025830f017e14942e7828d083609d405292770c5217c410440a58666149c11491c1014901860c385cf047a06a4290800306660dcc0f5815306c210ac18187571e4e13ac1258fd30e721d7437381c52322074c10b8413085e01841ef8ee88497061c138423da052046c0fe90290236000c11e823f0db6014c29c81b5056a0ccc29383031caa059402d907108a2103c8b682e30ada0c54255423da052046c103c0a9037313341034111899a43ec12540038222046c001834903fa088a001c0630222046c06286db069211640da805b000606e415887332dda08f2158c6db103e1fd4a87828b0092181c327951c847b09cc29380a90e661d2c7a184cd12160c5401684d70515081e8ed950e8007073c00191250e0e13343fa828b039b57842db4111839a012c11e8111040e0e9c81482ef0ca602a406891f712ce06a42e786950439073611e8111040e2de418d8165039a108a103cb790152031403191f7003609c2088c23d0222018c81483a7041207ac1588087043904ae222871282230ebc095902904120d6c1038111043904ae0958487047904ae09583af874e08f20e6c1cd0022515a11ec3e9047a06f40df81cf075e088a11ec14d01522ffc14584cd07ea088c22c805b059e48dc39e823d1e850fd60a68bff05161334240844e87d340a41f481630016073c1d7c1192bca1d6c34d8011075d0fa603d825b018a006c145857508050f9e81f865b2dba56ca1ebc50d09cd0f06878821c839b0734a9f83d6875f515c0e743ad84a612eca1282492b1e487a1d5c5750809092e17c9562848f067c08c80fb037e12ec123824b0396055c8eb4385862a0fe21bdc11b00561b6c0da83970c72208c3a1876d2c090dbe216813d04e10dae02d831b26b50cf60598f2325350cde2ea87088657186402443258cb2552a0c6c1bb2a82523c2038305261a3a04208853120b206341cf862e85a714ac160c52510110ade89b836f1a5d0a7e019829f06610a4e0fc8a6480d301a420386df08220adc82c912c812b3ea404a415b8cba04140ad960284ef447c76a81308243098408440b18a6a14ec9fe935324720f242c886130a06007c59640958162025429d96ff036604820add40d0b2a0292090c03f015e1c9c39980b1012a14ec0908f0d12ce034413b82931a9a3544593801123163d0c13d880903960c5418e84730a4a080c8628ed102b63b0a149c03f015e407422b4277a4c6048401f83e8812b02540d982771f52048414991490aea52141608ec48527025493687270e66433418e803f0366016c8c581cb04ee0c5404a926d0e4e06cc199805b00f63ea405881210152132442483c11aaa35649fb82031d8a056c7694277812a01ec13b40959f52048405480951be60a4cb118dea852702547d4812101620a4c9fb8df0852704847d480951be60a4c160c2c70162) (q (ReplayFast.packedGroup 6 0x3d40129537217608da064c00301ea00940649551046d032600180f5004a010417d813d035a02d43968f550192000c154806d027d03de00185e70be23c5c11b40f58006067403c80f5023603dc0e6c00302d6437411b40f58006067403c813d01ea118c11b84910415067600180f700960b14a1a81db061a08dc0c88b3d12e104f6001813d011900161ac80050082426c10441539ec6031a072c003005e0394138824d1e020f820a5c5cb048d0396001802f0296039478080ef01120592072c00301ca052c017816302a60b6408980a7036649b40f3872f0e4e17644139439109205bc08d819d0da612fc0c58d991699054e001802f01c640a40b2949902350396001814b005e07ac08c80e502c6054c16c80e302ca57848dd4153833e054c1b0926d05ea2044612872f0e4e07844139439163605bc26984d1078903960018119005e039407782d902ca00fc0ca414b839a0b640a5811b06161c9c05381f503d6077c0f4414b8006073416c803f03660d7c01781e303d607d439380b505ea0bec0b1814b1062023c28741f58006029c0178f270ade072c42981e9909206720f1c1cd05b2029c0ef819d2c42000c01782e905ea406c193816283bf000c16c802f10a6079c0b2968b24d907362838f6d03221b6c0e687fd104e000c0178f012872058a08bc0030416045c001820b035207fc126821d0a72469c3fa87f91e4e1d0c0ef80878072021a08bc1a9234e1fd47938fdb06da073c3ff87670ff21d0c38f85cf03fe093410e80d70a72045c0efc3730906429a08bc117001a00140ae821b1e5e02040988341055a0aac1ea8c1e83af000caa2820a837309c43a8821c831b000c2ba82368307000c424874b099a3a3a0b7c2f5067904de0799346825714f407385370ab5044632c8702821b0134166839f206503e617c96e2818b0f1c1e582b681771964384405b8b964d1a02cc10f095e0432001c00300b65a4402c408782ba04ba02cc0bb00b2021c0fe8090810f000c05d85d500b6021c07c805903ae173c0ff80c5205207d4492869b222a1cf48d78de08177000c2ea805903ae47d439e831b0b9e02ec4d0869a8177000c2ea80590b9e075c8fa873d03fe031405d89250d3502ee2478d9d066102a636d8110810f555c001405980b60164b51800280b304ac02c80bb00b604dc2f38f17010e3afc2f88eca810f02a41e191f7010e37aa09bc0590176000c02d85370baa1964afd813706d20e746f941378006016c29b86590baa57ec0958059017602a46058d471bda3afc76692a90076133c4248d2b246e1ee439a80d107ae3cb475b8ecb062a072c029802d20e104ae001969100b5016602d830704a6016409b82e080b304ac129800300b614dc80c830700a24c7c062813705ca060c02c41378006016c29b8b5c8257000c02d853720324c7c06281c501ab2d741298307025641ca05dc05b0006025607c955680b7000c02d80bb177215b4062965d019a09ec06a8095026e5a4c7264137800619642ea813701a902ee00185d500b609ec06a80bb012a392c32c81378ca6173c0eb8a2b0d89035605d800300b6597404a8e39012a000c02d965d018a09ec066849306d238ea05dc0bb178a161205dc4cd0006016cb2e809501521e5c416827b09260c6c8fb94471c66181416680618cb2188a02dc16f0176000cab0813700b6025403080a901aa38e4167873d1e86435c18a81cb040606e471b40d58176000c32e813700c2025425b81fd094e0354728416f8176000cab0813700b605bc266818d246e03420c6c4b7026d05be03080951c7244547164137812a02ec00195611b7e19740308dc7099a02a459385cf03ae1e5c3fa88032632171c6e280d58dc612f419b40bb8176025406a8dc3012a01846e384cd000614ec0a78c9b02c217b405484872a2e1da46df8dc5106609b442a86e30649035600180bb029e14ec2f68061012a03546768e4b02c204dc30285010b025bac0908e3881ab000c05d814f0a7617b4030809501aa04dc03e8161096e048471a416187760f1c03a8670829f01dc30784268243175c32c8809096644f4ab391370a4a552c2468ff72db655c206ac0bb000618142138077005214ec28085811916133402d85ed012a02a4043807d059e12dc28e873d1c6a20147a183150c8617240e581df1c52196425981ab083a44f484e861a8177025409080d50c0a02ec6e48dc30ca60c6c32388350e7a3d7205dc12101aa1814001803d029e143427e87c70f8a02ec3dd82a72bce0f5a0a7c095026e3932090c09500c2392c1b48e5681ab025406a8dc906d2370a06ac0d50f7200f409080950c36179c1eb80871c990356090809525761ccc06a850d0c360a7431141218cb2000a06ac0950486393205dc71b007a4a9a030c003018a018405d80cbaac2033205dc00300c214ec0658095017610246df40bb8006018429d80cb012a02ec2048e348177000c29d85ed0a6a0314329813706d6259c30286e3103e0f242138c8b2bf64d4c00f8077006a048427885e70c661b4c1c640618006025405d80611b9233d467c8e4d16f2259c722881f07b22d54a1c8e5280c302ec04a92bb0196000c0548d2b0e6a035412180611c69035604a8f4f1b8501862eb80a91a561f1c39a84cf012a090c9fb865920ca555c030852b045e08e411292372a96559c7149133029d) (ReplayFast.packedGroup 6 0x19c005804f04f20c4c5a1400d81ca04fc05080eb03fe0614006942f0656413a09fc1ff035e0284033800b04b6104c2e781c9072e0614006804f2cbe09e42cb8b6a8263104c2a982eb0171045e05080e50352478a032c065244903d61058f01022d01963968f5528e100c605591cd231d009e11f800d02a2009c063803101ea062a018c027018e08dc032800d02a2009c063823f006253b411b4027826208fc05682f5046e0224145400d846e003411f800f9e020222006c00d004e15b411f800f018e40a40dc8145027d003e145823f004e15b41768006801b08dc006828b01d609c408d80270ada08fc00780c705ee08d2007c23700ca003608d82eb047e009c2b6800f02ae00340638131804e15b4003823e801b08dc2b6800d23ca09c2007c11b001a09c41cb81a7008a04c43a387450e861e143968761046e0bac24d80b50426031c0e580e103ba0c5400093b0801b0e5c0d3804505d60ab40ae800d026209a43a2800f0e420202013c23f0342054c013400d82ba1dbc3b887450e460de4006826a804f009c063800b00620a2a0d0c23f004e031c210800b02da09c20c5c271084205b62e781d082a708dc0138f01018d0196780828a804f009c145800b04e2435439788270e4e0bd401b80a704a20954032821d0366054c94d8f370e0e1d2c0b6868b0daa078426984d121d1054e145814182824352032c0270516035c005827100ca054c0d2823e82a702b411b81e70362046c8ec81ab02a20c54156815280cb009c145800b04e24354397882700ca08fc11b81e705161764a1c929b02361b4c0d5818b097e11a45a64027815a08dc0138089047d009e11b80ef004e08740058271006e06820fdc0a703f602ba0d0c0a7046e0684a308727109213e43834027801609c40568237011208fc11482372d2e090401b80a7004e046c0d8910707a5019617a800b04e24bac0ff80ad0666044c032823724a243841204065862a0ad418a833301ae002c13882ad05560abc975872f0f0a20cc413872b069a125c128825502de3cdca23868b0bba07942f9806507650ad63298f5e8007000c23642b18006385a154c003068d0a9600182a88547000c6e9429f8006344a14ec0031a3508de00182368523000c68c428d8006398a140c0031cc909fe0018e1484ef000c730427580063732105c003041509b60018e5e84cb000c70e425780063882125c0031bb1091e0018e768487000c6ea423d800639ea119c0031cf108be0018dd0844b000c6e74219800639b210ac0031ce108260018dba840f000c70d42038006334a0fec0031c3d07d60018e8a83d7000c74441e9800639ba046c0030119078e0018dd683bf000c74141db80063a120cec0031d1d06560018e7280f3000c03c41438006386209ec0031cd504e60018e7c80db000c03640998006345a02fc00300bd015e001805680c7000c686402f800600ba012c003004900ce0018cce803b000c00e400b827a026400580a101d6018c0e4400b801602640c8813d0066050c0c280a101d6018c114813902a208643978833104e1c9c176823f014e3de479b85e7032a0c540a982a70a0a18820cac7db0b9e13dc0b441398272070a0a1c13d006606140634099814204f404c80331a82031a04cc00b0132046c1788375007e02d40a0c4e30e5d02660198185001602840758063047e06940a1821d045204e40a882ed02de1b4c10c872d1eaa1d8c39587430e5e209c393840704a20954053807b1e6e1b6436a85eb02821a442d185ab02ae02641488a7f0f96099438c85710261050612882550b961d2c8d384d111d2050420041859a8202820a1c0a11a82050a0b4c8490481050e0198119007e02840758063032a08fa005c0a101d604f405c803305163e14005413d8142350409e803302a2050c0a2c0a101d60bbc1454143806604fe05080eb0ace0904267822900c608fc033804b076203847bc845b0a3e3f9ca5790a7023606f410e413da9da028207ac0a11a820384114806700960ec49be851f201e051482840c98b9e0b42019d2d526360324050804f01d6018c27784f30a3e14942f38033024a053408a81ad05ea02cc397882701e900ce05080eb00c6013c53d85e700ce04fc168809701720bbc09e8f3701be207c41481cb1e4e407401981f1088e1c1c15d40338396028404b813d01d602e403182d100ce10a412b95eb035200cc0c28889088504fe2f380a101d6010409f800b24460bec3978827014203ac06b8634827f179c8b782ed08e904f6033832f065a10a207acf370299032605080eb00ce3f3c0b4832b1fe9028600180c9004a028409e8063011a40a407a81d6827b000c0508063011a046c2e780030142018c04680c9004a007419080f58ada4c6c0c640c98006032411b80a1003a018c04682f5276a1cbc4138f370bce3f3c2b680068193000c050801d05ea4b0c39788270192158403c40c98006028400e8063011a0bd4961872b0e861cbc41380ad00b2013412982cd288a055c0d282771e6e094c2f384df1fde417408d83f10545028600180c900f20284aef813c8143000c07a8025019201e402682c5055201b417482fd02364d6412990330592509485780a107a20c8c81b82a5087a184cab540a1800603d401280c900f2094c026806d05fa046c16482a9284a42bc1628143014104f600180c900f2)))) (q (q (ReplayFast.packedGroup 6 0x36b4880090352000c0ff808703be15d4a1b87bf1eaa0032043c0772d220a8c00481a903fe45b42b6800d0fea1fe404280758e86021a02dd3190fea1fe4042874306f1000e0048077000602c406280d500ea08f4123826d01fe016c360407581aa01dc05880c50006002498f81df00ea09da06ac0b101aa4c7c004800303be14dc03b80c51616599c0ed40d580ee02c40628003001208f4123961f0e921b6c1c881390a1a11ea058c0030012194c06a80b101f2546411940f9801203e40f585371616599c0fa40b181aa002403b80b081f30b0c00440d581f214dc9bd833301a903e68148003001201dc11e822f04da01d601e84cd02ba15d4018400380ea104c9fb8003001201dc9fb916d0ada09b40cc91a70fea1fe479380850e86426c043827480eb01d49fb9663048d0316151931f045d02c612182c3045d01d603a93f7046501d6a4c8009801201d4029938701624fdc09e40b1801240a4004807500a64e1c0589663043102c6004807500a64e1c0f48077044a14dc15686ec80eb5a8c10a8077044a002429b8075027a4c7c973821903d254842869667032901d6b5182150aea00241d0816b0432587c0f44009801201d405580b101f2031436d81a301fa077c26685752b2d03f6ab080f98162002403a8219042a4c7c266813d0f9250da062c4612ac20242058c00900ea031407e80b1166a03f486e8090818b2cec10c40b18db603f47b382e9016218dc32790828163068c36d8053104a3d542db856d211d01d613b80d101fe4c7c212826d051a05ac86e82808013031407c81050ca6041c004943910461db43a1853700ee02c4140827500a60ab4091400985de194c03b824303d60ab40298b2d0bce002403a40b1833e02ac17786530db650e440f8849183e02c2083c26d047a0d94119410581f203142ba83a104da08cc0d1840a81f30314329807701f211841128215027a034478b82ef055a02ac081c5e707b503e606284610ca6549409e40c58666031429b80d526f5031629b9025203203f40e240b1833a119410a4077812a028203ac23303d20bbc9c38f37294e0a3201fd439104603dc3b680f880670bcc2724025807e009403b8209070602c403a82b10066095c01f802527ee53340fe40b1804a00fc055827f01620b4c98640b1840e194c03a82b1035209940e486db0936240448486fb11d901de03a82b10066095c03b8b0b03f901de01f93f7004901d601285d725f2081c32980252cba08240198257099e00fc9fb81fd0a1a00f432c8a050aea1d2c95f4033804a14ec01f80c50162140c03a807727ee07f401285d5007e00cc10184dd0cb2166408182c7098602ec3859567226e1ba41028f7282070094aab80330406048408440b1804a02c49fb803e8163162c2c680c5004a14ec0a780b1004a55840198203024102c601f80330406009405882c70cba1754ad984c3226e17f42fb9642818b009401f8033040659741c4940d0562081c2c0858b04c2173c0fe84fb099a09948ac830504fe4c3408690588167067c61540458cf24c1201fc02502060ac40a180b30412031410382ad008a07f429a88090cb214a429582ef0ca600fc0558961131209fc7248313023e11fa01fc025018a040c1588143040e0bbc32c803f04ae175c267922b2a2e1b4c5d78264820702cc0628499004903160628103056103160598025008a07f401f81ff0cba1754ae780c502e64bfca0f85a08167009402281fd007e02cc0af82068167009402281fd2cba0ac40d48535208e179c5dc856d02860bbc5754045808a02cc081d561004902ce01f8257008a081c0a180252cba1e4410440b195820092022c1430be2098c158403f804a1964022803f016214ec01982030baa053c0b093071012042429284c301761c2cab8836706ba3c1c24682e28163009402281fd0286558458c8206808b009401f80450cba009429a853b28c9021600c91de808b009429d804508120422022c0b1004900fe0a1802502b609841038b1903f900368d38218801714d429b81fd036614d400682150206078c29b81fd020e077c86a872d1eaa002c2a892ff0ada16dc36986db227a12fc0f5400d8b9e14d429b81fd0aa2153c00686d30db607ac01f810503be0bd4385865329e22e6201fc1ff2ba60422006c00b0a6a14dc0fe854f001a078c912872d1eaa419c2dc400d820a077c17a80b30e5a3d5439b85b8801714d429b81fd0aa206cc00582150b9e003401f911c801b14d429b81fd0a9e154400582150b9e06240f581b302ae1b4c3858495097a086c0ef875f05ea44fa005c239089a06cc083816f03bd00060ff800d02360394050800101c2350411d802680030004072800b000b15b4a104001827e0454072800b03fe051401380450b9e06a40278355014203ac05c8097000a15b4033800105de469c34a87fd0ff2209c3c287431e6e179c823851f03e63fd40ab8085025e05f40098848828b06140724005800a0aec072800b0ada5512002c447027e0394005856d234e07fc3fa87ff1e4e4074002413f81ca002c0ff80a11a82009c02680671f760b342ff8414801b003407241318a1205c2006c1ff01420034098813f1a82009a09fc25f014104c60d480a101d60534005856d0815003607280a1001a038420981ff039202840758131035e096c1cb813f030a009a09fc0a101d6) (q (ReplayFast.packedGroup 6 0x3cc6f680e71b7e014e17a80a7099a02cc167922b203a014a059c0b11bda029c0598df10a260b3a059c0b30db21b540588ded05ea029cacf84dd194a32a40b284cf09a613443f787cd053617544fe40b3816237b417a96568163059432f8225015303cc983409b8a7a039c946408fa76a3d5c67d40598baa0164067807d05be04dc14840598baa0efc33b86eb006a016429e812b0aba15540788535006a0e2c329808f19b633b42e784fb145231448fb81f9190d023e01a808f1a9e06b4852816e811f0bd43298035008642947f5405980b20ccc1df85d50cee1bac01a83b501760754093819680b317541df86770dd600d433580bb03aa12fc370405180261024b2e814f02c217b419981208027004c29e853b00a25584b518025014e016403488490e4e021eb2e90d3054501a6b2e824a80b3029c009853b0a7a016416a81da80b3004c32c803700a214ec29e82f50ca605547f5932d04b207d2029c5ad24c90146009853b0a7a173c0ca84cf00060094053874b0e4e014410c827b044a452410a93f7246604f2028c0130a7a173c29d8195099e000c01280a70e961c9c40f851f0ca60bd494d90d50c6a16b411285e724ca411c10a4013802601442e7808c80a3004c28f853f00a2014c024824d2e0a133c0138d6500b2032478b916d0bce18642b6904f01ca173c092801b00720dec1778309127259ba02cc0130a7e014402984cf2e0a029c17a959e802714ac28f85cb01d2039402c853f0026021c03b808f066603bcad18068811f029c126808f1aca49b4883819a811f029c12088190515021e0718021a59e008203bc097022a023c1268d65018d01a62938101029a131c32d9137076e0c9c0c3806880eb0eec1dc902c80d357ac1738fd7074900862c38f0127160124126802b02360df432786db183e0874055828b28720f94120401380b2147c009802101c64e2c1be40218a52008401dc1b30701008613e837c802701a407480e50076096c02c853f0a5614a428f85cb002601dc40f87f5004205f4267805d1a561e6428e882d0eae01d408d827d097e0aec04d80870da644f4382864f0dc60e14324409b85d20bbc1f595d70171021e91586370172193c077956e80eb147c36d80a905f201d4063402181c63c049c580490056046c3279084802702ac12d851f0026038c2c38f0127160124126802b0236193c1ab821c8027004c05580e901ca00ec12d85290a3e0aec0f3827d02361b6c2338397018e1b442b684ef09da00848af85fb031e2fec4e0407780ee21240be407781c63c049c58049049a046c015864f06ae05a2034c0590a7e01a407780a701d2039401d80af0e4e498c0b482fb015a1d2c0fd887b060259cc09981c680d30164024864f049a03a4072803b015e1cb47aa872b0e861cbc41988270e4e0bec053853f0a52147c2e5816901361b4c36d85a90daa1b6408d827d097e1c143718f2705f6029c424874b010a19243229555068a076426984d102f204d40978295072a04ec61240598b9600240128077010e147c2958009004a06cc03c805901d2039401b82fb016a1c9c05381ff00d221ec3a540698a3e01e401281b3006e0bec05a872d1eaa1cbc3c288270e4e029c034801d0626035c156841327423d8c237809b248622b43a5409b8b6e2e0c31d4069806e0bec05a872d1eaa1cbc413809a80b3009407480e5006e0bec05a872d1eaa1cbc413805924c608dc034809b8602026a034d263046e03a4072803705f602d43968f550e5e209c034809b82361b6c03a406985f601b41528069041630941fb81d305c501de0048025036614ac04d80b11ef601dc02c84c706c6559a058c1b3060a0bfc08d801d0db605ba04dc055010f498c11b407784a60b947bd848907ee03a4072803700da0a9403b811b261a082c1fd83ad184a0bd400e407789120fdc12983d305fa1b6c39787a9087210dc1c984952066026c14b921f049205fc1fd40758b6e2e0c31c40538b9e1a4a028c5cf0a1500fe424813880370e8c111401781d60282006c5d501750026001800d003a005c11b84cd031a006c08d9029041600240df94af01190026001800900f2003400e8017046e063400d811b2052082c188805126f61494129917920ea0a141fb85e716b1006e0da840a802f000c004900b00f10036001800900f2402c001800900f2003405b808d046e063408b400d8006002403c8051001a4cf4805808d031a075a006c0030416067c08c800900f20c3403b802f0072046c36d800d160e08dc0c680b3082e1b42006c20b033e02340e28fd3046e06343659142801301dc001802f0076002400e800d002e082c11b85f1031a05ac060819f023602340a5857e802f000c006823702d610c2006c0030012007403b802f01ee45b4006856d0036046c36d82f9039a06d4aed863901f6005c41180750119006e001916d0ada014c004801d267a2e7c0eb808c801b45b42b680f700761dbc3b687451046003408d86db05f218e2006c053267a2e7c04694030415002603b8003005e0ab4004803f02350026001800d001208da006c003066601dc00d4009831a0e82001c00900060034177808700760ab427280b129563cda058c5e70be23c5c0f5902902da0a02043c00300ee021c2f385f11e2e078a043c0770012000c00682ef0ca63cdc4128f5505de06a415e8ac303c5) (ReplayFast.packedGroup 6 0x1cc0014037a102000a004c00b001100a605b8002801f000c069939c801700fc001800b218e196c0058029001e046a014c003064e03bcac1400f8016104c05296730d7e42741f3400b800600dc00780d100520ccc034800b064e142c29f8073231256d430781cb00ae19c42458b85024a0bec408400f800600a4007404394da010c527406980b2149a005c00b0cba000c034800b01e6420a034c00b0053000c079853d2b82149400180f30a7a00dc1938f3f01ba00a4037949705cd002e0018f0100061444005817d000603ac017803901de01742678037064e018e00182bb015600ec28e8799224a1d5c1fc81cb0731002e001800b01de144202bc3bb22f5014e5278a57041e295201bc037000600fc0318053011220c42854037800601a40f881ef039600fc02980630a22034c001865b00ae0ccc2938f0701d600bc01b80890a16462430792d7098659042c083770b9617141749163100501a6001803f00c6014c04495b50a15018e00180ef03ce02940e991330831017e00181ef2985015e001825d0261014e780800280a329a403f8a6080870844533403f8cba02a40014025800601bc0f780d8801720c400140099dba024a003c2f508ed001615f940080070024002800b00f600fcb2e8043053a02640ef82150b9e06a40018025014e0bd404793b50baa001c36c86d50e4e15c43a5884909a6020c4fe4043801600fc93180950049002601f827b001500160218009007e002c130800500060092002c195007e002c0028bb88087002401f800b00f6098403440098012010a009c5cb0026155a004c05100120092028c03f00a259740054051807e15b49fb80a7099e588c053813d0e96093a021c03f1772002a020c1ad006e07ea01fc0a10015007686a872f0f0a194c9d082ad0e561c7c01b808107be3ff417a834b0632209c2b087271fd2029c25087b30f9e212414c4017862e0aac1a5400b801200940178037014e002c86a82f50ca63fac3978727203a1b6436a8827106621243a582cf0c6a5554269801109a2179c00b880f00be02649908062802f4354397877105ea3f740209152801700bc004802516820094931801d014e1cbc393872b0e5a209c424874b010a1d0c7aa800b046e005c08d81b70db64c642db808d0ada42ec886807902ae0e1a00bc02524c608dc02b805f055213442698037007e07fc0d6801719f6223c36c86d500831c64021403f811a59d42ec81b300da0a942db856d007e193cb3985990dbe1b742c5867f216e455a01fc6331fbe179c17d8fd100f1002e3968f55004a029c3938849001600fc065956103ea4c640ca400b8e4e029c0c185d52b9e197c00595fa807f0094053872710921cbc41380410ada4c3c84785e700aa00fc17d86390c6a1b4c32780e880871f2c14c403f804a029c065803e80830094a109561019a065200ec0a7003a077c02087271092076c29d96fe8083007414f807d0616400404882fb0a32091a017c0c10082009405d80c10082009401782a305ea4004397882701ca010c9fc930e808f079c116404181ca14f402880c100a6326c64f804701ca010c051853d0baa4bfc32c88090b3214940a493350082559a051c0c1005e370c58c8dc080a7028c0598f8500a65a9c07240a381ca14d429e880901c9011e072853d008e02ccb7f80e4808f00bc06080471b863714043d439071e2092023c04701ca596c2e796a700a5011e017817a8087030402180e5004a14f40238051adfe02ca021c043035a014c0728047016614d49cb80b48087010c00280528087029c0728047016614d4021856d005e4e5c02c80870e4e1cb44248f55049601442d9404789ba0394021865301460acc02380d505ea3f7c36986590baa075206ac0c1008e028c2b680430742133407280251b8214f42058dc501aa014ca578dbd05824c3206ac0e50182009429e80590ada03c42eb80d523b236f206ac0c1193e00942668b1b0232449439f812f0396055c98440a38ada010c1d080c1016a06cc6e081a9033e06d40518052816b03040d98024808715b401780c11b8602d405981c1008502d601781630a6a03046e182a3272e50840294043814e133402182cf0e96565c80e87b9016a18c427440cf9fe6112c22f912c8083149425684b907a24204801843f2bd500be01795c301c900be01780b3099a030401280d50402014a017c0c1004a035402981ad019e00bc32e93f7045e0bec02080b50e5a3d5467d86d301d312f425440d5aac200ba067c0c1004a00bc12180cf045e01040db8b290b9e558402940cf8182009401793f701750316242839a8183039497e800301c900be050802e8177498c0594017821e005c08540b78a6a5bba059c2710182371c29b81e301ce02cc05b8e030ca60bcc7f3805301764a0a060c0b3016e13d470140b3816e380c13881e31c12031407880e700a6371c0d680c1019e194c0b782f5016630cc36984531731033e0f18271018a03c42e78052818b02dc70180c51b8e029c17a9147016e380c0f187dd1092383c9289189062a1412062c27103c614f429b80b30aad030632c82708177175c13840b784e2570c0f140b38baa09c2029c0b702ca089402993751b7d02c6073841e80a708940b280b7016602c42e58ded00a62f0c6f840b782ca089429e80e71b7e02dc6f880b30b96419205bc165044a))) (q (q (ReplayFast.packedGroup 6 0x142ec80310166012432780f1092a004686a872f10661e14413872705ea029c3a5801710924a6c79b80110da61b6400e870503ca243a016c08301d6176401680130e0a1aac89981170a56114400f80fa80271b847b984da800b004c002804b004f03c4013804d05a208ec814800b81a202ac03980d72016049400580d505de040a026c0f106520ce405382f520021cbc39388270e96212494d84d309a21b6436a87190f96210c14c86b11411004e025800500ae00a4017804d002a01bc29b8309016202fc8148089003e0344080808d0776072c03c801301563b0c44482ad05de1d6c49d87de809b00bc02584950099019e079858b0baa016432c808f2c6d013617a90070e5e209c94d86d32605012e0078031005f028caab4005805e0364007803100d200140658098800b02440b58004805f037c017804b007206d417980c501ae1b6c9968c1f05a1012e2ea802f01be19640878141002900be083849501be012c05680bd016e00bc331866d0d561b84088402f8146019c02b808d009a029402c802e817b037c083804b036e02b405182f32835012e02580291c72337c02c816b019638ca025c0a30a6e012c05e81c50146019c02b808d014a14dc02580bf017a0b6c0c08342820f037c1798041036a1b6c06182d101ae307a061c04f0db606d4800872f0e5a209c7aa80d70185037e06f95570235037e08d80291da213340378e37014e1cc45d840db877a0f3403c40d581263c5c06240d381fa0fcc578408f8c1a03b2020c0f10081016e30c805a802b00a400a8e388027004c93b408782320052040c0b50102023a00ac0151c761434266800f0ca619645028582802b13340078653010e38cc1569495002a34a2043c0ed0c1a183c0798cdf001e01642c5858d020e021c71b408980e202e404440cd879e0ef45788bb68197015c03380a3014a0134017808c818b03c401340c180f602ee00082d0814b015c03380a301b500be02d8b11005d01ee03d80de80f301ec052402f80f200ba02dc05b005d02ce28b802e809f013c017404b809600ba051c0a3005d0136026802e80e701cc017406780ce00ba057c0ab07f1007600e800e81532db406240a1876e0f8a03ac3bd00e900269b38008813f01b4337402d8cda00b204ec231000902567798004810b020caa3401b803600c203ec083035501e6033809c80b7019c04f404186de009a007c031008202540378005099a01e4053800f012206dc094400f8062010404a800500de01e4007926101a1003e007803100820254002806f00f2029c26681910251003e0188041012a01a401e80f301da183c203860d00de01e4077800507de016c007811d020e15d47d7809880b700c4020809500de01e4002948f26a211f404c403d8062001402d803d22922c2c03c806f008100f602d80050aea00f4059815d0352469c3fa87f90e860214097405b80620254020d557006303c4002c005005200c40608041017603a403e81b3014e020c085803900921764327932d023606ecaa384bf02ae02bc393872b0e9602143a188d711de2414096847118c10106002802900620304085803900b6010403e84cb20163c5c8b680a10bce15b4086405b800a00a401880c1021600e4065806905d2016c02a91a30bfe15b42288065833e094c14482e507260fdc9e190770e7d016e002802900620304050802b05f6132c03e4041800a00a469988112002133c0e5872f015220cc07583150092193c99b80ec80630014014800102ba01ec0ff80310082016c29c807d01be029c91288670e61016e01480011aca0284066856d00b61d4405d405b8052000402d806500f9016e014800102ba3c5c0de85e7021101060028029000200e402040318052000401c8031008301048058f1722da3f4c05085e70ada0c2408640418052000403d81ff00fa037c02040318052000403d81ff006214e403e80df014e489439387db0b9e212407280a8806300a4000815d0072359405080cd0ada164c07980a9099e00c405d805b00ca046c0de807c819b00a40d4916d09da01f42f382fb01ae2052002c0d52aae035403780d3012a0334051802f244a1cb47aa87630cb206b4a388cfb0ada17540024119812a555a023c0571011006e17a82d08007011c001400b8016006a010c0210005026e04d8002822f002c7fc40b18162000a089cadf000501de03b8002821f04ac001410d80160dea015c00b0055035e00580d68217002c22c410980160a3a083c2830005041611080028093002c02441018b7a000a07fc33f00050246005809081fb051c00140fba29a000a07cd2b5000503de8ec800281e74b5c00140f18006002c12640ef8a12000a076d189000503ae864800281d3161c00140e7a4a2000a072d3730005038e429800281c344d400140db81b6000a06fc00b0225037606f800281b3002c6a3407180e2000a06ac00b0515034e0058e4a819b002c76540cb801609ca060c00b044502ee00581ce81730cb400140b780160c4a05ac32f000502ce0058ecc8153002c0bb40a580160b5a051c0ed0005019e03380028143002c0a6409980163afa04ac0f10005024e0718002811f0374001408d81b2000a044c55f0005020e0f38002810307b4001407f81a6000a03ec00b017101e60058e3480e70384001406f81ce000a036c53f0005015e29e8002807f) (ReplayFast.packedGroup 6 0x6004801500820004003d0d50e5e1e1417a800680130034076860501de00740088013005600540188525099a173c329800914520c54900400d8ca600540ff80ef003a004400985cf145628a461980b72a86003200bc5cf0051000e0ae8002801b00ac29280f30b16163400f8023054e0c5401680eb1fee0034245840f03ed005600b80250069001e3298007003e179c153802c8017002c04e4001802a0002022c0870001010e051800080830464000400d801a556a01fc09b000100ee0308000806f002c2584035ad4a0002018c00b012900beaab8000805b52ec000400380061fda015c047000100a60018216800b001406e4027801638e2012c5370001008e001834c8043000c1a7401f80060d4200ec6590001006e0058e568033002c728401780de0002009c5d500010046000800d029e019c25684b9013d003602c8000801700a4000400580ae00060248001000a010402780b3017601cc02d8f16800b0124000864f01e200c4002800b003a008404980e9043a12fc37d80ab02361b6c4589516801700e40788031018e002c03b81150a4a17fc02a91a30ada003408d837d0815003607b830500ca0aea005c0030bb200c417782ad06a21e043bf8fbf0fba50e431b811b0da612fc38286e30c92191418a860500fa03b415d96ab02f9001600180010062031400282d1019203040d4815d04361d7c3ae8761202e1f6c38f91a701ca15b40be91a300ba115408a4005818a0124327900b000a046c015826e800b03148b6856d006208ec814800b0006064c07a400180060004936872d0ec606cc002815d0b9e086a002c00300620124327800124da1cbc3c293a10e4e06cc05680a7000a1764018872f104e03c4006811b097e0042006d4390061001603d801b0e96049443d815910d90006056803100020104059801b0186009c08d4003800a000c00081ff001a01ec06280310936046c81480132bc203d2009c003000a05b4000400d800a0124006861900750036002800303fe0314018849b023608ec009851f1aca035c294806d00320004276857b005a005c028801f004a1174006401f8026000c0ff8005018a00c424d811b0476147c6b280d709da00b400080170032014402486f9003d005e00280030062126c08d81ff018a08ec00980d70a3e3594276802d09e2008c2bd857d009200d4295852900da0064000861701b617947f9867f001a1bcc00b821f0385003600181ff092a00342d087050386163c899805e805b000c002800103fe4ac42c98597004a0a1c57883cb00f1009600c800303fe1884012802d038605d4017402d80060014018849b14e618741494025800a000c018849b0236125489987050892112c531834114c1004e00280030062126c08d81ff018a08ec00080490c9e004c0e18175004a00b40698af107da00ec3108407005f001400180310936046c0008037055a0d04017845f007e01ac0fc8af6807f000c002800100620ab424b849b093a00fc5828abb158e1a2c63e93c6807f000c002800100620ab424b849b27ce07e44218aad044e2af201bc005000600c424d811b15262a44544803703f2117c1338a848077001400180310936046c0ff80c5047600042f385ff00760ab443b887505de59ba01dc003000a00040188007022900de00180050062125c24d8a9315122a54545822b23d900be0018005000200c424d8aa5152e541c542402d8026001400180310936046c0ff8049006a000401686df0df203342d085a30aca4164067402d802600140018001003f057400181ff000a00c424d811b018a08ec0e18175092e127452d8a5d0d061acc421879d278e1102009c0190026005a00cc1a90005005e002800323020002009c003000a0004018849b03fe034c07e8a6115e20ab41f68b32801b000c24a8053041a010a002c4950cb21754006870b0d7e0014916956701d50016001802f092a00342ea86590e16016401481ff000a011431585650b4244dc1e383b715e100160018495001a555c02385d50cb21c2c35f80130a4a00a40ff92ff0b324b940a4867925da55c40308f132669000e0028119000a005c2ec8031092a03c402480d7006a008404b80c70006007c18a807f003202d405c921f0faa443412285650ada15f40c8840b20b2046c06780850e0a0aec371953f28a10066001807f062a02cc0108039012e012401a85d90062133c00c817d0e1a03b430286170c1e511c41680b5006e022c90f80a10b4609141c98546803f125401080f1018e012401a80b3006200b401d82bb003e133c0be803f00da03b4070861711c60cec46d401f815600e404b91250a3a1e640e5875701d605f402e80af0a56114400f80dc805b03c40638049006a01f40164003804202cc01c80f1018e012401a85d9009605f4267805d009a018c15d80030059018e0ba8062809b0084025817d099e035c2ec8315009a00ec15d91252d5654fc3fa882d0c921b8c2df9512809b008404b8049006a1764041824900ea059c01b404b806203b407380e30c0a0c540e58083288e0aec9c1882c8043012401a85d901260074010803f00da1c34076811301ce03e430b860f179e02848a781bf1fda02a2010c0f101d208740cf80ab0452024c0248035006205a41208021103e133c28f9439224a020408d81cb037e03fc122401d8a7204140498020802f)) (q (ReplayFast.packedGroup 2 0x7c0108353001500160008003000e007401f8041054e00ec0168d2f0c0a179c03882a1000a072c00480370082007401f8017004d0026000803d0ca61d7c3b28fbf10663cdc19a8646800f13340098001007a007401f8003008a173c3298a290e961612001c001000e00f2000c001001e03bc00880030121) (ReplayFast.packedGroup 1 0xbc02180010006001c00e803f003601740208027000a00243c1871f007240d2004c003000e007401f8001007a0104013800500660064329802b0a4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43905 : (runProg 6 (evenMask 217) (s43905,get4 s43905 0) p43905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [4, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [4] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 42] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 47] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h8 h10 h38 h46 h47 h54 h55 h74 h85 h100 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u55 (R u47 (R u37 Z1972 37) 47) 55)
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s43905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3750,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z778,(R Z4568 u100 100),Z778,Z778⟩,⟨(R Z1473 u21 21),Z5385,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2587,Z6818,Z2587,Z2587⟩⟩,⟨⟨(R Z162 u8 8),(R Z3996 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z930,(R Z4778 u8 8),Z930,Z930⟩,⟨(R u91 Z1580 91),(R Z5814 u124 124),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2946,Z7107,Z2946,Z2946⟩⟩,⟨⟨Z396,Z4173,Z396,Z396⟩,⟨(R u85 Z1123 85),(R Z4899 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1812 u100 100),Z6072,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7697,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨Z648,Z4340,Z648,Z648⟩,⟨Z1254,Z5146,Z1254,Z1254⟩,⟨Z2170,Z6454,Z2170,Z2170⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z806,(R Z4640 u124 124),Z806,Z806⟩,⟨Z1507,Z5452,Z1507,Z1507⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z6892,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4024 u8 8),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z980 91),(R Z4807 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1629 u64 64),Z5958,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u121 Z2982 121),Z7308,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4220,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1169 u21 21),Z5065,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1890 101),Z6137,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z3355⟩,⟨⟨(R u46 Z680 46),Z4395,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R Z1354 u74 74),Z5178,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u124 124),Z6504,(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R u108 (R Z2274 u100 100) 108) u124 124)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z824,Z4704,Z824,Z824⟩,⟨Z1529,Z5530,Z1529,Z1529⟩,⟨(R u55 Z2815 55),Z6948,(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨(R Z297 u69 69),Z4077,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u116 Z1025 116),(R (R Z4839 u8 8) u100 100),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1649,Z5995,Z1649,Z1649⟩,⟨(R u121 Z3136 121),Z7400,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z534,Z4261,Z534,Z534⟩,⟨Z1212,Z5088,Z1212,Z1212⟩,⟨Z2011,Z6294,Z2011,Z2011⟩,Z3413⟩,⟨⟨(R Z718 u74 74),Z4461,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1384 91),(R Z5237 u100 100),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 Z2401 47),Z6717,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3962 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z894,(R Z4752 u8 8),Z894,Z894⟩,⟨Z1547,Z5700,Z1547,Z1547⟩,⟨(R u57 Z2929 57),Z7056,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z380,Z4132,Z380,Z380⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4869 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1728,Z6046,Z1728,Z1728⟩,⟨(R (R Z3209 u110 110) u118 118),Z7503,(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨(R u10 Z579 10),Z4297,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1235,Z5109,Z1235,Z1235⟩,⟨(R u57 Z2067 57),Z6319,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3471⟩,⟨⟨(R u47 Z740 47),Z4524,(R u47 Z740 47),(R u47 Z740 47)⟩,⟨(R u27 Z1401 27),Z5340,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2516 121),Z6767,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z784,(R (R Z4579 u100 100) u124 124),Z784,Z784⟩,⟨(R u85 Z1482 85),Z5401,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u55 Z2613 55),Z6829,(R u55 Z2613 55),(R u55 Z2613 55)⟩⟩,⟨⟨(R Z166 u8 8),(R Z4007 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z934,(R Z4786 u8 8),Z934,Z934⟩,⟨(R u91 Z1590 91),Z5849,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2950 57),Z7118,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z400,Z4181,Z400,Z400⟩,⟨(R u85 Z1129 85),Z4906,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1817,Z6111,Z1817,Z1817⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨(R Z666 u69 69),Z4353,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5155 u100 100),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2194 u44 44),Z6461,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z810,Z4657,Z810,Z810⟩,⟨Z1511,(R (R Z5470 u100 100) u124 124),Z1511,Z1511⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6920,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4035 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z992,(R Z4815 u8 8),Z992,Z992⟩,⟨Z1634,Z5971,Z1634,Z1634⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7312,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 Z475 10),Z4232,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1180,Z5071,Z1180,Z1180⟩,⟨(R u101 Z1895 101),Z6234,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z3373⟩,⟨⟨(R u46 (R u10 Z684 10) 46),(R Z4412 u124 124),(R u46 (R u10 Z684 10) 46),(R u46 (R u10 Z684 10) 46)⟩,⟨(R Z1358 u74 74),Z5185,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u46 Z2341 46),Z6536,(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z828,Z4716,Z828,Z828⟩,⟨Z1535,Z5601,Z1535,Z1535⟩,⟨(R u55 (R (R Z2830 u39 39) u53 53) 55),Z6971,(R u55 (R (R Z2830 u39 39) u53 53) 55),(R u55 (R (R Z2830 u39 39) u53 53) 55)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4088,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1029,(R (R Z4849 u8 8) u100 100),Z1029,Z1029⟩,⟨Z1653,Z5999,Z1653,Z1653⟩,⟨(R u121 Z3143 121),Z7423,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4267,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1223,(R Z5092 u100 100),Z1223,Z1223⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),Z6306,(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,Z3420⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4472,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u91 Z1389 91),Z5283,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 (R (R Z2408 u39 39) u45 45) 47),Z6722,(R u47 (R (R Z2408 u39 39) u45 45) 47),(R u47 (R (R Z2408 u39 39) u45 45) 47)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3976 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z904,(R (R Z4758 u8 8) u100 100),Z904,Z904⟩,⟨Z1552,(R Z5713 u100 100),Z1552,Z1552⟩,⟨(R u121 Z2933 121),Z7060,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z384,Z4143,Z384,Z384⟩,⟨Z1095,(R Z4882 u8 8),Z1095,Z1095⟩,⟨(R Z1737 u38 38),Z6058,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u128 Z3241 128),Z7514,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4303 u124 124),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1240,(R Z5117 u100 100),Z1240,Z1240⟩,⟨(R u121 Z2102 121),Z6358,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3479⟩,⟨⟨Z753,Z4536,Z753,Z753⟩,⟨(R u91 Z1421 91),Z5350,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u54 Z2547 54),Z6771,(R u54 Z2547 54),(R u54 Z2547 54)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z796,Z4596,Z796,Z796⟩,⟨Z1496,Z5431,Z1496,Z1496⟩,⟨(R Z2646 u119 119),Z6840,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨Z175,(R (R Z4012 u8 8) u100 100),Z175,Z175⟩,⟨(R u27 Z941 27),(R Z4793 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1597 91),(R Z5869 u124 124),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2954 57),Z7129,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z404,Z4188,Z404,Z404⟩,⟨Z1138,Z4937,Z1138,Z1138⟩,⟨Z1831,Z6122,Z1831,Z1831⟩,Z3321⟩,⟨⟨Z671,Z4363,Z671,Z671⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5165,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2250 108),Z6494,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z815,(R Z4664 u124 124),Z815,Z815⟩,⟨Z1516,Z5480,Z1516,Z1516⟩,⟨(R u54 Z2771 54),Z6924,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4043 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1010,(R (R Z4828 u8 8) u100 100),Z1010,Z1010⟩,⟨(R u128 Z1641 128),Z5975,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7335,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u10 Z482 10),(R Z4244 u124 124),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R Z1199 u119 119),Z5076,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1901 101),Z6250,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3380⟩,⟨⟨(R u10 Z688 10),(R Z4432 u100 100),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1372 27),(R Z5190 u124 124),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),Z6540,(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z859 65),(R Z4738 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1539,Z5634,Z1539,Z1539⟩,⟨(R u55 (R u54 Z2862 54) 55),Z6982,(R u55 (R u54 Z2862 54) 55),(R u55 (R u54 Z2862 54) 55)⟩⟩,⟨⟨Z332,(R Z4112 u124 124),Z332,Z332⟩,⟨(R u116 Z1033 116),(R Z4855 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6031,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z3155,Z7434,Z3155,Z3155⟩⟩,⟨⟨(R u91 Z557 91),Z4272,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1227 u8 8),Z5097,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2053,Z6311,Z2053,Z2053⟩,Z3441⟩,⟨⟨(R u47 Z728 47),Z4492,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u91 Z1393 91),Z5312,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2444 47),Z6734,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3983 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z909,(R Z4764 u8 8),Z909,Z909⟩,⟨(R u27 Z1559 27),(R Z5772 u100 100),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2938 121),Z7072,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z388,Z4148,Z388,Z388⟩,⟨Z1109,(R Z4887 u8 8),Z1109,Z1109⟩,⟨(R Z1761 u100 100),Z6064,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u128 Z3294 128),Z7633,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u108 Z611 108),Z4316,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1246,Z5125,Z1246,Z1246⟩,⟨(R u46 (R u10 Z2124 10) 46),Z6364,(R u46 (R u10 Z2124 10) 46),(R u46 (R u10 Z2124 10) 46)⟩,Z3495⟩,⟨⟨Z764,(R Z4544 u124 124),Z764,Z764⟩,⟨(R u91 Z1426 91),(R Z5360 u124 124),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u54 Z2560 54),Z6783,(R u54 Z2560 54),(R u54 Z2560 54)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z802 u8 8),Z4616,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1503,Z5439,Z1503,Z1503⟩,⟨(R u116 Z2686 116),Z6887,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z184,(R Z4017 u8 8),Z184,Z184⟩,⟨(R u91 Z971 91),(R Z4802 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1617,Z5953,Z1617,Z1617⟩,⟨(R u121 Z2978 121),Z7296,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4204,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u55 Z1157 55),(R Z5044 u124 124),(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6130,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z3341⟩,⟨⟨(R u46 Z675 46),Z4376,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1329,Z5174,Z1329,Z1329⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u124 124),Z6500,(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R u108 (R Z2270 u100 100) 108) u124 124)⟩,Z3577⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3833,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z820,(R Z4684 u124 124),Z820,Z820⟩,⟨Z1525,Z5508,Z1525,Z1525⟩,⟨(R u54 (R (R Z2778 u38 38) u53 53) 54),Z6936,(R u54 (R (R Z2778 u38 38) u53 53) 54),(R u54 (R (R Z2778 u38 38) u53 53) 54)⟩⟩,⟨⟨Z290,Z4052,Z290,Z290⟩,⟨Z1016,(R Z4834 u8 8),Z1016,Z1016⟩,⟨(R u128 Z1645 128),Z5989,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u57 Z3106 57),Z7353,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z512,Z4253,Z512,Z512⟩,⟨Z1205,Z5082,Z1205,Z1205⟩,⟨(R u101 Z1938 101),Z6262,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z3386⟩,⟨⟨Z699,Z4452,Z699,Z699⟩,⟨(R u91 Z1380 91),Z5202,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6572,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3632⟩⟩,⟨⟨⟨Z88,Z3926,Z88,Z88⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4747 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1543,Z5676,Z1543,Z1543⟩,⟨(R u128 (R u116 Z2902 116) 128),Z6993,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R Z348 u69 69),Z4124,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1070 85),(R (R Z4861 u8 8) u100 100),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6041,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u54 (R u46 Z3175 46) 54),Z7445,(R u54 (R u46 Z3175 46) 54),(R u54 (R u46 Z3175 46) 54)⟩⟩,⟨⟨(R u10 Z566 10),Z4284,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1231,Z5101,Z1231,Z1231⟩,⟨(R Z2060 u100 100),Z6315,(R Z2060 u100 100),(R Z2060 u100 100)⟩,Z3447⟩,⟨⟨(R u47 Z734 47),Z4508,(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u27 Z1397 27),Z5320,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u128 (R u108 Z2480 108) 128),Z6739,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3665⟩⟩,⟨⟨⟨Z139,(R Z3988 u8 8),Z139,Z139⟩,⟨Z922,(R Z4769 u8 8),Z922,Z922⟩,⟨(R u27 Z1566 27),Z5809,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2942 121),Z7084,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z392,Z4163,Z392,Z392⟩,⟨(R u54 Z1113 54),(R Z4892 u8 8),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1773,Z6068,Z1773,Z1773⟩,⟨(R u128 Z3304 128),Z7644,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R Z640 u45 45),Z4327,(R Z640 u45 45),(R Z640 u45 45)⟩,⟨Z1250,Z5132,Z1250,Z1250⟩,⟨(R u10 Z2137 10),Z6370,(R u10 Z2137 10),(R u10 Z2137 10)⟩,Z3510⟩,⟨⟨(R Z774 u111 111),(R Z4560 u100 100),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1468 u21 21),(R Z5370 u124 124),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2577,Z6795,Z2577,Z2577⟩,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3752,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z780,(R Z4572 u100 100),Z780,Z780⟩,⟨(R u85 Z1475 85),Z5388,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2592 u118 118),Z6819,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨(R Z163 u8 8),(R Z4000 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z931,(R Z4783 u8 8),Z931,Z931⟩,⟨(R u91 Z1584 91),Z5816,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2947 57),Z7108,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z397,Z4176,Z397,Z397⟩,⟨(R u85 Z1124 85),(R Z4900 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1813 u100 100),Z6106,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u128 (R Z3312 u124 124) 128),Z7733,(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨Z650,Z4343,Z650,Z650⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5148 u100 100),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u47 Z2181 47),Z6456,(R u47 Z2181 47),(R u47 Z2181 47)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3813,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z807,Z4644,Z807,Z807⟩,⟨Z1508,Z5460,Z1508,Z1508⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z6893,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩⟩,⟨⟨(R Z192 u100 100),(R Z4028 u8 8),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u91 Z982 91),(R Z4809 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1630 u64 64),Z5966,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7309,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 Z463 10),Z4225,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u85 Z1175 85),Z5066,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1891 101),Z6138,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z3357⟩,⟨⟨(R u46 Z681 46),Z4396,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1355,Z5179,Z1355,Z1355⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u124 124),Z6533,(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R u108 (R Z2275 u100 100) 108) u124 124)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z825,(R Z4709 u124 124),Z825,Z825⟩,⟨Z1531,Z5579,Z1531,Z1531⟩,⟨(R u55 Z2824 55),Z6949,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R Z298 u69 69),Z4079,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1026,(R Z4842 u8 8),Z1026,Z1026⟩,⟨(R u128 Z1650 128),Z5996,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u121 Z3137 121),Z7401,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4263,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1214,Z5089,Z1214,Z1214⟩,⟨Z2028,Z6295,Z2028,Z2028⟩,Z3415⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4463,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u91 Z1385 91),Z5241,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u47 (R (R Z2403 u39 39) u45 45) 47),Z6719,(R u47 (R (R Z2403 u39 39) u45 45) 47),(R u47 (R (R Z2403 u39 39) u45 45) 47)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3966,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z896,(R Z4753 u8 8),Z896,Z896⟩,⟨Z1548,Z5703,Z1548,Z1548⟩,⟨(R u121 Z2930 121),Z7057,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z381,Z4135,Z381,Z381⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4874 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1733 u38 38),Z6048,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z3211,Z7504,Z3211,Z3211⟩⟩,⟨⟨(R Z590 u44 44),Z4299,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1237,Z5113,Z1237,Z1237⟩,⟨(R Z2086 u45 45),Z6320,(R Z2086 u45 45),(R Z2086 u45 45)⟩,Z3472⟩,⟨⟨(R u47 Z742 47),Z4525,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u27 Z1402 27),Z5341,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2529 121),Z6768,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3757,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z787,(R (R Z4580 u100 100) u124 124),Z787,Z787⟩,⟨Z1483,Z5410,Z1483,Z1483⟩,⟨(R Z2618 u52 52),Z6830,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z167 u8 8),(R Z4008 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z935,(R Z4787 u8 8),Z935,Z935⟩,⟨(R u91 Z1591 91),Z5858,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2951 57),Z7119,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z401,Z4183,Z401,Z401⟩,⟨Z1132,(R Z4911 u100 100),Z1132,Z1132⟩,⟨Z1819,Z6112,Z1819,Z1819⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R Z668 u69 69),Z4355,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5158,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2198 108),Z6462,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,Z4659,Z811,Z811⟩,⟨Z1512,Z5476,Z1512,Z1512⟩,⟨(R u54 Z2764 54),Z6921,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4036 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z995,(R (R Z4816 u8 8) u100 100),Z995,Z995⟩,⟨Z1635,Z5972,Z1635,Z1635⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7332,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z478 10),Z4236,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1182,Z5072,Z1182,Z1182⟩,⟨(R u101 Z1896 101),Z6236,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z3375⟩,⟨⟨Z685,Z4416,Z685,Z685⟩,⟨(R u27 Z1363 27),(R Z5187 u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 Z2342 46),Z6537,(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z829,(R Z4724 u124 124),Z829,Z829⟩,⟨Z1536,Z5602,Z1536,Z1536⟩,⟨(R u55 (R Z2831 u39 39) 55),Z6972,(R u55 (R Z2831 u39 39) 55),(R u55 (R Z2831 u39 39) 55)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4096,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u116 Z1030 116),(R Z4852 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1659,Z6000,Z1659,Z1659⟩,⟨(R u121 Z3144 121),Z7424,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4268,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1224 u8 8),Z5093,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z6308,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,Z3425⟩,⟨⟨Z724,(R Z4476 u100 100),Z724,Z724⟩,⟨(R u91 Z1390 91),Z5294,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2435,Z6723,Z2435,Z2435⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3977 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z905,(R Z4759 u8 8),Z905,Z905⟩,⟨Z1553,(R Z5754 u100 100),Z1553,Z1553⟩,⟨(R u121 Z2934 121),Z7068,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z385,Z4144,Z385,Z385⟩,⟨Z1106,(R Z4884 u8 8),Z1106,Z1106⟩,⟨Z1758,Z6061,Z1758,Z1758⟩,⟨(R (R Z3263 u111 111) u119 119),Z7522,(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩,⟨⟨Z608,(R Z4304 u124 124),Z608,Z608⟩,⟨Z1241,Z5120,Z1241,Z1241⟩,⟨(R u121 Z2106 121),Z6361,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3489⟩,⟨⟨Z755,Z4539,Z755,Z755⟩,⟨(R u91 Z1422 91),Z5351,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u54 Z2548 54),Z6779,(R u54 Z2548 54),(R u54 Z2548 54)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z798 u8 8),Z4600,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1500,Z5432,Z1500,Z1500⟩,⟨(R u116 Z2674 116),Z6848,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z178,(R Z4013 u8 8),Z178,Z178⟩,⟨(R u27 Z945 27),(R (R Z4796 u8 8) u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1598 91),Z5871,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2955 57),Z7137,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z405,Z4192,Z405,Z405⟩,⟨(R Z1147 u118 118),Z4946,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6124,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3322⟩,⟨⟨(R u10 Z672 10),Z4364,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1307,Z5171,Z1307,Z1307⟩,⟨(R u108 Z2253 108),Z6497,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3572⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3824,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z817,Z4668,Z817,Z817⟩,⟨Z1518,Z5490,Z1518,Z1518⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),Z6932,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4044 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1011 u52 52),(R Z4829 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u128 Z1642 128),Z5982,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7343,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u10 Z483 10),Z4247,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1201,Z5077,Z1201,Z1201⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6254,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z3382⟩,⟨⟨(R u46 (R u10 Z689 10) 46),Z4436,(R u46 (R u10 Z689 10) 46),(R u46 (R u10 Z689 10) 46)⟩,⟨(R u27 Z1377 27),Z5192,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R (R Z2351 u38 38) u45 45) 46),Z6569,(R u46 (R (R Z2351 u38 38) u45 45) 46),(R u46 (R (R Z2351 u38 38) u45 45) 46)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4739 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1540,Z5639,Z1540,Z1540⟩,⟨(R u55 (R u54 Z2863 54) 55),Z6983,(R u55 (R u54 Z2863 54) 55),(R u55 (R u54 Z2863 54) 55)⟩⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,⟨(R u116 Z1034 116),(R Z4857 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6032,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z3158,Z7435,Z3158,Z3158⟩⟩,⟨⟨(R u91 Z558 91),(R Z4276 u100 100),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1228,Z5098,Z1228,Z1228⟩,⟨Z2057,Z6312,Z2057,Z2057⟩,Z3443⟩,⟨⟨Z729,Z4500,Z729,Z729⟩,⟨Z1394,Z5313,Z1394,Z1394⟩,⟨(R u46 Z2450 46),Z6736,(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3984 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z914,(R (R Z4765 u8 8) u124 124),Z914,Z914⟩,⟨(R u27 Z1560 27),(R (R Z5783 u100 100) u124 124),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2939 121),Z7073,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z389,(R Z4152 u100 100),Z389,Z389⟩,⟨(R u54 Z1110 54),(R Z4888 u8 8),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R Z1762 u100 100),Z6065,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u128 Z3298 128),Z7634,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R Z612 u74 74),Z4319,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1247,Z5126,Z1247,Z1247⟩,⟨(R u10 Z2126 10),Z6366,(R u10 Z2126 10),(R u10 Z2126 10)⟩,Z3496⟩,⟨⟨Z771,Z4548,Z771,Z771⟩,⟨(R u91 Z1428 91),Z5361,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2565 u52 52),Z6784,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z803 u8 8),Z4620,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1504,(R Z5440 u124 124),Z1504,Z1504⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z6889,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩⟩,⟨⟨Z188,(R Z4020 u8 8),Z188,Z188⟩,⟨(R u91 Z973 91),(R (R Z4803 u8 8) u100 100),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1620,Z5954,Z1620,Z1620⟩,⟨(R u121 Z2979 121),Z7297,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z421 1),Z4208,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u55 Z1158 55),(R Z5051 u124 124),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6131,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3351⟩,⟨⟨(R u10 Z676 10),Z4380,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1344,(R Z5175 u124 124),Z1344,Z1344⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6501,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z821,Z4688,Z821,Z821⟩,⟨Z1526,Z5510,Z1526,Z1526⟩,⟨(R u54 (R Z2779 u38 38) 54),Z6937,(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨(R Z294 u69 69),Z4056,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u116 Z1019 116),(R (R Z4835 u8 8) u124 124),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1646,Z5990,Z1646,Z1646⟩,⟨(R u57 Z3112 57),Z7354,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4255,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1206,Z5084,Z1206,Z1206⟩,⟨(R u101 Z1985 101),Z6263,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z3388⟩,⟨⟨Z700,Z4453,Z700,Z700⟩,⟨(R u91 Z1381 91),Z5206,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 Z2388 47),Z6713,(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3930,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z883,(R (R Z4748 u8 8) u124 124),Z883,Z883⟩,⟨Z1544,Z5678,Z1544,Z1544⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7001,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R Z349 u69 69),Z4127,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1072 85),(R (R Z4862 u8 8) u100 100),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6042,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u54 (R u46 Z3178 46) 54),Z7453,(R u54 (R u46 Z3178 46) 54),(R u54 (R u46 Z3178 46) 54)⟩⟩,⟨⟨(R u10 Z567 10),Z4287,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1232,Z5102,Z1232,Z1232⟩,⟨Z2061,Z6316,Z2061,Z2061⟩,Z3449⟩,⟨⟨Z735,Z4512,Z735,Z735⟩,⟨(R u27 Z1398 27),Z5323,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u128 Z2481 128),Z6740,(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3666⟩⟩,⟨⟨⟨Z141,(R Z3991 u8 8),Z141,Z141⟩,⟨Z924,(R Z4771 u8 8),Z924,Z924⟩,⟨(R u27 Z1570 27),(R Z5811 u124 124),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2943 121),Z7085,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z393,Z4164,Z393,Z393⟩,⟨(R u54 Z1114 54),(R Z4894 u8 8),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R Z1787 u39 39),Z6069,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u128 Z3305 128),Z7652,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R Z642 u45 45),Z4328,(R Z642 u45 45),(R Z642 u45 45)⟩,⟨Z1251,Z5134,Z1251,Z1251⟩,⟨(R u108 Z2145 108),Z6371,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3512⟩,⟨⟨(R Z775 u111 111),(R Z4561 u100 100),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1469 u21 21),Z5371,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u116 Z2581 116),Z6796,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z781,(R Z4573 u100 100),Z781,Z781⟩,⟨Z1476,Z5389,Z1476,Z1476⟩,⟨Z2594,Z6820,Z2594,Z2594⟩⟩,⟨⟨(R Z164 u8 8),(R Z4001 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z932,(R Z4784 u8 8),Z932,Z932⟩,⟨(R u91 Z1585 91),Z5839,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2948 57),Z7109,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z398,(R Z4179 u124 124),Z398,Z398⟩,⟨(R u85 Z1126 85),(R (R Z4901 u8 8) u124 124),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1814 u100 100),Z6109,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z656,Z4344,Z656,Z656⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5150 u100 100),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2185,Z6458,Z2185,Z2185⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3814,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z808,Z4652,Z808,Z808⟩,⟨Z1509,Z5462,Z1509,Z1509⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),Z6917,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩⟩,⟨⟨(R Z193 u100 100),(R Z4032 u8 8),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z985,(R (R Z4810 u8 8) u124 124),Z985,Z985⟩,⟨(R Z1631 u64 64),Z5969,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7310,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z471 10),Z4227,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u85 Z1176 85),Z5067,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1892 101),Z6139,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z3359⟩,⟨⟨(R u10 Z682 10),Z4404,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1356 u74 74),Z5181,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2320 101),Z6534,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3598⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3859,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z826,(R Z4711 u124 124),Z826,Z826⟩,⟨Z1532,(R Z5584 u124 124),Z1532,Z1532⟩,⟨(R u55 (R (R Z2827 u39 39) u53 53) 55),Z6950,(R u55 (R (R Z2827 u39 39) u53 53) 55),(R u55 (R (R Z2827 u39 39) u53 53) 55)⟩⟩,⟨⟨Z300,Z4080,Z300,Z300⟩,⟨Z1027,(R Z4845 u8 8),Z1027,Z1027⟩,⟨(R u128 Z1651 128),Z5997,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u121 Z3138 121),Z7402,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4264,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1216,Z5090,Z1216,Z1216⟩,⟨(R (R Z2032 u38 38) u39 39),Z6302,(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,Z3417⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4464,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u91 Z1387 91),Z5279,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 (R (R Z2404 u39 39) u45 45) 47),Z6720,(R u47 (R (R Z2404 u39 39) u45 45) 47),(R u47 (R (R Z2404 u39 39) u45 45) 47)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3970,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z898,(R Z4755 u8 8),Z898,Z898⟩,⟨Z1549,Z5707,Z1549,Z1549⟩,⟨(R u121 Z2931 121),Z7058,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z382,Z4136,Z382,Z382⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4876 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z1734 u38 38),Z6054,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u55 (R u47 Z3225 47) 55),Z7512,(R u55 (R u47 Z3225 47) 55),(R u55 (R u47 Z3225 47) 55)⟩⟩,⟨⟨Z596,Z4300,Z596,Z596⟩,⟨Z1238,Z5114,Z1238,Z1238⟩,⟨(R u121 Z2093 121),Z6354,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3473⟩,⟨⟨Z751,Z4528,Z751,Z751⟩,⟨(R u27 Z1403 27),Z5345,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2537,Z6769,Z2537,Z2537⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z789,(R Z4584 u100 100),Z789,Z789⟩,⟨(R u85 Z1487 85),(R Z5415 u124 124),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u116 Z2623 116),Z6831,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z172,(R (R Z4009 u8 8) u100 100),Z172,Z172⟩,⟨Z936,(R Z4788 u8 8),Z936,Z936⟩,⟨(R u91 Z1592 91),(R Z5866 u124 124),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2952 57),Z7120,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z402,Z4184,Z402,Z402⟩,⟨Z1133,Z4914,Z1133,Z1133⟩,⟨Z1822,Z6113,Z1822,Z1822⟩,Z3317⟩,⟨⟨(R Z669 u69 69),Z4356,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5163,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2205 108),Z6463,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3820,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z812,Z4660,Z812,Z812⟩,⟨Z1513,Z5477,Z1513,Z1513⟩,⟨(R u54 Z2766 54),Z6922,(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨Z247,(R (R Z4039 u8 8) u124 124),Z247,Z247⟩,⟨Z1001,(R Z4826 u8 8),Z1001,Z1001⟩,⟨(R u128 Z1636 128),Z5973,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7333,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u10 Z480 10),Z4239,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1186 85),Z5073,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1898 101),Z6238,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3376⟩,⟨⟨(R u46 Z686 46),Z4424,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u27 Z1366 27),Z5188,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u46 Z2345 46),Z6538,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z830,(R Z4728 u124 124),Z830,Z830⟩,⟨Z1537,(R Z5613 u100 100),Z1537,Z1537⟩,⟨(R u55 (R (R Z2832 u39 39) u53 53) 55),Z6973,(R u55 (R (R Z2832 u39 39) u53 53) 55),(R u55 (R (R Z2832 u39 39) u53 53) 55)⟩⟩,⟨⟨(R Z326 u39 39),Z4100,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u116 Z1031 116),(R Z4853 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6029,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z3149 121),Z7425,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4269,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1225 u8 8),Z5095,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6309,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z3434⟩,⟨⟨Z726,Z4480,Z726,Z726⟩,⟨(R u91 Z1391 91),Z5305,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 (R u46 Z2437 46) 47),Z6732,(R u47 (R u46 Z2437 46) 47),(R u47 (R u46 Z2437 46) 47)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3979 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z906,(R Z4761 u8 8),Z906,Z906⟩,⟨(R u27 Z1554 27),(R Z5759 u100 100),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2935 121),Z7070,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z386,Z4145,Z386,Z386⟩,⟨Z1107,(R Z4885 u8 8),Z1107,Z1107⟩,⟨(R Z1759 u100 100),Z6062,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u128 Z3292 128),Z7523,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u108 Z609 108),Z4308,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1243,Z5121,Z1243,Z1243⟩,⟨Z2117,Z6362,Z2117,Z2117⟩,Z3491⟩,⟨⟨Z758,Z4540,Z758,Z758⟩,⟨(R u91 Z1423 91),Z5352,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u54 Z2558 54),Z6781,(R u54 Z2558 54),(R u54 Z2558 54)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z799 u8 8),Z4608,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1501,(R Z5433 u100 100),Z1501,Z1501⟩,⟨(R u116 Z2677 116),Z6885,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z179,(R Z4015 u8 8),Z179,Z179⟩,⟨(R u27 Z954 27),(R Z4797 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1606,(R Z5872 u124 124),Z1606,Z1606⟩,⟨(R u57 Z2956 57),Z7293,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z406,Z4196,Z406,Z406⟩,⟨Z1148,Z4960,Z1148,Z1148⟩,⟨(R Z1840 u44 44),Z6126,(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z3337⟩,⟨⟨Z673,Z4368,Z673,Z673⟩,⟨(R u10 Z1321 10),Z5172,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u108 Z2256 108),Z6498,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3574⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,⟨Z818,Z4672,Z818,Z818⟩,⟨Z1519,(R Z5503 u124 124),Z1519,Z1519⟩,⟨(R u54 (R (R Z2776 u38 38) u53 53) 54),Z6934,(R u54 (R (R Z2776 u38 38) u53 53) 54),(R u54 (R (R Z2776 u38 38) u53 53) 54)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4045 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1013 u52 52),(R Z4831 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1643,Z5984,Z1643,Z1643⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7344,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u10 Z484 10),Z4248,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1202,Z5079,Z1202,Z1202⟩,⟨(R u101 Z1932 101),Z6256,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z3384⟩,⟨⟨(R u46 (R u10 Z690 10) 46),Z4444,(R u46 (R u10 Z690 10) 46),(R u46 (R u10 Z690 10) 46)⟩,⟨(R u91 Z1378 91),Z5195,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 (R (R Z2353 u38 38) u45 45) 46),Z6570,(R u46 (R (R Z2353 u38 38) u45 45) 46),(R u46 (R (R Z2353 u38 38) u45 45) 46)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z866 65),(R Z4740 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1541,Z5657,Z1541,Z1541⟩,⟨(R u55 Z2869 55),Z6984,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨Z343,Z4120,Z343,Z343⟩,⟨(R u116 Z1035 116),(R Z4858 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6038,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u54 (R u46 Z3166 46) 54),Z7436,(R u54 (R u46 Z3166 46) 54),(R u54 (R u46 Z3166 46) 54)⟩⟩,⟨⟨Z560,Z4279,Z560,Z560⟩,⟨Z1229,(R Z5099 u124 124),Z1229,Z1229⟩,⟨(R Z2058 u100 100),Z6313,(R Z2058 u100 100),(R Z2058 u100 100)⟩,Z3445⟩,⟨⟨(R u47 Z731 47),(R Z4501 u124 124),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u27 Z1395 27),Z5316,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z6737,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3985 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z918,(R Z4766 u8 8),Z918,Z918⟩,⟨(R u27 Z1564 27),(R Z5785 u100 100),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2940 121),Z7074,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z390,Z4156,Z390,Z390⟩,⟨(R u54 Z1111 54),(R Z4890 u8 8),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1763,Z6066,Z1763,Z1763⟩,⟨(R u128 Z3299 128),Z7635,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨Z618,Z4320,Z618,Z618⟩,⟨Z1248,Z5129,Z1248,Z1248⟩,⟨(R u46 (R u10 Z2135 10) 46),Z6368,(R u46 (R u10 Z2135 10) 46),(R u46 (R u10 Z2135 10) 46)⟩,Z3508⟩,⟨⟨(R Z772 u111 111),Z4552,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1446 u124 124),Z5362,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u116 Z2570 116),Z6785,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z804,Z4624,Z804,Z804⟩,⟨Z1505,Z5441,Z1505,Z1505⟩,⟨(R (R u116 Z2695 116) u124 124),Z6890,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4021 u8 8),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u91 Z977 91),(R Z4804 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1623,Z5955,Z1623,Z1623⟩,⟨(R u121 Z2980 121),Z7298,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4212,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u55 Z1167 55),Z5059,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R (R (R (R u37 Z1888 37) u38 38) u39 39) u45 45) u53 53),Z6134,(R (R (R (R (R u37 Z1888 37) u38 38) u39 39) u45 45) u53 53),(R (R (R (R (R u37 Z1888 37) u38 38) u39 39) u45 45) u53 53)⟩,Z3352⟩,⟨⟨(R u10 Z677 10),(R Z4384 u100 100),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1348,Z5176,Z1348,Z1348⟩,⟨(R (R u108 Z2272 108) u124 124),Z6502,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z822,Z4692,Z822,Z822⟩,⟨Z1527,Z5515,Z1527,Z1527⟩,⟨(R u55 Z2811 55),Z6938,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨(R Z295 u69 69),Z4064,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1021,(R Z4836 u8 8),Z1021,Z1021⟩,⟨(R u128 Z1647 128),Z5991,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u57 Z3118 57),Z7362,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4256,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1208,(R Z5085 u124 124),Z1208,Z1208⟩,⟨(R u101 Z1988 101),Z6264,(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z3390⟩,⟨⟨Z705,Z4456,Z705,Z705⟩,⟨(R u91 Z1382 91),Z5218,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u47 Z2389 47),Z6715,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3934 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z885,(R Z4749 u8 8),Z885,Z885⟩,⟨Z1545,Z5689,Z1545,Z1545⟩,⟨(R u116 Z2904 116),Z7053,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R Z350 u69 69),Z4128,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1079 85),(R (R Z4864 u8 8) u100 100),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1712,Z6043,Z1712,Z1712⟩,⟨(R u128 Z3188 128),Z7501,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R u10 Z576 10),Z4288,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1233,Z5107,Z1233,Z1233⟩,⟨(R Z2062 u100 100),Z6317,(R Z2062 u100 100),(R Z2062 u100 100)⟩,Z3469⟩,⟨⟨(R u47 Z737 47),(R Z4516 u100 100),(R u47 Z737 47),(R u47 Z737 47)⟩,⟨(R u27 Z1399 27),Z5331,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u57 Z2490 57),Z6764,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3668⟩⟩,⟨⟨⟨Z151,(R Z3992 u8 8),Z151,Z151⟩,⟨Z927,(R Z4776 u8 8),Z927,Z927⟩,⟨(R u27 Z1571 27),Z5812,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2944 121),Z7086,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z394,Z4165,Z394,Z394⟩,⟨(R u54 Z1115 54),(R Z4896 u8 8),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R Z1788 u39 39),Z6070,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u128 Z3306 128),Z7688,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R Z643 u45 45),(R Z4332 u100 100),(R Z643 u45 45),(R Z643 u45 45)⟩,⟨Z1252,Z5136,Z1252,Z1252⟩,⟨(R u108 Z2157 108),Z6372,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3536⟩,⟨⟨(R Z776 u111 111),(R Z4563 u100 100),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1470,(R Z5378 u100 100),Z1470,Z1470⟩,⟨(R u116 Z2582 116),Z6797,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3755,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z783,(R Z4576 u100 100),Z783,Z783⟩,⟨(R u85 Z1481 85),(R Z5400 u124 124),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u55 Z2606 55),Z6821,(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨Z165,(R Z4004 u8 8),Z165,Z165⟩,⟨Z933,(R Z4785 u8 8),Z933,Z933⟩,⟨(R u91 Z1586 91),(R Z5847 u124 124),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2949 57),Z7110,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z399,(R Z4180 u124 124),Z399,Z399⟩,⟨(R u85 Z1127 85),Z4905,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1815 u100 100),Z6110,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u128 Z3314 128)⟩,⟨⟨(R Z665 u69 69),Z4348,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5153 u100 100),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u47 Z2188 47),Z6460,(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z809,Z4656,Z809,Z809⟩,⟨Z1510,(R Z5469 u100 100),Z1510,Z1510⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6918,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4033 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z989,(R Z4811 u8 8),Z989,Z989⟩,⟨(R Z1632 u64 64),Z5970,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7311,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z472 10),Z4228,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u85 Z1177 85),Z5069,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1894 101),Z6140,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z3372⟩,⟨⟨(R u10 Z683 10),Z4408,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1357 u74 74),Z5182,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2322 101),Z6535,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3602⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3860,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z827,(R Z4712 u124 124),Z827,Z827⟩,⟨Z1534,Z5596,Z1534,Z1534⟩,⟨(R u55 (R (R Z2829 u39 39) u53 53) 55),Z6951,(R u55 (R (R Z2829 u39 39) u53 53) 55),(R u55 (R (R Z2829 u39 39) u53 53) 55)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4084 u100 100),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u116 Z1028 116),(R (R Z4846 u8 8) u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u128 Z1652 128),Z5998,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u121 Z3142 121),Z7403,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4265,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1219,Z5091,Z1219,Z1219⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z6304,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,Z3418⟩,⟨⟨(R (R Z722 u74 74) u110 110),Z4468,(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨(R u91 Z1388 91),Z5281,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 (R (R Z2406 u39 39) u45 45) 47),Z6721,(R u47 (R (R Z2406 u39 39) u45 45) 47),(R u47 (R (R Z2406 u39 39) u45 45) 47)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3975 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z901,(R Z4757 u8 8),Z901,Z901⟩,⟨Z1550,(R Z5710 u100 100),Z1550,Z1550⟩,⟨(R u121 Z2932 121),Z7059,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z383,Z4140,Z383,Z383⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4879 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z1735 u38 38),Z6056,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u55 (R u47 Z3231 47) 55),Z7513,(R u55 (R u47 Z3231 47) 55),(R u55 (R u47 Z3231 47) 55)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4301 u124 124),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1239,Z5116,Z1239,Z1239⟩,⟨(R u121 Z2096 121),Z6356,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3475⟩,⟨⟨Z752,Z4532,Z752,Z752⟩,⟨(R u27 Z1404 27),(R Z5349 u124 124),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2541,Z6770,Z2541,Z2541⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3775,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z793,(R Z4588 u100 100),Z793,Z793⟩,⟨(R u85 Z1493 85),Z5417,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u116 Z2630 116),Z6839,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z173,(R (R Z4011 u8 8) u100 100),Z173,Z173⟩,⟨(R u27 Z938 27),(R (R Z4789 u8 8) u100 100),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1596 91),Z5868,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2953 57),Z7128,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z403,Z4187,Z403,Z403⟩,⟨Z1135,Z4917,Z1135,Z1135⟩,⟨Z1825,Z6114,Z1825,Z1825⟩,Z3319⟩,⟨⟨(R Z670 u69 69),(R Z4360 u124 124),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5164,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2222 u111 111),Z6464,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3822,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z814,(R Z4661 u124 124),Z814,Z814⟩,⟨Z1515,(R Z5478 u124 124),Z1515,Z1515⟩,⟨(R u54 Z2768 54),Z6923,(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4040 u8 8) u124 124),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1006,(R Z4827 u8 8),Z1006,Z1006⟩,⟨Z1640,Z5974,Z1640,Z1640⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7334,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z481 10),Z4240,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1188 85),Z5075,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1899 101),Z6246,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3378⟩,⟨⟨(R u46 Z687 46),Z4428,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u27 Z1371 27),Z5189,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u46 Z2348 46),Z6539,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z852 u21 21),(R Z4733 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1538,Z5618,Z1538,Z1538⟩,⟨Z2859,Z6974,Z2859,Z2859⟩⟩,⟨⟨Z331,Z4108,Z331,Z331⟩,⟨Z1032,(R Z4854 u8 8),Z1032,Z1032⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6030,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z3150 121),Z7426,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4271,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1226 u8 8),Z5096,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2052,Z6310,Z2052,Z2052⟩,Z3437⟩,⟨⟨Z727,Z4488,Z727,Z727⟩,⟨(R u91 Z1392 91),Z5308,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 (R u46 Z2439 46) 47),Z6733,(R u47 (R u46 Z2439 46) 47),(R u47 (R u46 Z2439 46) 47)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3980 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z908,(R Z4762 u8 8),Z908,Z908⟩,⟨(R u27 Z1558 27),(R Z5770 u100 100),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2936 121),Z7071,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z387,Z4147,Z387,Z387⟩,⟨(R u54 Z1108 54),(R (R Z4886 u8 8) u124 124),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R Z1760 u100 100),Z6063,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u128 Z3293 128),Z7531,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u108 Z610 108),Z4312,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1244,Z5123,Z1244,Z1244⟩,⟨(R u46 Z2122 46),Z6363,(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3493⟩,⟨⟨Z761,(R Z4543 u124 124),Z761,Z761⟩,⟨(R u91 Z1425 91),Z5356,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u54 Z2559 54),Z6782,(R u54 Z2559 54),(R u54 Z2559 54)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z801 u8 8),(R Z4612 u124 124),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1502,Z5437,Z1502,Z1502⟩,⟨(R u116 Z2680 116),Z6886,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z181,(R Z4016 u8 8),Z181,Z181⟩,⟨(R u91 Z967 91),(R Z4800 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1614,Z5907,Z1614,Z1614⟩,⟨(R u121 Z2977 121),Z7295,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4200,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u55 Z1155 55),(R Z4981 u100 100),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6129,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3339⟩,⟨⟨Z674,Z4372,Z674,Z674⟩,⟨(R u10 Z1324 10),Z5173,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2262 108),Z6499,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z819,Z4680,Z819,Z819⟩,⟨Z1524,Z5504,Z1524,Z1524⟩,⟨(R u54 (R (R Z2777 u38 38) u53 53) 54),Z6935,(R u54 (R (R Z2777 u38 38) u53 53) 54),(R u54 (R (R Z2777 u38 38) u53 53) 54)⟩⟩,⟨⟨Z287,(R Z4048 u8 8),Z287,Z287⟩,⟨(R Z1014 u52 52),(R Z4832 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1644,Z5986,Z1644,Z1644⟩,⟨Z3105,Z7345,Z3105,Z3105⟩⟩,⟨⟨(R u10 Z485 10),Z4252,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1203,Z5081,Z1203,Z1203⟩,⟨(R u101 Z1935 101),Z6261,(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z3385⟩,⟨⟨(R u46 Z691 46),Z4448,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1379 91),Z5197,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R (R Z2354 u38 38) u45 45) 46),Z6571,(R u46 (R (R Z2354 u38 38) u45 45) 46),(R u46 (R (R Z2354 u38 38) u45 45) 46)⟩,Z3620⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3881,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4744 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1542,(R Z5668 u100 100),Z1542,Z1542⟩,⟨(R u54 Z2875 54),Z6992,(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨(R Z347 u69 69),Z4123,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1036,(R (R Z4859 u8 8) u100 100),Z1036,Z1036⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6040,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u54 Z3167 54),Z7444,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z565,Z4280,Z565,Z565⟩,⟨Z1230,Z5100,Z1230,Z1230⟩,⟨(R Z2059 u100 100),Z6314,(R Z2059 u100 100),(R Z2059 u100 100)⟩,Z3446⟩,⟨⟨(R u47 Z733 47),(R Z4504 u124 124),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u27 Z1396 27),Z5318,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2479 108),Z6738,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3987 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z920,(R Z4767 u8 8),Z920,Z920⟩,⟨(R u27 Z1565 27),Z5803,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2941 121),Z7083,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z391,Z4160,Z391,Z391⟩,⟨Z1112,(R (R Z4891 u8 8) u124 124),Z1112,Z1112⟩,⟨Z1765,Z6067,Z1765,Z1765⟩,⟨(R u128 Z3300 128),Z7643,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z621,Z4324,Z621,Z621⟩,⟨Z1249,Z5131,Z1249,Z1249⟩,⟨(R u46 (R u10 Z2136 10) 46),Z6369,(R u46 (R u10 Z2136 10) 46),(R u46 (R u10 Z2136 10) 46)⟩,Z3509⟩,⟨⟨(R Z773 u111 111),(R Z4556 u100 100),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1447,Z5366,Z1447,Z1447⟩,⟨(R u116 Z2571 116),Z6794,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z805,Z4628,Z805,Z805⟩,⟨Z1506,Z5443,Z1506,Z1506⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6891,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4023 u8 8),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u91 Z979 91),(R Z4806 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1628 u64 64),Z5956,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u121 Z2981 121),Z7299,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4216 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u55 Z1168 55),Z5064,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1889 101),Z6136,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z3353⟩,⟨⟨(R u46 (R u10 Z678 10) 46),Z4388,(R u46 (R u10 Z678 10) 46),(R u46 (R u10 Z678 10) 46)⟩,⟨Z1351,Z5177,Z1351,Z1351⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),Z6503,(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3841,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z823,(R Z4700 u124 124),Z823,Z823⟩,⟨Z1528,(R Z5518 u124 124),Z1528,Z1528⟩,⟨(R u55 Z2813 55),Z6947,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨(R Z296 u69 69),Z4072,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u116 Z1022 116),(R Z4838 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u128 Z1648 128),Z5994,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u121 Z3132 121),Z7399,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4260,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1210,Z5086,Z1210,Z1210⟩,⟨(R u101 Z1997 101),Z6293,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3412⟩,⟨⟨Z711,(R Z4460 u124 124),Z711,Z711⟩,⟨(R u91 Z1383 91),Z5233,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u47 Z2392 47),Z6716,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3946,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z888,(R Z4751 u8 8),Z888,Z888⟩,⟨Z1546,Z5694,Z1546,Z1546⟩,⟨(R u128 Z2905 128),Z7054,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z352 u69 69),Z4129,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4866 u8 8) u100 100),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1726,Z6044,Z1726,Z1726⟩,⟨(R u128 Z3197 128),Z7502,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u10 Z577 10),Z4292,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1234,Z5108,Z1234,Z1234⟩,⟨(R Z2063 u100 100),Z6318,(R Z2063 u100 100),(R Z2063 u100 100)⟩,Z3470⟩,⟨⟨(R u47 Z739 47),Z4520,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u27 Z1400 27),Z5338,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u57 Z2503 57),Z6765,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3670⟩⟩,⟨⟨⟨Z161,(R Z3995 u8 8),Z161,Z161⟩,⟨Z929,(R Z4777 u8 8),Z929,Z929⟩,⟨(R u27 Z1572 27),Z5813,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2945 121),Z7087,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z395,Z4168,Z395,Z395⟩,⟨(R u85 Z1122 85),(R (R Z4898 u8 8) u124 124),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1791 u39 39),Z6071,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u128 Z3310 128),Z7689,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z647,Z4336,Z647,Z647⟩,⟨Z1253,Z5142,Z1253,Z1253⟩,⟨(R (R Z2168 u74 74) u110 110),Z6450,(R (R Z2168 u74 74) u110 110),(R (R Z2168 u74 74) u110 110)⟩,Z3545⟩,⟨⟨Z777,(R Z4564 u100 100),Z777,Z777⟩,⟨(R Z1472 u21 21),Z5383,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u116 Z2583 116),Z6798,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43905 ok43905)
