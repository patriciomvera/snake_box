import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s29244 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134992877333479452) (lf 57349) (lf 57349)) (node (lf 7315365933) (lf 806229004821676040) (lf 7315365933) (lf 7315365933)) (node (lf 1810637) (lf 846753701128798220) (lf 1810637) (lf 1810637)) (lf 16980599003)) (node (node (lf 1216014783430770703) (lf 1135012668542779456) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8855301943827497320616) (lf 129754385448974) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967087323) (lf 1062970465587003406) (lf 14967087323) (lf 14967087323)) (lf 14167680482238421467232)) (node (node (lf 6241361947) (lf 1035920282936459304) (lf 6241361947) (lf 6241361947)) (node (lf 138001394393243) (lf 122053777408080) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876069) (lf 9445624768634053771300) (lf 1876069) (lf 1876069)) (lf 3440943)) (node (node (lf 88255274414891845003001860) (lf 7084306414808068325404) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9371810785588751483038) (lf 7305757404690416893960) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 110621361574202983892762670) (lf 8781650087062056714310) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3178861))) (node (node (node (lf 1335443) (lf 783718703467708456) (lf 1335443) (lf 1335443)) (node (lf 130304812916909) (lf 999897532694511624) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449731087) (lf 1152998479011381260) (lf 7449731087) (lf 7449731087)) (lf 141304224768189)) (node (node (lf 14161240211) (lf 1135024763170685014) (lf 14161240211) (lf 14161240211)) (node (lf 11363716797751741530148) (lf 1112518860668239898) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12839492374438441861148) (lf 7305703371390492999706) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9482770506747171569856)) (node (node (lf 14832607389) (lf 1026916382216585262) (lf 14832607389) (lf 14832607389)) (node (lf 35738221977629) (lf 5682227753418909384712) (lf 35738221977629) (lf 35738221977629)) (node (lf 1108016365720846534) (lf 891809488611885104) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3522875)) (node (node (lf 6912598055) (lf 9298167905236374257692) (lf 6912598055) (lf 6912598055)) (node (lf 1153027620231151800) (lf 1071931485487497224) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 958547) (lf 9445732885811436437596) (lf 958547) (lf 958547)) (lf 3187075))) (node (node (node (lf 13355901063) (lf 131952939196460) (lf 13355901063) (lf 13355901063)) (node (lf 34637904994319) (lf 846775145632071692) (lf 34637904994319) (lf 34637904994319)) (node (lf 186924762103893) (lf 891802890870751246) (lf 186924762103893) (lf 186924762103893)) (lf 9445872513899808129212)) (node (node (lf 14429708439) (lf 1144050654123114616) (lf 14429708439) (lf 14429708439)) (node (lf 1564823) (lf 891811144321777712) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424395685918) (lf 8707755000186771390490) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195149)) (node (node (lf 122056462254230) (lf 1008911879311720512) (lf 122056462254230) (lf 122056462254230)) (node (lf 106115557138605) (lf 74772159512584) (lf 106115557138605) (lf 106115557138605)) (node (lf 7449976939) (lf 9445732861622180626480) (lf 7449976939) (lf 7449976939)) (lf 3260747)) (node (node (lf 31338833158153) (lf 131952670310440) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821735768159698950) (lf 999876089398542348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8389566549) (lf 85771571191836))) (node (node (node (lf 1155211) (lf 1135006071473012788) (lf 1155211) (lf 1155211)) (node (lf 1369129474381414440) (lf 1071955127001006092) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711868569) (lf 990895278289027086) (lf 16711868569) (lf 16711868569)) (lf 9445881521099734106334)) (node (node (lf 50031738724379) (lf 810734804009386014) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 103366106153020) (lf 12953526453) (lf 12953526453)) (node (lf 6510338129) (lf 8191147092427720228900) (lf 6510338129) (lf 6510338129)) (lf 3293467)) (node (node (lf 1297089473536049180) (lf 1117015862554853472) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 8523358271) (lf 6936714436824497684488) (lf 8523358271) (lf 8523358271)) (node (lf 13429788191944845590572) (lf 9445723861019995635772) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3539287)) (node (node (lf 7181033517) (lf 7084387489496965791790) (lf 7181033517) (lf 7181033517)) (node (lf 745551) (lf 7305649320498383061004) (lf 745551) (lf 745551)) (lf 2023639) (lf 16107307075)))) (node (node (node (node (lf 155655) (lf 783713205909569566) (lf 155655) (lf 155655)) (node (lf 59926672416805) (lf 806241099449761800) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832738445) (lf 8781496932788888633356) (lf 14832738445) (lf 14832738445)) (lf 9372081034554964132026)) (node (node (lf 9731932296) (lf 1035937874786959432) (lf 9731932296) (lf 9731932296)) (node (lf 434227) (lf 806234503587856410) (lf 434227) (lf 434227)) (node (lf 14967070931) (lf 1071978764487606286) (lf 14967070931) (lf 14967070931)) (lf 141304359002337)) (node (node (lf 4093878285) (lf 783720902826508332) (lf 4093878285) (lf 4093878285)) (node (lf 1126003273486450842) (lf 129750358917200) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15369789605) (lf 1071946878650286116) (lf 15369789605) (lf 15369789605)) (lf 3309873)) (node (node (lf 125906229436579) (lf 9297915703657241051164) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567473) (lf 8707709954294892953608) (lf 70922862567473) (lf 70922862567473)) (node (lf 8855513644349823500462) (lf 999920069864292432) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342701))) (node (node (node (lf 2483134469) (lf 900812293779554344) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 1153019920025387016) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513262256791076936) (lf 9445723834631716569100) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 141304224719085)) (node (node (lf 12080840850) (lf 131956428857440) (lf 12080840850) (lf 12080840850)) (node (lf 134702859460773) (lf 846775147242684452) (lf 134702859460773) (lf 134702859460773)) (node (lf 1008927827197264028) (lf 8707655920994969059354) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3318163)) (node (node (lf 2080595991) (lf 1135002773273673774) (lf 2080595991) (lf 2080595991)) (node (lf 95509714830349899919687724) (lf 7305541231908302716936) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8121016421) (lf 8781541988576371720240) (lf 8121016421) (lf 8121016421)) (lf 3350935)) (node (node (lf 15503532199) (lf 6862963501421172195358) (lf 15503532199) (lf 15503532199)) (node (lf 581699) (lf 8781641045777941495816) (lf 581699) (lf 581699)) (lf 2056439) (lf 3416479))) (node (node (node (lf 9740061028098481635332) (lf 864786795295408174) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449468943) (lf 891789700019830796) (lf 7449468943) (lf 7449468943)) (node (lf 12618104419007622332438) (lf 1062939679260966926) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 70927023726687)) (node (node (lf 1677910025) (lf 711654512695427100) (lf 1677910025) (lf 1677910025)) (node (lf 2023575) (lf 135801497845808) (lf 2023575) (lf 2023575)) (node (lf 140202699579551) (lf 1062934181703188506) (lf 140202699579551) (lf 140202699579551)) (lf 3326221)) (node (node (lf 999903581552459926) (lf 1144019868133081152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472877) (lf 1071931485486956552) (lf 139101174472877) (lf 139101174472877)) (node (lf 876643) (lf 8117459208518689669180) (lf 876643) (lf 876643)) (lf 3211601)) (node (node (lf 92919941079177) (lf 1135039058768003112) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035941177416278150) (lf 6051225687487578062860) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16712114405) (lf 94567664803884))) (node (node (node (lf 147337511018500) (lf 1035930178205564986) (lf 147337511018500) (lf 147337511018500)) (node (lf 132503030849705) (lf 98416625664014) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711753881) (lf 108857020432398) (lf 16711753881) (lf 16711753881)) (lf 9408965512754617893054)) (node (node (lf 10404369013426366930962) (lf 86871082958878) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953526441) (lf 999902483382517820) (lf 12953526441) (lf 12953526441)) (node (lf 8657838173) (lf 7305757420083579682852) (lf 8657838173) (lf 8657838173)) (lf 3277089)) (node (node (lf 303139) (lf 136355549151352) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 8191093033839028895752) (lf 4228243487) (lf 4228243487)) (node (lf 132507057823917) (lf 9445795918614033694780) (lf 132507057823917) (lf 132507057823917)) (lf 3277149)) (node (node (lf 1342130966965370924) (lf 8265006138411358617658) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 876635) (lf 8707601870102859120652) (lf 876635) (lf 876635)) (lf 13872528070710259515448) (lf 756688309610414104)))) (node (node (node (node (lf 548883) (lf 963857191004717086) (lf 548883) (lf 548883)) (node (lf 33538124849165) (lf 846751504722788360) (lf 33538124849165) (lf 33538124849165)) (node (lf 6376005711) (lf 8191246158425383026700) (lf 6376005711) (lf 6376005711)) (lf 70926889492573)) (node (node (lf 96766755176584) (lf 126453166162004) (lf 96766755176584) (lf 96766755176584)) (node (lf 1482931) (lf 846775146571595802) (lf 1482931) (lf 1482931)) (node (lf 16846119067) (lf 6936714446720102334490) (lf 16846119067) (lf 16846119067)) (lf 141304358904001)) (node (node (lf 10537361549) (lf 900814493138354220) (lf 10537361549) (lf 10537361549)) (node (lf 35738222026797) (lf 140749501890640) (lf 35738222026797) (lf 35738222026797)) (node (lf 1099008066820260004) (lf 8781641061171104284708) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424565)) (node (node (lf 125906229502117) (lf 7084333436405832597532) (lf 125906229502117) (lf 125906229502117)) (node (lf 8657575985) (lf 8117459179931387346952) (lf 8657575985) (lf 8657575985)) (node (lf 141303419363565) (lf 1062971565098647632) (lf 141303419363565) (lf 141303419363565)) (lf 3309935))) (node (node (node (lf 2617319431) (lf 1026913083346157608) (lf 2617319431) (lf 2617319431)) (node (lf 1062946280693858444) (lf 135799081385996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 184724396580936) (lf 9445795892225754628108) (lf 184724396580936) (lf 184724396580936)) (lf 141304224653501)) (node (node (lf 2080579607) (lf 1035953267949748324) (lf 2080579607) (lf 2080579607)) (node (lf 1564857) (lf 135800692539428) (lf 1564857) (lf 1564857)) (node (lf 1135030266232406172) (lf 8117414153830718210074) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3383707)) (node (node (lf 2080563215) (lf 900818891184865332) (lf 2080563215) (lf 2080563215)) (node (lf 106115557187765) (lf 8707493781512778776584) (lf 106115557187765) (lf 106115557187765)) (node (lf 8121016361) (lf 1062946276331094064) (lf 8121016361) (lf 8121016361)) (lf 3547567)) (node (node (lf 15503581351) (lf 6862963506918730334248) (lf 15503581351) (lf 15503581351)) (node (lf 15302492360) (lf 9445795890026731372552) (lf 15302492360) (lf 15302492360)) (lf 1859763) (lf 3383707))) (node (node (node (lf 9740205152083657170948) (lf 1116988374428614702) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 104465417232550) (lf 135799081926668) (lf 104465417232550) (lf 104465417232550)) (node (lf 14967038151) (lf 96762392346638) (lf 14967038151) (lf 14967038151)) (lf 115457138711701987074490430)) (node (node (lf 1253527) (lf 864776900026302492) (lf 1253527) (lf 1253527)) (node (lf 3825639449) (lf 1062946277069520944) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161129118) (lf 8707854079378573721626) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260687)) (node (node (lf 4362330137) (lf 1117002668415320136) (lf 4362330137) (lf 4362330137)) (node (lf 139100905971869) (lf 6936669400828223897608) (lf 139100905971869) (lf 139100905971869)) (node (lf 16846266603) (lf 9445624781828193304636) (lf 16846266603) (lf 16846266603)) (lf 3342673)) (node (node (lf 101716705222793) (lf 8264979109117012951084) (lf 101716705222793) (lf 101716705222793)) (node (lf 5436416071) (lf 693631313797922828) (lf 5436416071) (lf 5436416071)) (lf 16443547829) (lf 102264246198330))) (node (node (node (lf 774704907479523466) (lf 1144016569262653498) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 106114751766673) (lf 103366105989134) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354475868312) (lf 1071965570347876366) (lf 136354475868312) (lf 136354475868312)) (lf 70927023841345)) (node (node (lf 6862900449933387776138) (lf 774711504548495400) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622825) (lf 135802974240838) (lf 16711622825) (lf 16711622825)) (node (lf 17248821471) (lf 8707709969688055742500) (lf 17248821471) (lf 17248821471)) (lf 3227941)) (node (node (lf 1351717) (lf 9298023787849274884120) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 6936768480020026228744) (lf 12953575583) (lf 12953575583)) (node (lf 8855504637150434525356) (lf 1062958370958999622) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3211615)) (node (node (lf 3288703013) (lf 1080990367828721736) (lf 3288703013) (lf 3288703013)) (node (lf 1925325) (lf 7305703363693911605260) (lf 1925325) (lf 1925325)) (lf 8523849851) (lf 1035911486507892760)))) (node (node (node (node (lf 1204359) (lf 1116979578335592478) (lf 1204359) (lf 1204359)) (node (lf 103915728511141) (lf 98415418146824) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 990868890010124300) (lf 7449731143) (lf 7449731143)) (lf 68726792364093)) (node (node (lf 1237139) (lf 1026938372113596502) (lf 1237139) (lf 1237139)) (node (lf 1482805) (lf 990890334647713818) (lf 1482805) (lf 1482805)) (node (lf 68725718605909) (lf 8191093043734633545754) (lf 68725718605909) (lf 68725718605909)) (lf 141304224555201)) (node (node (lf 121506572230797) (lf 810743600102408238) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504349) (lf 1153042462899437660) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449927751) (lf 8191201142220318539824) (lf 7449927751) (lf 7449927751)) (lf 3408183)) (node (node (lf 1026919682631049378) (lf 8264979100320919928860) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197728433) (lf 9445624753240890982408) (lf 141300197728433) (lf 141300197728433)) (node (lf 140753663541484) (lf 1153051255569743952) (lf 140753663541484) (lf 140753663541484)) (lf 3252619))) (node (node (node (lf 4764852231) (lf 1134999474403246120) (lf 4764852231) (lf 4764852231)) (node (lf 4228259887) (lf 806234502648332300) (lf 4228259887) (lf 4228259887)) (node (lf 119861130453138) (lf 891797393312530446) (lf 119861130453138) (lf 119861130453138)) (lf 139104127525053)) (node (node (lf 10671562903) (lf 136355549110392) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 1062947929356861476) (lf 1564851) (lf 1564851)) (node (lf 69825364451415) (lf 9445579727140221845530) (lf 69825364451415) (lf 69825364451415)) (lf 3260681)) (node (node (lf 52231030431771) (lf 864793392700719162) (lf 52231030431771) (lf 52231030431771)) (node (lf 103916399665325) (lf 738665108095483912) (lf 103916399665325) (lf 103916399665325)) (node (lf 8120770601) (lf 8707854091473201627184) (lf 8120770601) (lf 8120770601)) (lf 3293511)) (node (node (lf 3288670247) (lf 7084387486198430908456) (lf 3288670247) (lf 3288670247)) (node (lf 56630687899719) (lf 846753699786244108) (lf 56630687899719) (lf 56630687899719)) (lf 8389599349) (lf 3211649))) (node (node (node (lf 900803498022609030) (lf 1008905281906409524) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1450033) (lf 1112510063635562508) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 1071953475719790606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304358756543)) (node (node (lf 12416393353) (lf 1144000076923781148) (lf 12416393353) (lf 12416393353)) (node (lf 8120705081) (lf 1153018270221000752) (lf 8120705081) (lf 8120705081)) (node (lf 53332690051153) (lf 6936768495413189017636) (lf 53332690051153) (lf 53332690051153)) (lf 3408153)) (node (node (lf 6509797401) (lf 131955757809750) (lf 6509797401) (lf 6509797401)) (node (lf 9298023808194401697948) (lf 8191047997842755108872) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 68726792478765) (lf 1071960072789819452) (lf 68726792478765) (lf 68726792478765)) (lf 3539285)) (node (node (lf 828755251310133384) (lf 9150449846254446313516) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1646791) (lf 8781343810401557757964) (lf 1646791) (lf 1646791)) (lf 974935) (lf 9664815188))) (node (node (node (lf 25840603750407) (lf 1026926277485690944) (lf 25840603750407) (lf 25840603750407)) (node (lf 132504104607913) (lf 16576544782) (lf 132504104607913) (lf 132504104607913)) (node (lf 8255152219) (lf 129749620490254) (lf 8255152219) (lf 8255152219)) (lf 70926889590881)) (node (node (lf 8043618172539877081226) (lf 900812294115098664) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341787) (lf 1112519963132674118) (lf 4228341787) (lf 4228341787)) (node (lf 106993846205060452603936802) (lf 8117459195324550135844) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3195179)) (node (node (lf 55528894341157) (lf 8264852999531353325596) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 8191147077034557440008) (lf 17114325179) (lf 17114325179)) (node (lf 69826438324271) (lf 8707854103567829532742) (lf 69826438324271) (lf 69826438324271)) (lf 3514795)) (node (node (lf 4094009381) (lf 806221308240166920) (lf 4094009381) (lf 4094009381)) (node (lf 1925339) (lf 8707655913298387664908) (lf 1925339) (lf 1925339)) (lf 8523833435) (lf 1143997877564981272))))) (node (node (node (node (node (lf 155653) (lf 1144000076588236828) (lf 155653) (lf 155653)) (node (lf 7315234829) (lf 1112473779482869768) (lf 7315234829) (lf 7315234829)) (node (lf 1941709) (lf 8117414146134136815628) (lf 1941709) (lf 1941709)) (lf 16980598971)) (node (node (lf 9961593105864873598982) (lf 1144019867797536832) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8855234388183685070992) (lf 129750358917134) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832853203) (lf 1071977664975962126) (lf 14832853203) (lf 14832853203)) (lf 14167680482238421270592)) (node (node (lf 33537051025421) (lf 131952670801960) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001528610971) (lf 135804584968272) (lf 138001528610971) (lf 138001528610971)) (node (lf 7852630117) (lf 990882084149657636) (lf 7852630117) (lf 7852630117)) (lf 3178801)) (node (node (lf 88255274414894044026257412) (lf 7379454319987958022172) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 846751502105542664) (lf 1581121) (lf 1581121)) (node (lf 140203907735783) (lf 9445732873716808532038) (lf 140203907735783) (lf 140203907735783)) (lf 3195245))) (node (node (node (lf 89070240874630) (lf 810740301231980584) (lf 89070240874630) (lf 89070240874630)) (node (lf 130304007577741) (lf 1062924286098300936) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 8191345237617185357836) (lf 14966972615) (lf 14966972615)) (lf 139105067180253)) (node (node (lf 12147990681) (lf 1144031962425442390) (lf 12147990681) (lf 12147990681)) (node (lf 11363716799950764785700) (lf 1071955127940530202) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12839492372788973043740) (lf 792718202181648410) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9482770506746634698944)) (node (node (lf 121508719730829) (lf 1035923581471342638) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311925) (lf 6051162634893771505672) (lf 68723839311925) (lf 68723839311925)) (node (lf 1108016365720846502) (lf 8117459201921619902512) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178813)) (node (node (lf 11342766243) (lf 1135039057962696732) (lf 11342766243) (lf 11342766243)) (node (lf 1153027620231151792) (lf 1152996279988125704) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 111830139851395718072385586) (lf 8781713149551467921500) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3219847))) (node (node (node (lf 13356032135) (lf 1116987274916986924) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 1112492471449255948) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 90165322481678) (lf 1761367) (lf 1761367)) (lf 9335178535360133824700)) (node (node (lf 14429642887) (lf 1144052853146370172) (lf 14429642887) (lf 14429642887)) (node (lf 2023615) (lf 891809491229130800) (lf 2023615) (lf 2023615)) (node (lf 140202833862871) (lf 8781541976481743814682) (lf 140202833862871) (lf 140202833862871)) (lf 3244301)) (node (node (lf 999903581552459926) (lf 131954281414720) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557138589) (lf 990866690986328072) (lf 106115557138589) (lf 106115557138589)) (node (lf 8255283307) (lf 9445795912016963928112) (lf 8255283307) (lf 8255283307)) (lf 3293515)) (node (node (lf 2751766537) (lf 1080981569588084776) (lf 2751766537) (lf 2751766537)) (node (lf 127008023060679) (lf 1062926485121253388) (lf 127008023060679) (lf 127008023060679)) (lf 8389566517) (lf 86871083409438))) (node (node (node (lf 1269899) (lf 1144013270727770164) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 1071933685114978316) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950537) (lf 999902477677985806) (lf 16711950537) (lf 16711950537)) (lf 9445881521099734106302)) (node (node (lf 10404224882845128286226) (lf 837756401773658142) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416622761) (lf 103362079621180) (lf 12416622761) (lf 12416622761)) (node (lf 8657838175) (lf 8707655926492527198244) (lf 8657838175) (lf 8657838175)) (lf 3326235)) (node (node (lf 1297089473536049176) (lf 1135030261064368224) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4228341807) (lf 7305649318299359805448) (lf 4228341807) (lf 4228341807)) (node (lf 1639378441399468076) (lf 8707863105269526151228) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3391835)) (node (node (lf 7181131821) (lf 8264979113515059462196) (lf 7181131821) (lf 7181131821)) (node (lf 876623) (lf 738667310071709708) (lf 876623) (lf 876623)) (lf 2039929) (lf 136349106659448)))) (node (node (node (node (lf 286727) (lf 837756401438113822) (lf 286727) (lf 286727)) (node (lf 33538393350157) (lf 1112485874110955528) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906480269) (lf 9445579719443640451084) (lf 15906480269) (lf 15906480269)) (lf 2072701)) (node (node (lf 96766755176584) (lf 131954818244680) (lf 96766755176584) (lf 96766755176584)) (node (lf 483379) (lf 1112479278249050138) (lf 483379) (lf 483379)) (node (lf 16846151899) (lf 1071986461069115406) (lf 16846151899) (lf 16846151899)) (lf 141304359002305)) (node (node (lf 6241361933) (lf 810742500590780460) (lf 6241361933) (lf 6241361933)) (node (lf 1126004372998078618) (lf 135805524607056) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443613413) (lf 1153011673150914596) (lf 16443613413) (lf 16443613413)) (lf 3326257)) (node (node (lf 99517413531813) (lf 6420241642551826022428) (lf 99517413531813) (lf 99517413531813)) (node (lf 8657575997) (lf 8781496930589865377800) (lf 8657575997) (lf 8657575997)) (node (lf 9372026984762365821102) (lf 1062970465587003472) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3162479))) (node (node (node (lf 1105927) (lf 92368305553448) (lf 1105927) (lf 1105927)) (node (lf 130304812884109) (lf 76969236611084) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513262256791076936) (lf 8707863078881247084556) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 141304224719069)) (node (node (lf 12080873618) (lf 1117015862219309152) (lf 12080873618) (lf 12080873618)) (node (lf 9002857885867424759972) (lf 1112492473059868708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1135030266232520860) (lf 9445525683944693301274) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3416479)) (node (node (lf 2080595983) (lf 1144009972528431150) (lf 2080595983) (lf 2080595983)) (node (lf 95509714830349899919687708) (lf 630578719991365640) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 6913040457) (lf 9445624775231123537968) (lf 6913040457) (lf 6913040457)) (lf 3375425)) (node (node (lf 11745419427) (lf 8264916051025648255006) (lf 11745419427) (lf 11745419427)) (node (lf 811075) (lf 9445723832432693313544) (lf 811075) (lf 811075)) (lf 2023603) (lf 3441021))) (node (node (node (lf 9740205143286557491204) (lf 1008901983371526190) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 91277957943850287122137102) (lf 76971183071244) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12618104422856248573974) (lf 1153011673150554126) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 115457138711704186634747998)) (node (node (lf 3825410057) (lf 774704907478728732) (lf 3825410057) (lf 3825410057)) (node (lf 9076653869361316282518) (lf 990890336124108848) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161194702) (lf 1071941381092147226) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3162383)) (node (node (lf 2080612377) (lf 109960827142216) (lf 2080612377) (lf 2080612377)) (node (lf 139101174472861) (lf 1152996279987585032) (lf 139101174472861) (lf 139101174472861)) (node (lf 1007723) (lf 8191246184813662093372) (lf 1007723) (lf 1007723)) (lf 3244369)) (node (node (lf 97318121824393) (lf 1144046258022760488) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035945575462789254) (lf 6493947545257412608012) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16712114357) (lf 95667176431662))) (node (node (node (lf 147337511141389) (lf 131953878720570) (lf 147337511141389) (lf 147337511141389)) (node (lf 106114751783057) (lf 98417296834574) (lf 106114751783057) (lf 106114751783057)) (node (lf 123159665246360) (lf 990900775847247886) (lf 123159665246360) (lf 123159665246360)) (lf 2105473)) (node (node (lf 10404369013426501148690) (lf 963857191340261406) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953526425) (lf 1062952878165819452) (lf 12953526425) (lf 12953526425)) (node (lf 8657838161) (lf 846766895268331556) (lf 8657838161) (lf 8657838161)) (lf 3326241)) (node (node (lf 811043) (lf 138554572406908) (lf 811043) (lf 811043)) (node (lf 8523341871) (lf 8707601867903835865096) (lf 8523341871) (lf 8523341871)) (node (lf 139104396091565) (lf 9445804925813288452156) (lf 139104396091565) (lf 139104396091565)) (lf 3293533)) (node (node (lf 1342130966965354530) (lf 9298167921729048674362) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1486246157188972610) (lf 8781388846397831544844) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 17249018041) (lf 774702708119928856)))) (node (node (node (node (lf 548899) (lf 1008893187278503966) (lf 548899) (lf 548899)) (node (lf 59927477723173) (lf 1112492471180820488) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449747535) (lf 8707754992490189996044) (lf 7449747535) (lf 7449747535)) (lf 70926889492541)) (node (node (lf 1204243) (lf 16107266132) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 891811142845382682) (lf 1532083) (lf 1532083)) (node (lf 1810525) (lf 7305649328194964455450) (lf 1810525) (lf 1810525)) (lf 141304358772929)) (node (node (lf 12684861595) (lf 1008900884195442732) (lf 12684861595) (lf 12684861595)) (node (lf 35738222026781) (lf 140746079264848) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 8707863092075386617892) (lf 1892455) (lf 1892455)) (lf 3506485)) (node (node (lf 810742502202319010) (lf 9297942725255005323292) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 96718788228421268288241712) (lf 8191246156226359771144) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132507192107185) (lf 1071978764487606352) (lf 132507192107185) (lf 132507192107185)) (lf 3359091))) (node (node (node (lf 4764803079) (lf 1035920282600914984) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877965025420) (lf 806229005090111500) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5839167571) (lf 738675003700232206) (lf 5839167571) (lf 5839167571)) (lf 141304224522429)) (node (node (lf 5838675991) (lf 131956697292900) (lf 5838675991) (lf 5838675991)) (node (lf 1515687) (lf 990890335318802468) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 8191201130125690634266) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 4228112399) (lf 1008905282241953844) (lf 4228112399) (lf 4228112399)) (node (lf 106115557187757) (lf 8781280757807751200776) (lf 106115557187757) (lf 106115557187757)) (node (lf 6912811049) (lf 1071953475720052784) (lf 6912811049) (lf 6912811049)) (lf 3162439)) (node (node (lf 15503515783) (lf 7084324435803647606824) (lf 15503515783) (lf 15503515783)) (node (lf 1867976) (lf 693631310173945868) (lf 1867976) (lf 1867976)) (lf 1728691) (lf 3408255))) (node (node (node (lf 110510650499207) (lf 1135002772938129454) (lf 110510650499207) (lf 110510650499207)) (node (lf 130853696299174) (lf 990868890009886732) (lf 130853696299174) (lf 130853696299174)) (node (lf 14967038103) (lf 990888681219162126) (lf 14967038103) (lf 14967038103)) (lf 141304358985967)) (node (node (lf 12416393353) (lf 963856091828633628) (lf 12416393353) (lf 12416393353)) (node (lf 8120639541) (lf 1112518862144634928) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918370892693662) (lf 8781641055673546145818) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3293455)) (node (node (lf 6509813785) (lf 1135017066924834888) (lf 6509813785) (lf 6509813785)) (node (lf 139100905906333) (lf 7305604282303086018568) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040943843) (lf 990895278289190972) (lf 16040943843) (lf 16040943843)) (lf 3375445)) (node (node (lf 6789194545579406164104) (lf 9297996777246626889772) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120453641) (lf 8117261023746805940236) (lf 44535120453641) (lf 44535120453641)) (lf 991351) (lf 105562781081664))) (node (node (node (lf 918820095555379338) (lf 900825487919087680) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 132504104607917) (lf 108863664209934) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 1153030364848504846) (lf 1794139) (lf 1794139)) (lf 70927023808609)) (node (node (lf 8043492070650799079562) (lf 783718703803252776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622809) (lf 990900775847247923) (lf 16711622809) (lf 16711622809)) (node (lf 17248821469) (lf 8781496945983028166692) (lf 17248821469) (lf 17248821469)) (lf 3309861)) (node (node (lf 29140078370853) (lf 6346391615862070296604) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 7305703361494888349704) (lf 17114341567) (lf 17114341567)) (node (lf 9298240007368015970476) (lf 1071965570347958342) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3277151)) (node (node (lf 4094042157) (lf 1035951066443415636) (lf 4094042157) (lf 4094042157)) (node (lf 1679499) (lf 792710505600253964) (lf 1679499) (lf 1679499)) (lf 8389615723) (lf 131951597019160)))) (node (node (node (node (lf 1335431) (lf 1134993976845107230) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 135798813491208) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302181903) (lf 999876089399083020) (lf 5302181903) (lf 5302181903)) (lf 114852675792889672658419772)) (node (node (lf 1269907) (lf 1035945571368353878) (lf 1269907) (lf 1269907)) (node (lf 33538930286629) (lf 1112510064575086618) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718605853) (lf 8707601877799440515098) (lf 68725718605853) (lf 68725718605853)) (lf 141303956250849)) (node (node (lf 121508719730843) (lf 837765197866680366) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860085) (lf 1062971569863491678) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912794663) (lf 8707709976285125509168) (lf 6912794663) (lf 6912794663)) (lf 3424567)) (node (node (lf 1026919682631073957) (lf 9297996768450533867548) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 141300197695665) (lf 990866690986868744) (lf 141300197695665) (lf 141300197695665)) (node (lf 132507124990128) (lf 1153052355081388112) (lf 132507124990128) (lf 132507124990128)) (lf 3408249))) (node (node (node (lf 10134560903) (lf 1144006673658003496) (lf 10134560903) (lf 10134560903)) (node (lf 3288719375) (lf 738667312688955404) (lf 3288719375) (lf 3288719375)) (node (lf 186923151433810) (lf 84667764260878) (lf 186923151433810) (lf 186923151433810)) (lf 9445872513900345131228)) (node (node (lf 10671546515) (lf 138554572365948) (lf 10671546515) (lf 10671546515)) (node (lf 1466535) (lf 1112519960850972708) (lf 1466535) (lf 1466535)) (node (lf 69825364451359) (lf 891797393983979546) (lf 69825364451359) (lf 69825364451359)) (lf 3293449)) (node (node (lf 122606218076311) (lf 1008908580776837178) (lf 122606218076311) (lf 122606218076311)) (node (lf 103916399665309) (lf 792708304429236232) (lf 103916399665309) (lf 103916399665309)) (node (lf 1621351947657871400) (lf 8781641067768174051376) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3162443)) (node (node (lf 2751782921) (lf 8412580081105698816040) (lf 2751782921) (lf 2751782921)) (node (lf 56629748359175) (lf 891789696731037708) (lf 56629748359175) (lf 56629748359175)) (lf 8121131093) (lf 3309953))) (node (node (node (lf 900812294115631238) (lf 1026919680415924276) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11215908654132681343016) (lf 999897532962947084) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101255881) (lf 1153018270220419086) (lf 15101255881) (lf 15101255881)) (lf 140204578824415)) (node (node (lf 1269787) (lf 756691608480841758) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 1153057306105086000) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329693) (lf 7305703376888051138596) (lf 70925010329693) (lf 70925010329693)) (lf 3162395)) (node (node (lf 6510092317) (lf 1026943870007279712) (lf 6510092317) (lf 6510092317)) (node (lf 9298010295745849426076) (lf 8707556831907562078216) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1639378441399517284) (lf 1153024867290447932) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359063)) (node (node (lf 828759099802173576) (lf 9298023798844391161900) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490512009) (lf 9445426597056309575692) (lf 13490512009) (lf 13490512009)) (lf 2040055) (lf 117657408987222))) (node (node (node (lf 1215997190170861574) (lf 1035933476740448320) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 132503030800529) (lf 120958292295694) (lf 132503030800529) (lf 132503030800529)) (node (lf 6241869851) (lf 130849266335758) (lf 6241869851) (lf 6241869851)) (lf 70926889590849)) (node (node (lf 1286173) (lf 92368641097768) (lf 1286173) (lf 1286173)) (node (lf 8254873627) (lf 120958292295760) (lf 8254873627) (lf 8254873627)) (node (lf 15504023779) (lf 8191246171619522560036) (lf 15504023779) (lf 15504023779)) (lf 3260715)) (node (node (lf 88253503491431971867082756) (lf 1080950782456741916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819226783) (lf 8707655911099364409352) (lf 12819226783) (lf 12819226783)) (node (lf 13503584176538450182222) (lf 8781641079862801956934) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3309923)) (node (node (lf 3020201997) (lf 630578722608611336) (lf 3020201997) (lf 3020201997)) (node (lf 1794187) (lf 8781442889593360089100) (lf 1794187) (lf 1794187)) (lf 8523833403) (lf 864776899690758172))))) (node (node (node (node (node (lf 286725) (lf 756691608145297438) (lf 286725) (lf 286725)) (node (lf 33538393350181) (lf 806234502379896840) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679501) (lf 8191201122429109239820) (lf 1679501) (lf 1679501)) (lf 17114816699)) (node (node (lf 97316510998665) (lf 1008916277022687304) (lf 97316510998665) (lf 97316510998665)) (node (lf 8855301943827363070096) (lf 130853897093134) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16846135515) (lf 1153042459476590606) (lf 16846135515) (lf 16846135515)) (lf 14167680482238152835136)) (node (node (lf 51129237069837) (lf 1116985076229275688) (lf 51129237069837) (lf 51129237069837)) (node (lf 855787295844221082) (lf 129749620490291) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7315693605) (lf 999889283538616356) (lf 7315693605) (lf 7315693605)) (lf 3211569)) (node (node (lf 88255274414894044227608580) (lf 1080956280014962716) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362575929) (lf 8117414143935113560072) (lf 4362575929) (lf 4362575929)) (node (lf 140203907735727) (lf 8781713137456840015942) (lf 140203907735727) (lf 140203907735727)) (lf 3260781))) (node (node (node (lf 872488965) (lf 837761898996252712) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 1062947927477813256) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 8707854071681992327180) (lf 16040714439) (lf 16040714439)) (lf 139105067180221)) (node (node (lf 98966516727954) (lf 1026943869671735392) (lf 98966516727954) (lf 98966516727954)) (node (lf 12416622757) (lf 806241101328810020) (lf 12416622757) (lf 12416622757)) (node (lf 139103322218653) (lf 8117360110635189665818) (lf 139103322218653) (lf 139103322218653)) (lf 9482770504547611443392)) (node (node (lf 990895282651873420) (lf 131953073455150) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311917) (lf 6493884492663606050824) (lf 68723839311917) (lf 68723839311917)) (node (lf 1108012517094375590) (lf 8191246178216592326704) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3277117)) (node (node (lf 11745435815) (lf 1080956280149180446) (lf 11745435815) (lf 11745435815)) (node (lf 1153027620231119024) (lf 8191345235418162102280) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2056437) (lf 9445795936206219739228) (lf 2056437) (lf 2056437)) (lf 3375485))) (node (node (node (lf 891803995751907463) (lf 1135001673426501676) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 3154436111) (lf 891789696731340812) (lf 3154436111) (lf 3154436111)) (node (lf 52232641470535) (lf 990882084149297166) (lf 52232641470535) (lf 52232641470535)) (lf 9445872510601273245884)) (node (node (lf 7895918115861830975622) (lf 756688309945958424) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1368215) (lf 1112497971423395888) (lf 1368215) (lf 1368215)) (node (lf 123710025162911) (lf 990876586591518746) (lf 123710025162911) (lf 123710025162911)) (lf 3260685)) (node (node (lf 122058542669978) (lf 1116998270368809024) (lf 122058542669978) (lf 122058542669978)) (node (lf 139101174472885) (lf 999873890375286792) (lf 139101174472885) (lf 139101174472885)) (node (lf 893035) (lf 9445804919216218685488) (lf 893035) (lf 893035)) (lf 3342667)) (node (node (lf 3825606697) (lf 1080987067146305576) (lf 3825606697) (lf 3825606697)) (node (lf 1035945575865450695) (lf 1071933684510212108) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 7852433461) (lf 86871082819614))) (node (node (node (lf 1155085) (lf 864793392365174842) (lf 1155085) (lf 1155085)) (node (lf 106114751783081) (lf 1153019920293822476) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101141145) (lf 1062952873400696846) (lf 15101141145) (lf 15101141145)) (lf 9445881521099733975230)) (node (node (lf 10404368998033204142098) (lf 864777999537930270) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416622745) (lf 135802303152188) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313297) (lf 8781442902787499622436) (lf 70925010313297) (lf 70925010313297)) (lf 3178785)) (node (node (lf 1297089473536032792) (lf 131956697333860) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4228341791) (lf 738665111048454152) (lf 4228341791) (lf 4228341791)) (node (lf 139104127639781) (lf 8781650081564498575420) (lf 139104127639781) (lf 139104127639781)) (lf 3178845)) (node (node (lf 1342104577880981538) (lf 8265006135112823734324) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 745539) (lf 8117306059743079727116) (lf 745539) (lf 745539)) (lf 8658034805) (lf 138548129915004)))) (node (node (node (node (lf 548871) (lf 864777999202385950) (lf 548871) (lf 548871)) (node (lf 59927477755949) (lf 846751500763291656) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695823) (lf 891789697402585100) (lf 1695823) (lf 1695823)) (lf 70926889607261)) (node (node (lf 11812348044) (lf 1117002668079775816) (lf 11812348044) (lf 11812348044)) (node (lf 417827) (lf 806241100657721370) (lf 417827) (lf 417827)) (node (lf 14967070875) (lf 1153051255569743886) (lf 14967070875) (lf 14967070875)) (lf 141304358969585)) (node (node (lf 6241624093) (lf 837764098355052588) (lf 6241624093) (lf 6241624093)) (node (lf 1548349) (lf 130853897093200) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 8191345250811324891172) (lf 15906676901) (lf 15906676901)) (lf 3375413)) (node (node (lf 125905692598437) (lf 6862963500321660567580) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362543153) (lf 9445579717244617195528) (lf 4362543153) (lf 4362543153)) (node (lf 9372026984762097385646) (lf 1071977664975962192) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3211631))) (node (node (node (lf 1006706695) (lf 963862688562855976) (lf 1006706695) (lf 1006706695)) (node (lf 846773498580074636) (lf 98415686041612) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 184723389923400) (lf 8781650055176219508748) (lf 184723389923400) (lf 184723389923400)) (lf 141304224719037)) (node (node (lf 12080873624) (lf 1135030260728823904) (lf 12080873624) (lf 12080873624)) (node (lf 93696104730989123072213014) (lf 891811143516471332) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811278492) (lf 7305757414586021543962) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3514795)) (node (node (lf 4228112411) (lf 837768496401563700) (lf 4228112411) (lf 4228112411)) (node (lf 95509714830349899919622172) (lf 8117197971152999383048) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6913040425) (lf 990888681219424304) (lf 6913040425) (lf 6913040425)) (lf 3408193)) (node (node (lf 15503515811) (lf 1080958479172468766) (lf 15503515811) (lf 15503515811)) (node (lf 15302492360) (lf 8707863076682223829000) (lf 15302492360) (lf 15302492360)) (lf 2056419) (lf 3539325))) (node (node (node (lf 9740205152082650513412) (lf 1035923581135798318) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403519221927) (lf 98415686582284) (lf 131403519221927) (lf 131403519221927)) (node (lf 14967038163) (lf 846773490995822606) (lf 14967038163) (lf 14967038163)) (lf 115457138711704186634747966)) (node (node (lf 1261038683667218440) (lf 783712106733486108) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362543157) (lf 999897535378866224) (lf 4362543157) (lf 4362543157)) (node (lf 8265145767599913156766) (lf 1153006175592775706) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211535)) (node (node (lf 4362330141) (lf 1008916277358231624) (lf 4362330141) (lf 4362330141)) (node (lf 103915996946589) (lf 6051225685288554807304) (lf 103915996946589) (lf 103915996946589)) (node (lf 16040960235) (lf 8707755018878469062716) (lf 16040960235) (lf 16040960235)) (lf 3260753)) (node (node (lf 97318121808009) (lf 7084333445201925619756) (lf 97318121808009) (lf 97318121808009)) (node (lf 1035945575865442438) (lf 6936669403027247153164) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16980549861) (lf 98965711314996))) (node (node (node (lf 1206988891270258692) (lf 1116994971498381370) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 132504104607919) (lf 98418102239246) (lf 132504104607919) (lf 132504104607919)) (node (lf 136354475983000) (lf 999907975236206606) (lf 136354475983000) (lf 136354475983000)) (lf 70927023841401)) (node (node (lf 102815008792731) (lf 1008893187614048286) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 1112518862949941308) (lf 16711688377) (lf 16711688377)) (node (lf 15101321437) (lf 8117414159328276348964) (lf 15101321437) (lf 15101321437)) (lf 3178789)) (node (node (lf 11208532131) (lf 139654084034686) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 8781388844198808289288) (lf 12953575611) (lf 12953575611)) (node (lf 139104127590573) (lf 990900775847329862) (lf 139104127590573) (lf 139104127590573)) (lf 3342685)) (node (node (lf 1342130966965370914) (lf 9298167925027583557696) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1695949) (lf 9445471633052583362572) (lf 1695949) (lf 1695949)) (lf 1153058410315284664) (lf 864774700667502616)))) (node (node (node (node (lf 9518817198302440767492) (lf 1035914785042776094) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 59926403915789) (lf 891811141637423112) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465167) (lf 8781541968785162420236) (lf 5436465167) (lf 5436465167)) (lf 70926889361469)) (node (node (lf 1812127763) (lf 136348770959444) (lf 1812127763) (lf 1812127763)) (node (lf 1466531) (lf 98416626106394) (lf 1466531) (lf 1466531)) (node (lf 53332555817045) (lf 738675006653104154) (lf 53332555817045) (lf 53332555817045)) (lf 141304224751841)) (node (node (lf 14832345243) (lf 131952939237420) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311931) (lf 140754065293392) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449927779) (lf 7305757426680649449520) (lf 7449927779) (lf 7449927779)) (lf 3522869)) (node (node (lf 1026915284316102818) (lf 8264952078723155656732) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691421873) (lf 8707754990291166740488) (lf 106115691421873) (lf 106115691421873)) (node (lf 141303419363505) (lf 1153043558988234832) (lf 141303419363505) (lf 141303419363505)) (lf 3391859))) (node (node (node (lf 1543626759) (lf 131952670761000) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763625100) (lf 1112473779751305228) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6107619411) (lf 792718200033984526) (lf 6107619411) (lf 6107619411)) (lf 139104664527069)) (node (node (lf 5838725143) (lf 1144039659006836836) (lf 5838725143) (lf 5838725143)) (node (lf 1515671) (lf 1112510065246175268) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 8707709964190497603610) (lf 69825498701911) (lf 69825498701911)) (lf 3211529)) (node (node (lf 6375596047) (lf 131953476108340) (lf 6375596047) (lf 6375596047)) (node (lf 106115557187741) (lf 9445363544462503018504) (lf 106115557187741) (lf 106115557187741)) (node (lf 8120999977) (lf 1153018270220681264) (lf 8120999977) (lf 8120999977)) (lf 3211591)) (node (node (lf 8486285992611741450374) (lf 1080958479843557416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1867980) (lf 738667307118739468) (lf 1867980) (lf 1867980)) (lf 9224480056518695862450) (lf 3441023))) (node (node (node (lf 92919001391241) (lf 864790093830291508) (lf 92919001391241) (lf 92919001391241)) (node (lf 130854635831471) (lf 990890333708189708) (lf 130854635831471) (lf 130854635831471)) (node (lf 14430036119) (lf 999895880608120846) (lf 14430036119) (lf 14430036119)) (lf 141304358887647)) (node (node (lf 1253513) (lf 1008892088102420508) (lf 1253513) (lf 1253513)) (node (lf 4362543145) (lf 1153018270220443696) (lf 4362543145) (lf 4362543145)) (node (lf 9371950412022486253726) (lf 8707863086577828479002) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326223)) (node (node (lf 6510092319) (lf 126453501706324) (lf 6510092319) (lf 6510092319)) (node (lf 7084401006900703232156) (lf 693629114774667272) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16846282987) (lf 999902477678149692) (lf 16846282987) (lf 16846282987)) (lf 3391829)) (node (node (lf 828759099802173604) (lf 8265006130714777223212) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 4899528713) (lf 8191048000041778364428) (lf 4899528713) (lf 4899528713)) (lf 1040503) (lf 109960827592776))) (node (node (node (lf 918828891648401546) (lf 963875882702389312) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 132503030833297) (lf 135802974158862) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376104027) (lf 120952453726222) (lf 6376104027) (lf 6376104027)) (lf 70927023808577)) (node (node (lf 8043618172539944263818) (lf 837761899331797032) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1531963) (lf 990900781685899334) (lf 1531963) (lf 1531963)) (node (lf 140752589668572) (lf 9445579732637779984420) (lf 140752589668572) (lf 140752589668572)) (lf 3326245)) (node (node (lf 55528357437477) (lf 6420178592157042720796) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 792708306576998408) (lf 12819325103) (lf 12819325103)) (node (lf 9298226494919463764140) (lf 1153030364848586822) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3318163)) (node (node (lf 3288702989) (lf 1135039062928752742) (lf 3288702989) (lf 3288702989)) (node (lf 1794255) (lf 8117360102938608271372) (lf 1794255) (lf 1794255)) (lf 8389615707) (lf 1116976279800709144)))) (node (node (node (node (lf 1204363) (lf 1144001176099864606) (lf 1204363) (lf 1204363)) (node (lf 130304007577765) (lf 990890333439754248) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 1062926485121794060) (lf 7449862223) (lf 7449862223)) (lf 114852675792889672658288700)) (node (node (lf 1728659) (lf 131955757768790) (lf 1728659) (lf 1728659)) (node (lf 93091568025198314593337380) (lf 999897533902471194) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555767837) (lf 8781388854094412939290) (lf 53332555767837) (lf 53332555767837)) (lf 141303956119745)) (node (node (lf 12684861581) (lf 864786795630952494) (lf 12684861581) (lf 12684861581)) (node (lf 33539064438813) (lf 1153051258992459884) (lf 33539064438813) (lf 33539064438813)) (node (lf 131407143526599) (lf 8781496952580097933360) (lf 131407143526599) (lf 131407143526599)) (lf 3506487)) (node (node (lf 3154452519) (lf 8265006121918684200988) (lf 3154452519) (lf 3154452519)) (node (lf 869299194305118384) (lf 999873890375827464) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140753663541424) (lf 8707863122861712195676) (lf 140753663541424) (lf 140753663541424)) (lf 3424633))) (node (node (node (lf 11208302727) (lf 864785695783780396) (lf 11208302727) (lf 11208302727)) (node (lf 7449485359) (lf 1112479277309526028) (lf 7449485359) (lf 7449485359)) (node (lf 1531287651155091538) (lf 990876586591076366) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 9445872513900345131196)) (node (node (lf 14429642899) (lf 139654083993726) (lf 14429642899) (lf 14429642899)) (node (lf 1466519) (lf 846775148047990832) (lf 1466519) (lf 1466519)) (node (lf 105784551419033653416149022) (lf 8117459189826991996954) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326217)) (node (node (lf 122608365592731) (lf 131953878761530) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100906021045) (lf 846751500762988552) (lf 139100906021045) (lf 139100906021045)) (node (lf 1621361843262521384) (lf 9445723854422925869104) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3195211)) (node (node (lf 26940786647049) (lf 1080969474959999016) (lf 26940786647049) (lf 26940786647049)) (node (lf 98530627489893313900199942) (lf 76971182768140) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121131061) (lf 83572548526104))) (node (node (node (lf 900812294652502150) (lf 1035926879670681652) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1369121227842879528) (lf 1062947927746248716) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15101255833) (lf 891816085010481166) (lf 15101255833) (lf 15101255833)) (lf 140204578824383)) (node (node (lf 32437673631771) (lf 774706006990356510) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 891816092325429308) (lf 8120639529) (lf 8120639529)) (node (lf 6510338141) (lf 792723699739787300) (lf 6510338141) (lf 6510338141)) (lf 3195163)) (node (node (lf 6510092313) (lf 1035951069262037088) (lf 6510092313) (lf 6510092313)) (node (lf 4362592315) (lf 8781343808202534502408) (lf 4362592315) (lf 4362592315)) (node (lf 1639370194860933164) (lf 8191345264005464424508) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3408215)) (node (node (lf 828759099802157192) (lf 1135039059036438572) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13490512009) (lf 6493992581253686394892) (lf 13490512009) (lf 13490512009)) (lf 2089207) (lf 123154967126112))) (node (node (node (lf 1216014782356905990) (lf 131954281373760) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 132504104607889) (lf 135804450734094) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376087579) (lf 140746078945294) (lf 6376087579) (lf 6376087579)) (lf 70926889394241)) (node (node (lf 1946378253) (lf 1008898685172187176) (lf 1946378253) (lf 1946378253)) (node (lf 94905178124558541550665754) (lf 135804450734160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15504007331) (lf 8707755005684329529380) (lf 15504007331) (lf 15504007331)) (lf 3309867)) (node (node (lf 88255274414894044227608610) (lf 6641584557038233780252) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325167) (lf 8781442887394336833544) (lf 17114325167) (lf 17114325167)) (node (lf 13503516619794991923246) (lf 9445723866517553774662) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3228009)) (node (node (lf 7315234853) (lf 1112466082901360648) (lf 7315234853) (lf 7315234853)) (node (lf 1925259) (lf 9445525676248111906828) (lf 1925259) (lf 1925259)) (lf 17114833147) (lf 131951865454620))))) (node (node (node (node (node (lf 548869) (lf 774706006654812190) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 1112479277041090568) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906611405) (lf 8707709956493916209164) (lf 15906611405) (lf 15906611405)) (lf 16846250171)) (node (node (lf 96766755176584) (lf 1026930675532202056) (lf 96766755176584) (lf 96766755176584)) (node (lf 1466419) (lf 140749501890574) (lf 1466419) (lf 1466419)) (node (lf 14832853147) (lf 1062971565098647566) (lf 14832853147) (lf 14832853147)) (lf 141304359002353)) (node (node (lf 51131384569883) (lf 1134999474738790440) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126004373065261234) (lf 129754385449040) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15906676963) (lf 1062939679261327396) (lf 15906676963) (lf 15906676963)) (lf 3244337)) (node (node (lf 125905424130211) (lf 9150341751067296202780) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362575921) (lf 8191201120230085984264) (lf 4362575921) (lf 4362575921)) (node (lf 9372026984762366017742) (lf 9445795924111591833670) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3309933))) (node (node (node (lf 2483101701) (lf 864783496760524840) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 1062924286836965384) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040845519) (lf 8781641047976964751372) (lf 16040845519) (lf 16040845519)) (lf 139105067049149)) (node (node (lf 10470228114) (lf 1035951068926492768) (lf 10470228114) (lf 10470228114)) (node (lf 12685058213) (lf 1112485875990003748) (lf 12685058213) (lf 12685058213)) (node (lf 1135030266232520908) (lf 8191147086930162090010) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3162371)) (node (node (lf 1302559) (lf 1116988374764159022) (lf 1302559) (lf 1302559)) (node (lf 68723839311901) (lf 6936606350433440595976) (lf 68723839311901) (lf 68723839311901)) (node (lf 1108016365720617126) (lf 8707755012281399296048) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309885)) (node (node (lf 11342766215) (lf 6420241643651337650206) (lf 11342766215) (lf 11342766215)) (node (lf 1153027620096901296) (lf 8707854069482969071624) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2007219) (lf 8781713150650979549278) (lf 2007219) (lf 2007219)) (lf 3391869))) (node (node (node (lf 1122313) (lf 1144008872681259052) (lf 1122313) (lf 1122313)) (node (lf 4228243471) (lf 891811141905858572) (lf 4228243471) (lf 4228243471)) (node (lf 12618104422856248672278) (lf 999889283538255886) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2089087)) (node (node (lf 1253401) (lf 131951597060120) (lf 1253401) (lf 1253401)) (node (lf 2023591) (lf 98418102501424) (lf 2023591) (lf 2023591)) (node (lf 140202833862815) (lf 999883785980477466) (lf 140202833862815) (lf 140202833862815)) (lf 3293453)) (node (node (lf 122058542669974) (lf 1135012668878323776) (lf 122058542669974) (lf 122058542669974)) (node (lf 106115557073053) (lf 1062924286097997832) (lf 106115557073053) (lf 106115557073053)) (node (lf 909419) (lf 891816085681651772) (lf 909419) (lf 909419)) (lf 3178833)) (node (node (lf 3288670217) (lf 1117024660258488360) (lf 3288670217) (lf 3288670217)) (node (lf 963883583378350214) (lf 1152998479010840588) (lf 963883583378350214) (lf 963883583378350214)) (lf 16980582645) (lf 92368641548328))) (node (node (node (lf 147336437276676) (lf 1008908580441292858) (lf 147336437276676) (lf 147336437276676)) (node (lf 97318524493969) (lf 84665818103822) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711950489) (lf 1153024867290284046) (lf 16711950489) (lf 16711950489)) (lf 9445881518900173848766)) (node (node (lf 10404369013426501156891) (lf 900806796556959774) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622837) (lf 990895284127760444) (lf 16711622837) (lf 16711622837)) (node (lf 6510321745) (lf 9445525689442251440164) (lf 6510321745) (lf 6510321745)) (lf 3211553)) (node (node (lf 1335331) (lf 131956831551590) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 8117306057544056471560) (lf 8523341883) (lf 8523341883)) (node (lf 139104396091621) (lf 9445732868219250393148) (lf 139104396091621) (lf 139104396091621)) (lf 3195229)) (node (node (lf 1342130966160048162) (lf 9298167918430513791028) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 876611) (lf 8191093036038052151308) (lf 876611) (lf 876611)) (lf 8658034745) (lf 139647641542782)))) (node (node (node (node (lf 286739) (lf 900806796221415454) (lf 286739) (lf 286739)) (node (lf 59926672416781) (lf 846775145363636232) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465223) (lf 8117459182130410602508) (lf 5436465223) (lf 5436465223)) (lf 70926889558109)) (node (node (lf 11812348040) (lf 1144024265844047944) (lf 11812348040) (lf 11812348040)) (node (lf 417811) (lf 846761396367941658) (lf 417811) (lf 417811)) (node (lf 14698569883) (lf 6493992588950267789338) (lf 14698569883) (lf 14698569883)) (lf 141304358904033)) (node (node (lf 51131384569869) (lf 864785696119324716) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026805) (lf 135805658841168) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547813) (lf 8707854084876131860516) (lf 16443547813) (lf 16443547813)) (lf 3391797)) (node (node (lf 125906229469349) (lf 9297933718055750565916) (lf 125906229469349) (lf 125906229469349)) (node (lf 8657575993) (lf 891787498379329544) (lf 8657575993) (lf 8657575993)) (node (lf 9372022478413690945710) (lf 1153042459476590672) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3285391))) (node (node (node (lf 1543577607) (lf 1008898684836642856) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877965025444) (lf 76973800013836) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 184724396580942) (lf 8781713105571002810380) (lf 184724396580942) (lf 184724396580942)) (lf 141304224653533)) (node (node (lf 1237015) (lf 1144037459983581280) (lf 1237015) (lf 1237015)) (node (lf 1515699) (lf 98417297195044) (lf 1515699) (lf 1515699)) (node (lf 1135028616763637916) (lf 846761397710192666) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3547567)) (node (node (lf 6375596059) (lf 864790094165835828) (lf 6375596059) (lf 6375596059)) (node (lf 95509714830349899516968988) (lf 8190984947447971807240) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8121016393) (lf 999895880608383024) (lf 8121016393) (lf 8121016393)) (lf 3522881)) (node (node (lf 11745419399) (lf 8264925058224903012382) (lf 11745419399) (lf 11745419399)) (node (lf 1671368) (lf 8781713103371979554824) (lf 1671368) (lf 1671368)) (lf 2056371) (lf 3359103))) (node (node (node (lf 9740205152083657170950) (lf 131953073414190) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131404458762415) (lf 76973800554508) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134471) (lf 891809487940616206) (lf 14430134471) (lf 14430134471)) (lf 115457138711704186634616894)) (node (node (lf 10268893321) (lf 837755302262030364) (lf 10268893321) (lf 10268893321)) (node (lf 3825639465) (lf 1062947930162167856) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161194654) (lf 8191345245313766752282) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3244303)) (node (node (lf 6509813789) (lf 131954818285640) (lf 6509813789) (lf 6509813789)) (node (lf 139100905971885) (lf 6493947543058389352456) (lf 139100905971885) (lf 139100905971885)) (node (lf 15906726115) (lf 8781541995173441486908) (lf 15906726115) (lf 15906726115)) (lf 3293521)) (node (node (lf 101716168319113) (lf 8264952087519248678956) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 7305604284502109274124) (lf 1646665) (lf 1646665)) (lf 16980549813) (lf 98965710725172))) (node (node (node (lf 95118293082253) (lf 1135009370007896122) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030833321) (lf 103358119960590) (lf 132503030833321) (lf 132503030833321)) (node (lf 136353804779672) (lf 1062958370958917646) (lf 136353804779672) (lf 136353804779672)) (lf 70927023841377)) (node (node (lf 120407194837147) (lf 1134993977180651550) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416524441) (lf 108863664291910) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490653) (lf 8191201135623248773156) (lf 141302345490653) (lf 141302345490653)) (lf 3195173)) (node (node (lf 15235063971) (lf 1080956279746527256) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 9445471630853560107016) (lf 12953575599) (lf 12953575599)) (node (lf 9298240007368016167116) (lf 999907975236288582) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162463)) (node (node (lf 1417261) (lf 9150611986836148224064) (lf 1417261) (lf 1417261)) (node (lf 1794253) (lf 6936768482219049484300) (lf 1794253) (lf 1794253)) (lf 2056315) (lf 1008889888743620632)))) (node (node (node (node (lf 1138823) (lf 131951999672350) (lf 1138823) (lf 1138823)) (node (lf 59927477723149) (lf 1112497968739041288) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989319) (lf 9445624755439914237964) (lf 6375989319) (lf 6375989319)) (lf 68727329366109)) (node (node (lf 5570256915) (lf 1008923973604081750) (lf 5570256915) (lf 5570256915)) (node (lf 1466515) (lf 135800021450778) (lf 1466515) (lf 1466515)) (node (lf 68725987057755) (lf 8117306067439661121562) (lf 68725987057755) (lf 68725987057755)) (lf 141304224686305)) (node (node (lf 103914386186381) (lf 1135001673762045996) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504365) (lf 999920075568562268) (lf 33539064504365) (lf 33539064504365)) (node (lf 6913024071) (lf 8117414165925346115632) (lf 6913024071) (lf 6913024071)) (lf 3359031)) (node (node (lf 1026919682362613922) (lf 7084387479601361141788) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 141300197744817) (lf 8781541966586139164680) (lf 141300197744817) (lf 141300197744817)) (node (lf 141303419347121) (lf 1071986461069115472) (lf 141303419347121) (lf 141303419347121)) (lf 3539315))) (node (node (node (lf 2617368583) (lf 1116985075893731368) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 738667308125552652) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 846761396367736846) (lf 14430134419) (lf 14430134419)) (lf 139104664395965)) (node (node (lf 10268893331) (lf 1135033559263707238) (lf 10268893331) (lf 10268893331)) (node (lf 2023609) (lf 999897534573559844) (lf 2023609) (lf 2023609)) (node (lf 53332690001951) (lf 8781496940485470027802) (lf 53332690001951) (lf 53332690001951)) (lf 3227913)) (node (node (lf 52228882915343) (lf 1135006071808557108) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472891) (lf 693629111150690312) (lf 139101174472891) (lf 139101174472891)) (node (lf 6778593321) (lf 8191345257408394657840) (lf 6778593321) (lf 6778593321)) (lf 3227975)) (node (node (lf 1384489) (lf 7084360464600666636328) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 792710503452491788) (lf 1630279) (lf 1630279)) (lf 2007157) (lf 3506559))) (node (node (node (lf 110511187435657) (lf 900818890849321012) (lf 110511187435657) (lf 110511187435657)) (node (lf 130854635823270) (lf 990868891822161932) (lf 130854635823270) (lf 130854635823270)) (node (lf 122609976631495) (lf 1062946276330831886) (lf 122609976631495) (lf 122609976631495)) (lf 141304358887615)) (node (node (lf 1515673) (lf 1134992877669023772) (lf 1515673) (lf 1515673)) (node (lf 4362543129) (lf 1153019922709741616) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 8781713113267584204826) (lf 1843297) (lf 1843297)) (lf 3375385)) (node (node (lf 4362313753) (lf 16107307092) (lf 4362313753) (lf 4362313753)) (node (lf 9298023808194401697964) (lf 8117261021547782684680) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1941613) (lf 1062952873400860732) (lf 1941613) (lf 1941613)) (lf 3490133)) (node (node (lf 792726454291169416) (lf 1080969475228434476) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436416009) (lf 8707556834106585333772) (lf 5436416009) (lf 5436416009)) (lf 974951) (lf 109960827043907))) (node (node (node (lf 918828892453707914) (lf 1008911878976176192) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 106114751733905) (lf 12013142030) (lf 106114751733905) (lf 106114751733905)) (node (lf 6241869907) (lf 122052099571726) (lf 6241869907) (lf 6241869907)) (lf 70927023611969)) (node (node (lf 8043618171440365453450) (lf 864783497096069160) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124059) (lf 999907980940656710) (lf 4094124059) (lf 4094124059)) (node (lf 6913040483) (lf 891802891542118436) (lf 6913040483) (lf 6913040483)) (lf 3162411)) (node (node (lf 55528894308389) (lf 6862900449926877265948) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325087) (lf 8117360100739585015816) (lf 12819325087) (lf 12819325087)) (node (lf 1957999) (lf 8191345269503022563398) (lf 1957999) (lf 1957999)) (lf 3342687)) (node (node (lf 7315267629) (lf 630578718045208584) (lf 7315267629) (lf 7315267629)) (node (lf 1695883) (lf 8191147079233580695564) (lf 1695883) (lf 1695883)) (lf 8389615675) (lf 1134990678310223896)))) (node (node (node (node (lf 1335435) (lf 774711504212951080) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 1112510063367127048) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989263) (lf 1071933684510752780) (lf 6375989263) (lf 6375989263)) (lf 141304224768221)) (node (node (lf 10403111059) (lf 1117010364661170262) (lf 10403111059) (lf 10403111059)) (node (lf 11363716799950966136882) (lf 1062947928685772826) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839366271999406669852) (lf 6936768489915630878746) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141303419248833)) (node (node (lf 14832345229) (lf 1008901983707070510) (lf 14832345229) (lf 14832345229)) (node (lf 35738221977645) (lf 630578715562180616) (lf 35738221977645) (lf 35738221977645)) (node (lf 131407143297191) (lf 9445579739234849751088) (lf 131407143297191) (lf 131407143297191)) (lf 3522871)) (node (node (lf 6912548903) (lf 9298023790048298139676) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595545776) (lf 1062924286098538504) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140753663525040) (lf 8781650099156684619868) (lf 140753663525040) (lf 140753663525040)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 1008900883859898412) (lf 13355786375) (lf 13355786375)) (node (lf 26941189316623) (lf 806241099718197260) (lf 26941189316623) (lf 26941189316623)) (node (lf 186924762046546) (lf 1062934181702746126) (lf 186924762046546) (lf 186924762046546)) (lf 9445872513900345000124)) (node (node (lf 10671546503) (lf 1135043454868357240) (lf 10671546503) (lf 10671546503)) (node (lf 1564839) (lf 891809487940640816) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664121374) (lf 8191246166121964421146) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178765)) (node (node (lf 104464276209814) (lf 1135009370343440442) (lf 104464276209814) (lf 104464276209814)) (node (lf 139100906021021) (lf 891787497707782152) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925227) (lf 8707863098672456384560) (lf 1925227) (lf 1925227)) (lf 3244363)) (node (node (lf 3288670245) (lf 9298023796645367906344) (lf 3288670245) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 990868890009583628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389566565) (lf 85771571781660))) (node (node (node (lf 900812294652559497) (lf 131953476067380) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1369129474381430828) (lf 1071933684510515212) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430052505) (lf 103359462211598) (lf 14430052505) (lf 14430052505)) (lf 140203773386943)) (node (node (lf 50029859676187) (lf 783713206245113886) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639513) (lf 103359462211635) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329681) (lf 8117360116132747804708) (lf 70925010329681) (lf 70925010329681)) (lf 3277083)) (node (node (lf 1297089471254331416) (lf 131956428898400) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4362592287) (lf 6493992579054663139336) (lf 4362592287) (lf 4362592287)) (node (lf 1639378441399517228) (lf 8707854098070271393852) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3490135)) (node (node (lf 3959808045) (lf 7084360467899201519662) (lf 3959808045) (lf 3959808045)) (node (lf 1646729) (lf 6936714439023520940044) (lf 1646729) (lf 1646729)) (lf 2023655) (lf 16107307147))) (node (node (node (lf 1216014783430647814) (lf 1116998270033264704) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 7084346957107568115856) (lf 122057803939854) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 104576584825608357357961242) (lf 999920069864292366) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 70926620958785)) (node (node (lf 4093878299) (lf 1026913083681701928) (lf 4093878299) (lf 4093878299)) (node (lf 138001528627387) (lf 122057803939920) (lf 138001528627387) (lf 138001528627387)) (node (lf 1053968771944571042) (lf 8781541981979301953572) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3326251)) (node (node (lf 88255274378863047984037892) (lf 6862945485923151052828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 9445525674049088651272) (lf 17114325151) (lf 17114325151)) (node (lf 13503584176538449985582) (lf 8707863110767084290118) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3309929)) (node (node (lf 4094009357) (lf 98415417606152) (lf 4094009357) (lf 4094009357)) (node (lf 1053962173398220938) (lf 7305757406889440149516) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 16980599019) (lf 1116978478823964700))))))
set_option maxRecDepth 524288 in
private def p29244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x160c2c281b490e3387c1d2485d915219e445d431d81f60c72401c0af10ee05cc1a58345063b007405241758a6221720b9ce110cf219cc0b988391c6620ea0b9c1ef1c2219e43398e310cde05cc437887106e6200a0b9c1ef1c2219e43398e31003e38d40ba83731006200418e8e37073e0b840c9885702e622d271bc27d0fc922d603180611c6d200e2ee86450bfa159c33185830a6214d4458417583de018c030801f1006230c18e86450ace065445a81751c6f33b4648810517bd38d60318061024938ce00e85fd0c7e173c0544e3187fa0fcc45e88bb0c8a17f42b88e2f8b9a18fa714c1df1095384671483a290ef02bc2f183fb07e60074254846d024202a443b83a305c20e841b98e111c5322a470fc27d0fb9384633988bd117f09f43f34877915622fc45587ef10ee22bc0a481511025230633988bd04e6211a42dc34b06a6216a45fc67f0fda220c0a48153101922ae339867510ed227e2c28252912b077c410466f80c60a4c337488d8a6a21e243fc061117a211c2b582328fd71fac13987f290c71fb40ac87fa90c30d141a7885b907a19fc41f4859905e19e441c485790b219e443048198e1e1e6a176c2ed115a19ec43b42ed8cf219fc44040af815e21d4176806101aa387a3ffc0b906fe04fa0a2c371027d05060a082c102891fd62ee8e288db3077c42845b782be1b0424ec7a30dcd05261bf8148815f0bb424e87ff106e223444a80af00c2028c3fa82db1032124c09085b708b6129444f88bf086602cc2e0843d0eaa1aac36c80cd008e387a2dbc8ab0b6e057443f45b791560b841d083710b6d2066176849d0ffe028c3fa806300c204941a88343117e21fc338867d118222ac27a84c702a2206224ec2ed106e223444a80af07f60fcc0318061003a03ec05380d508ca117c45584a9093a215c5e98b5709c6056c08481c7199e21fc6588ca5072a388242bc0fd165a03fc0e18c03054e2f9242ac27d011920de1f983cf075d19be1b683048b8f0ab438b86b10dae03322dbc1531031052603180c102910bce0ef884285db38b417985b70886176c05783fb07ee018c42b88590b8e17242f682b1056a0bb442a88370cee384443145c79c5a2164221801d07f610e42ed83fd003e216c2e385ed055e0ac41768855106e19dc42f88630bfa16d4331858309fd171e2ed85a50b8e20dc430866f10be218c1b986630b0614b442e48579c5a110c1fb801708c60f1c42b853310ba38bc29b885a9c5f176c2e488a3056617b2716c5db0b960b9c2f642f38bb60bcc2f685c91c2d38663d486d89c2f0fcc1da47938d621e4c2d14e118bfa386433248a389f6149244cc5830a4d0bce179829910e91cb6396870f8f521c3a167c2b50562018c09f41bb859e0a240e181bb1b960a82411c6b10e2e0ab22dbc5db104616dc2f64875803a02a241bc8610cfa2152411c5cb003a208c23080a89063007c00b86630cca16142c184531c2d208e2e485c70b4a176c05788991142208c44b867d0cde21d444e88a306e614b433185831135208e2e5801d08ce02a22dbc01d05ce0bcc05440af906e176c716882f015e209c70885c70bda0bcc0ae87e8815f38b441788350bb6018c00f801705da17b42d285a70b6e17242e385cb106220e441588230cde0a2441d83730cca198c18584b30b0a160c4128833036a17dc2eb84f7059602bc229882d086637566ea8db09c5b005c23384630f8e01747114e2b8b8e17b2714c3730bfa38843324e2786960492712c2f71705388e03080889c430fec1fb8063003e005c26680b7027d387e04487e29c3b00741a180a89c37119c3f14e19827e1332062c0c50595385e0da82ca8503018c030801d0152029c092834d06860a020a4c4c90291385614985dd0c0a16d2709c2910555384641c88270cfa20ba707c0d500b938360fd81fd17f1382e671820317b9382659f823b16e5381e030808c9c0b080c701c5450abd1d6e3d8875a937317f4331425584062daa129c253057e09524dbc48701e5191632285a50c8126064c089b7063226e2700c2930c060c22349c5cd0c8613f62d68510874f0a4c18241ad8bbe06b427e852287470e9c15883a287371a4c1b9866480e70184039439787360e5c165477f88a20f1a354c6a90efd37fe0308229081601d2225c5d908951c06204811f00e5092e12582ad0e021e7c38d4dfd80c2101403a4dfb918222ac33b887e9bf3086c03a41dd8352149a0ebc1d70566077205bc0b9016e13341fd80228a5f14bc29c88329bef06c427d8522911320a429888889beb00a41038df380d237c612e8def8d821e8c3824ded87aa376a6f5c7a10ded37a617083a09bcf1b146f2c78f0ed1378e01381c300991bf635486fc8de71dd437946f98f461be26f0c24300fd377e03f8db99b721be26eec48d07fd36d60148db500d1376e019804c9bb3151c11e81e685df0bbc0ea4dd7888e37562d1875d1ba71ea43ca47338f421cca6e8c6ef1b9f1e8c35a4dcd8a8a15726e5c2ad0e1a1ec438b4dc98dee1e8435f4dc7807201fa344c37f0bfa1a226e2c07f1b870f8c0f34dc18d7e36fe3d086ca9b7b1e8436d4dbb8dba36e63d186cc9b6f1e1c3ba86c69b6b05fc36186f18f321bc26d9c5050ab936c621984468d13177426386890cc91636213858c9b5f10141d84dad8352148a6d5c041079936a6166830f0725) (ReplayFast.packedGroup 6 0x1fd20a4c2eb07f60fcc2ee87f506e617f40a48663074a0d9425485930c7508b617682dc82eb06d40b980af003e20bc18e88a902ea14c429a88a7114a13ec2e685670a22064c1a4822c82eb05cc05780c5036a20bc18e834111520bac1fd83f3003e0a442e7834501460e8c15584a904da05d40ca43418fea117c29c8884863b02bc0b9882f036a0b742fe88a90bba14c429a88a7063a2292176c87d0bfa216216ec8ab10e109ce3ee86730fcd09b60f788c1078506d606280af02e60d0406882ed10ba38441b982dd04da177417583fb07ee018c00f801707420e9409f827306b60a4416581b5116a199c33184cd0b5a1144290439b87e6117c1d74341868202bc0b982ed1c220dcc2ee80c505d621741f9806300c2007c09283a506860d1c0688193027e0d941da83af08be388433286670b5a164c28843658bba0fec1fb85a50b4e199441884cc868305cc1fd83f3094d0c161bc82dc853f1abc38a428785120a7a140c14d0fa5067e3d4875482e703141f98465075d031605780c502e600740cf88c30cf6220c45e8875014e0d0c45f83a2833f02bc0b9801d0cea19b445d88810152007405383431c6e0e8a0b9c19f02e60a0413ec4a504f90a0600e80a684fb018c0308e2684d7177c451419f818a05cc057819f04c7018c030801d014e02a41a88124833f018c27684a50282067c33a87f902a220720cfc06302821fec3f6814b101903160b980af0bba067c2fe80c504c613b425283330736205c13e87fb02961fb2131c0af02e6067c0628263098e0a1c062806110fa0dcc3ef826b05020232143c81704fb05443f942638bfa1774332837906fa20d413185cd0c7615b4435866f109d098e29a88b282eb159c32240c5818a0ccc2fe85dd04c613b425286610b0605d4297836502a2052c3fd4263818a0ccc131817582ea1fa2131c263050e031413e42878cbe13d213ec37d057e177403085390a6214d42ce85990ad6159c13f8887116202241ee889884c7031419985fd0bba0b7433186650b06161425984c30cf20b7c182817504c60a2c4328151101505d641381511009031619985fd0c1617741b9839b04da0b7427680c5103e225441240c58bba0e6c261826d06e60b7425986630b0619e418282df04c60a1c14480c505c205d2131c5d30a622134434889b033a0d8c156871d0d5a1d7c6d88890833f17740b980af04fa0dcc13182dd092613b4199839b0cce17bc1a0826d0b0619042dc819f0cf31fa4297c5310fe1067e0cf880506cb14c440a419f833e20942988868833f02c416f85d305160d940cf88211066068415687190e3a1aac35687950ebe14bc414845b105620b421985a30a2e11220cfc2df0ba619e43588717055a067c0ce884c8cf31d4c29c85311112116c448889b087b10cc21e434190d601843ef8341011a09c4337c1df108109f6057827d117619ec43e427d82e609f433787f711020544199881a8cdf02bc33d88270bba200c29c85310a6a16b4439887b10f2160c6fb859d0a4209fc1ee8e2284fb02bc13e87e50cf61f4a13ec0af04ea167c2ce85690b0609f4320c8390a6222da13ec67b111a209a131c06104c609f442088550f9109f61b9827d06821f7c1b9827d068209b43e5434180c209ac42a884e84d709ac1d282b304a109f61a0823700c2023413e82808bc714e4445434186e60b740ef87d08667018c2638140818b177400e80170cc6199441888b5098e031216ec063052618141854263803a098c1a083470149098e1b9833304c620d413982dc866707bc3f987eb05bb08b4170839e84c702bc1b982631bd20b72182c0b30162204216ec22d109e067416e80b3016222740a4881684c7098c12882b3073d08b60308273045a08ca16ec2dd0cde174c435828b06c60ab438b86b10e1a22ec42f85b906360a7a116c061003e09cc2b48197045905ce0578061003e21dc0b98305105e1fbc41f82dd0786225c2f182ed10ba0dcc1368273109606741998233045a0e7c2b482e1032d0cce45685b905da174c18683410666215c433828906c6372c14f45e3907e0f0c00e85fd115215ac320886110b602921e1ce11115e22ac2f188a8860b05cc43b80af0cf219cc1e1881f060a230444f8847069221fa40fc839103e20d42f1c34908db15ac322430587860dcc057867902e6174c03182dd08da211442e87f704e609b4429819d0bc6218c45080cd0dae1ac438b82ad06c621bc149833306092286031828705120a2c42b886f06820c12431c061008e022c3f245e3816602c44508149103511b61e1817310ee11b442083491c6511b605785e308da0f0c2fe887506e6177414882e110610f0e057867f0ce605cc43b82ed107a21f4441856b0bfa19041a9886282e702bc0b988ab078621c6441867f115d0f0e05781730bc621c441783c311511e763cf879c90e302bc17685fd0cfe21f442cc82710071774298853510f621e418ec58309f6148c15f866282e721dc05781731006384442c867910e22174708826d10a605cc18e8801066a077c4374859815e200c708885d10b2178c1e1c3c308d921c619882e110e10f0e2ee85390a6214d444288a7114a160c27d83c30a41225e05980b1112e05244094e11913e22bc33688ac913f19e433988c290e32174438867910de09b40ef885284db09b444f487186e621c245ac01f002e)) (q (ReplayFast.packedGroup 6 0x202a132ce07078609a4132814f094a13b43ee42698786381c06280b704d205143f2834b0d160e8a134ce07018a02dc13e87e484cb381c3df40c5818a381c3e940c59c0e018c132814107f603141fb826909960cfc1cd87bc867f05743ee42d98d9a0b3e3d18782810f19ac043426980c202340318265028202dc3f284f1010e0d12132c0c5016e09941a282d9059e0d1405b83fb07ee0cfc1e184d500c2023422e8268867f021c40d42d984ca0d1406283fb07ee13441e18813101a19dc40e4265818a0fec1fb826509a2119a132c061098a0184132808d04d1099633580b700c60184046846706f609943f284ef06be049419f869501460c343e887e30fb21f3416c85bb1b520cce3968286818b132405b806306661a1c3478881115a055406287ff10350cce1a280b71c0e021c3f242cf810e22020a2c3fb00c60fdc26884cb08a60512136c3730d220e9205bc33300c6018404687dd016e09b426387bd02a60dec1678371073a04fc1a38335058a1f243e8825103be1f2a263c467016e0ccc1cd83fb07ee38841b984ca88cf018c0a0846684db018404683330c160fec1f987bf048f12b425240b78666018404687dd0c160fec03183f70fa619f405b826d02ba091c35081410f7a1184265433380c20ccc262852f0a22131c29883a300c2023470e87be8a6301840a5808d0f79131e26383fb0a5e0f0c1fb85110a620e941b9845d09a914c6288834505d202ba297c4c706f5144619980610a221312252c06300c212945e5810b1949144634f84c980c202343ef42fd85160bf2263c063028213c4199806106a2131604687d287270ad4158813e86a3018c1a8433380c213141a2867107260ccc04687e687270e4c1bd44c58726018c1bd84f10281129607e810117e90e7e3d887ae87270e7c1c1806300c2049c1af84a50cd602341348265024a0c3405187cd0fb20b342e282870e5a0e4a252c3450cf6049c030808d1c3609a21cfc4ed073e119e1e1837b80c20dea1e1c0630786329c0958c548787018c097813518690e7e031806106660504277808d068a19c43f3434d88fa04dc072434580c20234123431d80ce0b4600180e4848f316c56c8ad500c60c743e1834d068a1f2c123824504920e7c3df833302821f9c25984c50ca21f6c3d787b50f621e7c395871b07861ef405982ad05be0b443f18e2d0f990f0e03180b9014604fc3e6837706e21f446d487d2873f018c655806101fa2ff21a2c31d0f86018c1a2431d80c60c721bdc08d0f850d360318e07069a1f4c1a8c371074a0ad409f434d9c0e0d4462d87bf00c605042598ad919560fec1fb80b70fce132c1b080c1027e0ddc1bd87d10f960bec17b824903be192c68f87c90f5e0d343d887cd0e5636a21bec6bf00cd0d966de86be86a3018c655806117fa0fec1f980fb020a12a469e434586f60944162813e86830ea420d8039077e01f419bc7370f321b3a18eccab0256316a182c76f0f421d1a179c20305bb106c01c806b0503370403e427b8e5e1cc43d640b780c6007c00b83f704da0504264837f027e02dc3ee815d0f7909b63e181550fb909a63e181510f79098e00b81b581aa01620bac79f0e210316456815d0fed021e41b80af036a021c030826302ea09a406284650fa909a6031814109ea1294132417584fa09e40ba42658f7e0a043e1426384f602320bac01d02ea0e8a0dac0af010e06d443e806304c613b4252814104ca1ff2131c269015e021c0da887d1126018c030812504c60c341a8845d10be227416685c5050e10cc38986ad0eae10fa134c0af010e06d443e801d0ffa029c23388b90cea22f43448265829a205a0dac1b505ba0e8a0dac27d003a05d61a280aa818b13b41314087815e06d404382690189021e0da8087015e0ba413685cd029222e40ba834506960ff41fb801d0bba17f41b98665137209942c481a9114611443fa80a484cb0694132825084db021c0da80af06920d1400f819905d209b40ea82dd84ee1f7a136c3fd07ee0afc16381a5035216244dc81751c5622e20dac087036a0d141a480af04f20ba400f826d0ace0664137c1d5057e0e92136c0af036a09e42cf41b5815e09b40da82bf05620b7413742ed88a213320dac2f3015e09a40da85fd0bba198c0578269036a160c13682ed0ace167a179c0af04da0b7613d82dc85db0bb433f88790a5221ea176c8a50a52229a137c0af04de021c00f81d50b3e159c155c2a7033109b6057826905da06d41558851060a09b40ef884304df15ac137859e85db02bc134808705d209e419b834910da210c1d2836f0db10aae1be8585034a095a043c0af010e0a4417185cf0556063c70b426d90da219433f8866810f02bc04382698bb60bc4715422d86fa1622062c8a9117219fc43e4087810e02bc45488b90cfe05d443e82e906e60e82043c0631c0202bc116826d010e09a413782ed05e619fc062886685e7219442481df10790bb643682f310a109ce15f82b103b5021e11680af04da09cc03080870fc60b763ee867f0fa509ce00e80d5015109b6174837304f20e7a116c0af036a09e41d141b585ba37ea0bac8a90ce622f20b9c5db05e217b20a4c5db0bd90316714883e815f02bc0ba867f0ce606d40b980c500c208b41368149107614e444783df011209ca0a4c2eb06e605241a583a084db20d445e85e308be) (ReplayFast.packedGroup 6 0x26e23c7c063136d07762ef81dc81eb018c07a40f180c603c207bc06301ed03e603180f886170a4c185430985260c22334c5dd0cd103ce03180f280ef018403b407180c201c2292c5df0a4914862ef85208ce7177c6d645238bbe148a293c5df0a4d01d6030807488b3178422c45ab8b5619ca057c66b015d1c0603087008ee71e3c3b94833880220c628783b4905f10941ff47f7890a1fda416c501032920ae1ec84c69053100425442ed88460bb2413c3ed07ea12a23c8c7750f21209620083b4904319242bf481f8a0a158a40ec401102b0f7c1d746c18f461b0440d403b8076205240dc20300d1205601e82ca9023080c036480d804a203235ec7290d792036402880b8e921fbc033480987a210b2402c3d30859200e2ff88018b9a18f23ffc61909411ff6019866c8ff713c435247f9855a168c6e987188fef120c2da476b8ed6105c20c8d928e1b042438647f58dfa1b8238fc2ad0e621c7a3b3c2f712751b763d186dc893b12743b347f3838e013a3f8c6b50fdf1e8c36047ed831a075a3f5c0250a211fa601287958f2a019a34ac0630d291f9e30c855e8fcb00940e380691bde0982338c0250ce11f8e1b8839d056a050a365c3e307c2186436547d389d21282385c7290e151e5636087a30d6a14423c3c4ed09511b2e365855e8a23071c6f6416382c6103c20d851118bd1e163ca85a28a23058c2078511083631e2348c691133d1c96074800f03d514463e9851102c6106c20783e3041a0e1c63a8619021a157c3c2878f0e4a0cbc19682990f0e1f7e088809b01551e1e20d840f0f0d1f7607f810d19891f6617b8b548fa714440b1841b081e0f8c5de8c750bda31e2288c1630836105c2078c7709da14423c3c2f718751c3607f8bd08a23058c20d8417081e0f8c3868511081231dc63c8c7d090208341c386130abe1e143c787250f0e03ec2544787882e103c20d8c770902102419682f71876046425445118836103c1f18bbd18f231f410786130a221a62386c1630836103c63c81630836105c20787870e1a31da3c3c3e3041a1f4c2af87870eea1b1c0b1841b081e1a645de47d382c6106c20b840f0c161f6420487d318ed1f6e280855c8fb3058c200860b041a105c20783e30fa6306c34c86c70eea1e1c2ae87d58a020ed23e9c481094d1f4638487488f071e0c3d1874882c7058c6a3841518b9014620084a6809f0144000804e860f0a4c18346b78caa1ada3d6c7510dd71ca437545538aaa154c2da416382c61eb43e887d28db70f5c36d47d39ae218646b647d182c61eb420a8c6f0c3231aa3e6c38702c11bee37d866501cd1eb63d687bd8f6235bc20f8c688f73071c5c747b1882a104463647af87be0ec23d6c40102c6182c24087af1ae2184c3d68d748f5f10546378415090210040b1860b0c2631cc3d6c4ef094d1dae3aa8d73083a35ba3aac4130822360233fce190ea9058e0b1867f1a8d1da611d807a8e8b07dc2af472f80c60ffa396cdcf0f051cae32f84d08e3b08ec48447178caa162a301c603060d19fe0f981630cfe08ec634467f870e0f8c12f87050f461e0c33f47158476097a36cc2a501511b266f587808cff157c6b843898e521b220b1c3e3082a19fc1c48c6f18ba058c2af4329820601aa0b1c7870eea1b1c3c2878f0ed21c943c187a30dce10542088c6d024e0e1c36c8c6b09021a645dd80610e2a03ec07f8c3901361c3407b8c7305ea13ac19481630532031c0524715882a1e143c787690db231ac3c387750d8e1a645dd841118da0e1c3c187a30dce049c0b084eb0e1a31ca388c3e101fa0c72386c4810812047c27784a88dd31e3c37446f78dee1e8438147098f461d9a1c4c415082619fc208840d07c60e246388c6f18da31cc62e869f0abe31ac3c2878f0ed21b661f086d88dbf0bdc49f46db838e013236cc4e70d611b2e3c28de509411ade27884d08d3f120432a84ef09a119fe0f981f71a990e261f1869f0abe105462e8389082a104463687850f1e1da43c187a30f7210341f084eb0d06191c33f86b118d519fe240867e8d63043425046af87ae10c2356c1c704c11aae031809b136d19f6012867c8d430e4412f469f882a31ba34cc10900d51a5604d848d01e51a464ed806f128d1a2601280688d0f10c413084c90e9d19fe27684d08cfb0f8c2fe46798bc2177426a46758bc217742654673857616c4291467180ce1afc36087a10f461b6c35a80e500120132337c4eb1b4119b6012804c8ccf080c03546658f1e1b7a331c121095519862ca858a8ca3114426546218c4218b42da464b807e0f6c1e44641837e37d218ec7810f0e1e843ba86db0d8e0c722fec51100d117b630c85ec8bdf026c05345ed842e043c2af85e39b6e01aa2e7c55f0b5b119c3b5458587e614c614b8295004514be03385119b6e157a269c025038e37ca267c60b0abd13263ba8708898f10041d744c589ce10c2252cdb70ab9119e3ba87868787101403b439b89a60fd4267437b8136008a1afc3df07650d4617881da867f05a46da427d8d961e8435942698e8a0faa132c0690856091e36487290ea105161348808818b1e6435b40b7816e381c3f28247018a0d2c0a283a2848f099470380c5048e09f40a2c33f018a1a2c0a28466848f0cfc05b83fb07e6091c400433f9c0e02dc3f282651c0e031434c827d86a21f0a134c80703be))) (q (q (ReplayFast.packedGroup 6 0xb2c2e880d701510bee6de8dbf18021cbc6a9810b10ae351c1ec8adf15c632bc092847b0256039c0728009012a01f4713807b084235541b18d5908a21dac01f80410112234c464824505f6112c09f87610ebe197c1b8871f0f6e2364468838f0c9d252e23d812b1112039243fc0d30075215e6ab8e430072106c1d48c010e5e354c0858ae115ca21fc002802500522e0c67580d5102a38c41f78019014e02a409282a50076372407c8127027a01f46aa854510ae1b3243fcd571c8600e420d8c010e5e354c0858e1d00ce32bc36386bf08ce36fc399883700fa389c0938d55091a252c04d887f01f1392e2a9887a90ff035411b8ae115ca20541f683f1076602a42808e4b08860f0428985191ab2080c2c785630caa21fa725c5d1099a11bc26a84f102e60b9c1bc8e4980760172723ce3119d5252e600872f1aa600e408580670d7e36fc713841b00fa04cc09888371c862e0c04480670d86031435f873315be2b8c1ea894a9c8b035c06882ca92970ef41df804b1c8a252a721cc010e5e354c0858e429b930bd42a2820303d637240354e458bd20684065871f0ec1390e1e7803908360f7c5c18847004a1b1c35f86c308ce1ccc06283bf1bda14b4720c2031b9938fe6dc80809c7b051c06880a69c77049c03e4e3982be38de37486d09c6b36fc7134e33822a17ba718c05900ba07340464e2b819e0b2a714c0430595389e20f813500f9388e04d8e2181aa029a70fc44d08711cbe39784c69c3b00e420d812b01fa386e03e8dc100cd1cbe1ec872e9c3309240404e17880e18d42574dc58a9a21ee031887a937312bc07b860386ee180a397c72f1a8e30046e28d57079e00e420d840715c22b9441289b90a0e142c36787f70e6e12bc1de8623088622ee6e585b491431434450472f980237146ab8d470e5e1afc45d4dcf838637b245dc0fb00ce225c45d472f8072106c2038dbf106e01f46e78249025604d46ac8caf1aaa1534213872e9b8b3714708c3d91a8d381e016804a9b8b371420d83a90a8a080c2008e070d9a0b3c39d8473104a12bc28088869c0f00e420d89b99b9e01f4093812b1371371607d80390836080c03586bf1b7e01f40958115195d1fe611d81691b890be617c82fb0ff137ee205822900ed20be2a6882e9bf3081c0344df7883e04dc0404df5840e06fc19f4df385c6384a6f7c3bf046e144c2c44de983f6218e2a3816910c537761c482689b5b36b40bd4dd388060ffa45ac4031169373e24084871aaa32bc460c41f1181372e04e84389b8f106c28c82491b630efc19b88369b5b0a640564da98d121fc43364da18fde329e0fa8068986b002c6da45658806141c28587f7095e15941ff4ad9891e16d256ac207136f26dc3f549db83ea1a224dcc849195d230e46180669143153410e88a0936f1fc434448c38d86031402548c1826e01f245fc50d104922f617881d4917700a4675479f8d8e1afc37e8dbf0f3d22e6005807e916f100c1ed88b58a1a0ec2459c24f0b1522c63cb88af8d9a22b63f7806a8cd31afc036460586f2181433448ab847a134a454c4fb0a45229e210883a909f106442748a59b92079a451c54d1143164c2b848658842219244fc47b01d1227623a849e91370e24033482d82ce20b244cc4030a160ed244bc403112b14341da4893801601ea448c21b00e1223e1ed803f00b1132e32a84ca817f02ec05f8022911b36fc03e48898cca1b4403e48878c161582442c0831b72079a441c4090769220600c805890ff18446ad487d82d2079a43dc4271bb921e601f802290ef18442af487383ee21ca43ac451078921ce11d88730d9a01fa439c6f90a8a08ec39d801303cd21c62a2873a90df029c2e8819105ca384a436c7190f0121ae0f388698dfe09a2433c40500e521960168de090c709240f3486188f6039a42fc55f10bb0fa4250485b8a12143c2da4859807e0f6c02d48519b7a11ec42880e490af11d439d4855855a1ed2429cdbd08f603a4428c0110e31213e28c83be909b1e4439c484b85ea07aa424c09b01e5211e5c18845804a019a421c5450e312106016807c907f083c344483d884a0f1a41dc02d1073092403f480d805a01fa13dc27b0c3920262a28805847607a23ddc60506f20c1a3d4c243106d1e9e09b834d0f47002403e47a1804202920e8c541048615fa0e5c1cb03a20b2a3cfc07f0016079a3cccdbf0f2f08ec41b478b805a1e1611d807e8eff103c406477d881e20223bdc40f10091cae213872a8ef307c4706476b88461dfa3aac0611bf1111e2ec84468bd317646d845d38ba617a2224c5d90891193e2ea864e8c9b175432643c187520f021dfc3a9077d0a8e14482a2853b0a2414e42a185120a821dec3a907791cc61ae8da88c070a4c30147298ed6103c3aa469f884e1a7a390c7310e410ab63cf82ac8dff1ca437f46f58e521bd2371c7290dc51b5639486d48e771e8c39d46ef8f461bba3afc7790ebd1d5e3bc87568eeb1ea43c2447f8f5211fa3b7c7a90f4d13e63ba84f88ec71dd43dd47278eea1c9a3a1c7990ef91cde3cc87368e331e8438c40158f4200523a0c7a10f151cfe3d0876e8b471e5c2d144f98ef613e223fc76308fd0fae3a083ea8e7b1cfc1f5473b8e7a0faa38dc74307d51c6639d83ea855b1c6c15646a78e320ab200ac6a7002920de20d8dc6878701841e148358bba) (ReplayFast.packedGroup 6 0x4ac42887468193140420780330192009c0e181691b9e1ad435980c50dde36fc3a5817f03023a940f7829900ee1f7c08f8eaa8193103c1d48501019233642868d1b0a8a1dec3a482cf0e7615740f78077023e044445040c9806614040648003019629bc20783a901f6047c0888a4309ce3a943a487471b7e1ccc1df83bd0bae145c74b86dd08f61d6c09480e4819700cc20783a90a8a1dec3a48747059e1cec6df87330aba156c239884f03de01dc08f81111d5611ec23a8611186e32dc6598cb900fa109c2788655024e1342064c0cb019229be1e18223043633c2064c033081e0ea407d811f0222290c2738ea50e921d1c3a58dbf0e6603141df83bd0096175c28b80c90eb611ec74b475b8e121cec24f84a10a961704219843f0ea61d6c3c984471c4e29ba065c033081e0ea42a28e870ef607bc3a487470e9601dc384873b1b7e1ccc06280fb023e04441df8ded0096175c755847b186e2a3c0654eab99623a9c6304ea98e8e36fc4204ea383fa3a8a753c12b00f93a96273842a9d471514282855d1aae1bd637a87888e7b213c2a0873c8d7b009c6e7877d0b7f1af43a844f7881e0ea42a2877d0e921d1c167873b1b7e1ccc2af855d00fa389c1df83bd0b7e17d427b8131086a375a743c5451d0d3a2632a839a9d0f00cc207877d0e921d1c3a582cf0e6603142ae8e89077d228664f847b1a2d143e1da850f079e0bec7438bef17fe2c9c603850d17be009c4504e87876a0bec7438b81171214345b08e91805207ec7484ea18fde3a763a4877c9d0f0ed42808e9d1d0d3a7e0fd833e9d3b0ed401980250efe1df407d80fd0e9603146e7804b018e029c04d8e97996a14346484e879a9a14346748169038607ec6da4e4b8c5e129a5e6c7370e952286019840f085a1d1c3a58733018a213c6e78c0911422f7a521cd5f0a1a33b2287c2fb076a14042878e971d1a2ffa287c3cf04062ffc59383a9081e15140fe803317be1df428787490e8e1cec6df873308e6213c7438bb91482290c03e8e27025630145e68e4b0136387a74dc5450aba119c74cc74f08593a5e7468b810a8a3a560128db78aba36dc0344e93804a3a463be8e8f848e01a2746c77d0e920b3c6e64e8b88f61cea744c52d1bd93a1e1018c089d0b36fc3814e83883e04d40404e81847636fc6f58de11cff002c7314b8380320172401c48d028d0bee17d88031cd22e0a73ec085112139ee0c880ac90070bec20288029cf307dc016880904761bf4369807a9cef15342c54ceb883e11f471386d504d1200e02382fb100603ec4338ceb011d39d60138dcf0d6a1bbc6abc16902fd351e232882899d737246a382fb100603ec1e1821b19d605a41118d5703de39b60e18e6c9ce705fc005804c9ce310141da4e6f818e02a2736c0270a0a373c6e8cdd102fd39ae2808dae9cd3101440a4d5989f616d26aac48b091239426a9c1f71b9932be01c841b00f91cf639b873c90070bec202880298bf11541e34ae58ab21282570c481023e1e1a401cc5f10063554570881517052b8617d83b515c232bc088886f81361f7c43783c295c337246a383a9083e04d442086cf018a1b3436e834d08fa000c6e78ceb076a14344388d569007205462f8ae105f6023c039811110052b8617d806115c2044404d848d10ce0f0c42480f7010a07bc10d8223024e04f417a8b8319d6355c183854502d2181c0f583ff0dfa1034369884095c32054401ccaf1b922e0c016812b05f601845708ae51a8e0ea41ea841b10821b3436780c50e6e213c6ac84271006354c23d894b0e76000c29f8dcf07fe33ac245848906f1200e0308481023e200a733c4bd08860f1a732c2430101398e2a281f703cd39862a281e69cbf03dc30180f29cbb00fc1ee876a9bc310846f04e5b8d9e1cdc4274e59849220da291c4510a460f3272bc37701ed39560428e53844601d2247c491091e3946283850b0b69393e3598733109d39363db8e271c8f1b543b64e43824e0202718c12b08420204715c57d1c2b1e44369480387fe20a41da84af09e615944014e11825621026e4c3d9075d300641280a7015617440698e1295c713b42534adf824e2122468c5410ab9036606c8e2a913b107438c48578a5a0972423c3b300ba063c05647b789ba22723afc1150e5f026c07b472187fe03dc303830688af1ad43f788448873027422b84388307024c00780ab0532060a0c4c1890045168e101855c85fb0bf439085a28db304bc23e80e48cbf13cc25342fb85f6317a06bc0d70db117a62a381e68897100c450437990b60ed217dc2fb06f20e3e1ef844886f330043978d5305f62e0c08588470d7e36fc39986c3018a1b146f2838f0891032e016841b00fa04c406583788893100c1d7438f805a00940858adf15c60f3c025804d0192032c70883799c4e106c41b83bd00fa0674099815306c71c7c3b084470bd211dc24f42fb98021cbc6a9810b10ae351c1ec82fb00ce211c014803f01aa391a17dcc010e5e354c08588571a8e0f6456f8ae30d7e1b146df873f0dd2379417d803f0ed6355420f813509ba11d471384bd097e02040af8161093e00dc01a836b05ae10cc38f876108910bee35f82fb1b7e215c6a383d915c22b945c1802d1c4e355421184510ed60f1400c804300820ecc27d8363027a0b2c06b80a905ce11ba1b1c48d1c3e03e426a83791c2a)) (q (ReplayFast.packedGroup 6 0x373c67a4e4f9d9a35440198fbf05f61acc6df840f0806393c6b5854d1f8232e47538c669f8713842184fc190f6359c7138c669f7f3b341ea8d509f7b38d43a34fbb87ae10aa7dcc41f1ccd3ede1ed83ae9ecb070c1eb80271ec93aa620a8ea91d493a5e2048e969f6b06f40f8802d004e1fe40264777826a107c26e84750eed3ece04d80f89f63105475247f98d6636fc35a86f90ff1370e11d8dc30f093ebe23a889c9f5b0f444274fab87aa213a7d4c40b00ed3e9e04d80f09f4b17dc30e4f2385be3c8a2f1c5e30ac10a762de829c9e7316f479c437586ea162a7a9c5c3050d1f2e11d87ca9c7f1054140c28110891c6e6f58dbd03d207941f4800f01d1193e2108e3f10c515fe210857e86cb11ec7a9836500d512b631984ac8bf717ec3274457804a00b422b804c8b970f5438d42ad9f4a039201ac035006e0ab2173c2e70b96384a0cac41b03290d3e1a784ae9f4b0f8403e4fa38c5e08ca7d0c5970c6215ca7cfc2750b153e7631c85729cb7003403f48b183ea22c22e4c0391cb505ce2e481728eef1ddc25e4f9b8efa1c6c3a34f999d4201aa7cbc23b1d693e5615380a49f27042c0354eb59d6a1df216ac25d05aa097a7c8c1231ee93e3e08c80769f1b05a46ec4df9805237e26d0cda10e9119b620a802d038e19b27c5c6370b693e2608880729f0f08147a34e8590ca090c7424f858f0a3c566df8f149e4f107c7934f8384763e063c28e859d0a09727bfc5531d7d3df66df87471ef70f5c2164769805a1da27bcc4e7085d3dde11280749eeb089403b4f6380660f4c7b1877a9ee710245704f71847609727b7c0030db121d621188748aff15fc03f4f6d8072213a429c2f70a8e214a7acc47b1eb11f463e884a09ed700d4098807c911b2234025457f8da61e442bf4dcf804e373a290c4fb0a411dde3bb86d500f93da636386fd1bd13d9e1eb8f65882a00b42168f638b7e0132336c3d7085a16fc3364f6187a61dec2df87fc9ebf11ec09580e69ebb07ec0344f5b9b7e229a1f3c03307aa393c6f643e587ca00441f38f5905ee1b8437e81ea9eb30bdc08380e89eaf04343e64f55854e064a0b6c1c902da064a7a9c10501c93d466f3806a9e9f13647a6c411085d3d2e30c85410a5d3d2609a8f1e9dbb04cc4204def882610ba38dc41b1db90aa63da864e832b00e46df87331bde01fa0b7c195033605bc15485b487d7151410082f707d61c6c33286fd01d2003c7694f47870e09827a2c47b020203927a1c10d09ba11d43ff4f4183ee15142178eed8f061572733c4750e7e36fc26e8e27026a00ac7334edd8e6636fc01c8edd00fa110c7764f3f80660efa79ec60b0ab53cee10780689c970f8c10a855c8f2b009408587949137128444d876c8b430f643b54441880e392a21dc4410b4210ea79cc2d30ba538a60208e289e6f10141d74e9782323a5a162c2c503b53cd627584309e67040c3d3447181aa11c2798c02101510bae17583a09e5f132438a43ad87b20eb2150c81905413cb66f581e49e57106c76e4f29882a10aa793c13710813c9609080ac9e4716ec2e94f218812048c03b4f1f805a22340264f1d882a01fa78dc02d006629ca78cc291052e02aa78bc63309553c563a3842c8f4f36f46df841f0f4d3c4e3f7874908593c462c88ec09e1f00b401c8b28817b02f40114f0d8cca1b140364ec5805a01ea3d9c5f11d8a18743b7c76f0f653c2e20a8080810700e420d80829b5714746d54f09882a10b2783c1c7037e2daa782c40f08593c0e20a8c4e9e030fe41fa8eff8bbe17742c34efd805a013277dc3d7005a3b0a77cc25f02c63a662648e989def37dc1a6cdbb06993bd62a084130e310a0601682809de710c42ae8ef1879e3bbe28083b28cc319543304eed824e1332775c7a301c93ba61f784f11dc93b9e23a84110e7512c601c83be895712ac1f784b09dcb1144265489383ee08ec12f87050e061be46df88931cc538c61218e309dc703f4107806a9dab1fbc6df8ed500cd3b8601e8250834b016402d81a505dd3b7e32484be9dbb00e41de4edb881601ca76cc247085d3b5e36386d300d23b56000807c9da715140f54ed180660ef272ac40b1ca93b3e0d281d48c03123407a41ab804614c40d582ca8bff17fc30083fe9d9b0f642244ecb86d61932764c4750e353b1e01485051b6d0d0e1a183a09d8b17c4326445d807e0f1c22e80589d871054216875b00fd3b062a685729d7f120421383fe9d7b00a410a80689d7700040334eb9882610b275bc5051b691cf61d4873c9d6b1d6c41b4eb389b210a22c6c6550b193ac6019884f1d5f2f343bd4ead843601da405c10b10163a92725c4f31c953aae29f860b0ae5395e72b88489d2f121c2544e8789de132a66cc11f00ed32de2468c3782222122547ca6f048e3a92537c0251487042c03344cb884e132a446c88d0d65212e37c87ef0a8a080c39d806908e6001442580f68a1f1be43f7854504061cec035806901c200140f544f7824e1a7a065cdc1114d03261e7850f05f603245c08b71081e28445068b3d0072032c1e181ef044613dc5c440cb823e04445c28b511d4a04ac4468746819339c417d80c91a2a032c674802703863a8c6a6822300ee047c0888d49195a3174450c4e702561054754842a8eb71b543a840cb8436143403b8d4d18ba03ec08f81110a8a10546a48cad098a) (ReplayFast.packedGroup 6 0x1fbc6df80c5108a21040a58e0687d711f408183eaa1431d3c75c509f8a82156a446c02d1119427601080aa8f431e847aa4fe584320bea3f8c6890fe2381a2eec2191fc9176e2ed85dd0d49426e20a8e8ea1330bdc43045818c8e160284bc2490f3f1e7c03450958a02158245cc0690d8e1afc37e8dbf11723982767c10f1d9d424e08284568b03144c2c0502182161f4e30887d28bab17542eb857a87570a9c810416b82d60eaa815c115205542462098e8e9b5b002c6d6508f81fa057a570c4dd15c142363198232a117048478b5001882e4002744c4f11d11422624380f89be337c479d5085882642126d0cda10859421e20e9000a10b15042be50838f0610a2840c5e10bba0e6a83fc20d0c32158a83ec5190a7541ee30c8107094120d63458834a0f3070c6ab50778a823eba836c0ff20721b9c36e906ca0eb150420c8718a0e7150420c873aa0e31d242624f7f88ea21c2315c62b1efd181e3038308a0df03fc836c2f71ff941ae7b98d3ea0d3027470f5067823e12a2267ccd920aa07bc267506582ba0982831c20d1e8d1d162a28744a0c3040436c505f83de336282ec44d0995265e17b80ff132d416e7b98baca0b3083430c885f821a217a82bc65b0c114156204811f095d39be1c3823d03e6097a397c1110e5d0a960498e6e81a7034c152505388f63bd2828cdeb1cc5413e37c8e60a09b0a4414a8196a0970a5c14880a8a093000c7a247fb8caa1fea823c225019d07760ee89668a6b14d44b440cf823a01c204cc0cf0132029a822c519203d410e0f98f46839f073c0e482caa083044c07b503f8a02354a152c2a5014927c628c89f0a07304bc81c503d8a8a07f443e481990323ce281dc47b20451c6e0f9871aa03f151c80f5029839e40a2792c2a71e4940e607f87cc937308343f3449f88f6127a3efc5451aae1bd42b041838dba1bbc0c186d8869f1f7c0888409090e33641a789b8a06f0894153811d06b5127e080849ea06b13cc74b4f8f88123e3a819c39109c60582818cfc70eca3d0a817c47b1ef23bd43a3502d89da10242408123095140ae24384aea0530a940c95027825e11f425e45cf9e8618642e75025859e1c12811c0ff07d51c6e1c380ff05ee097c38d8702a043026c08980a481eb046424380f49f6712347d9501f847a15f280ec3710739406e0888fa6a0330e4413050179dda3d3280ac4ab0c561fda3afc4870ebd404e274901187160582807cfb30249403623d8105094115ce1f783f90ae5402e23d847516b14026209840f172d3a3e747842ca00f177c1e6500584423e722f4c1690bd11ede08587b6a007101c2b783f9094d400623e8718913b11d42a3889c9fff104c2078d7a9ffb11f409780e69ff70a44149835a9ff30a5c14980f6817702ec05c80a48cdf138433744df89be10aa56fc11315bd3fde04d81131feb0a9c0554f4d89c23d327f9c4131ef13fc61e7876a9fdf1d247a74fed89c2104476c4feb8dfe1d427f4ced900cd3f9e2e88e129ebf178406082ca904310744104f4b89ae10c27a4c2471ef115e61f1857890a7041c4294ecf842e3d2a4a5c10112951fe60f887f88c9f09243274365820a0d92764c41f1e913ac61eb8eb088bb0f7422e4ec7842a3b1a437c86f1ce120262088ec88a47108c29144f982023d7a1f2c01307c90ca610b832886870b841a142f185e23b3a1d5c3ab09f117ee0fb8808853b0b4c14e44b1883612c21b3c3670bf536ae2128daa9c3f122470f4cd9881233627c8c4091f213f96153819a9fc7151c0f54dbb9bee36ec0754f9d880e3e727f0c249026a193a711c1151c453f6605c81469fa7182c2574fcf88ea12f22bcc47509b215e47a78305097d136e26d8ede8ce70a3c145889e845b08b42c344fb89f619ca6b4c3dd1c1d359e3a48f089ac302146adc4050ea91aae08a86aa9aa312147284c67881e0f4c79f4ae389022b8a605c487023612ba3f9c7f31ab52e3606c805c8fe7319c20a87f3171a20746b084e71816354472e8d671ad23de2605c3d118153f361078cf59ef2091c7c94c0b9fb2302c7e98d611f9e1d243f78cf51f9a3e4a67acfd91816042c3f780670052225c67a4fdd879e10b27ecc7f31cd22e326b4c1351ad11e663cc87469fa71fcc40e8b8c9d67108c1ff4e7f8e8e36fc3a486f9047639fc3c24d6b882a1d247bc4d699ad211d420a87490e8e36fc39f807d010212f425f802b001a00e42218ee71aa215e41e384251ad535a620a87f3171a0f3c21587471b7e01f401c83dd1aa1347e2088eb2997300b47134ae188ea12824dcc409023e026c24389b9186d1fce17d83d71fb22b8465c82fb1ad2319c01687f30d6603146df874b1c4e10ac7528d6709ae3f4c6b0848d10511fce6b487f31a3e319c0168fd915c232e47ee84050096009c67a8fdf82223ab23f9cfd915c232e47ee82fb085a1d2c06287f29fbb35a47edc0c70bdf04442f74fd985f610546334ae195c21d1c6df8e1118cd3f5e2808f409fab14044124ae185f635a4202842b09c2139c6b38ae11ac13f4e08c84e71ac13f46776877a9f7f0f5c4a74e4f804e3efa71ace350d7d35a67278d691816009440d82fb07ae1fbc3a48fcf9e12319a7e6c2031ad13f2e36087489f93080c7494fc7875211d420b87189f8b0f5439e4fbf83863a8a727cecd1aa2393c7e0850d1f7d3f0620183b49f7f)))) (q (q (q (ReplayFast.packedGroup 6 0x21e643c81788cc7389c03e8663144121e615d82bd1caa018429888790089230e14982971532187458b487988163722417c1cd21751eae2a28fd08f3b0a4414b8025015202ac06380fb11851d9e31c8ffa8e63101c417467b8fde41c21f2c0fd1fda21121a5c20107c905e605b8531016e19ec3468a0906962b340bc84d7005629b47138dbf0e8e0f5c794468d852a0a5c43c467b958219ec1e9868c8cf72b0433d868d84f6282233dc2930cf62b2c3af8a8d068e28fc07e877e8cf71a34536434b8cf628241a58acb14da0f5c346c41505262a3c7548a3f024e04ac80d8a8c8cf7242c1e8840f06962b2c5368ea50ea20a4c14b86d50dc61e8c6578a8d0cc7049c30ec48d01f10d2e2768178868f047c78c431382362652188cf37011909ee06a904a80a7014c298417985720abc188831302f20e741d2827b09ce13843318aca8667170c7d2427b85720abc1d2866b073a0c3451f8293052224ec499827b12c617dc2e1834b068e244c19985570c361eac0ba81fb05450d2e46a810b01fa2b2c4ca8a8c86672b3c101891284f718cc1a58acb021623520bcc313147e0c443b38abd0c3a09ec56584e702162354199896306a6244c0bc867b15ae18c41018ace8cf716bc2d3866b0c76159c4af417984f62b2c2738311062628fc08588d50ece2af430e833312c60d4c489829112660a544ad817903322a92199c29112660b34149893b0b4e0abc199867b0e610cce2e1833284f70c443b3861d157a0a4c14884930d1a24ec499879d0bee170c486827b0e6124362d382af0cf719ac33d814912c11e764b186330c72167c4af468d957a13ac2708ad70cc72b3431984810cc5187655e8293052224e4497894109d6139c2708ad7159618cc4a385f70b8618743d587a50f3a0e7c79c8367128a252434689428ecf0c4c188829305220c343b38939125e250418b831b09d6139c487894715ae3e8c565490b9cba2b023b3c311062628fc3b384e715961384566848107162b5c186829308822b3c10b890b04662432485cacf062628fc10b8311061a0a44187823312151d9e149829112760c3c4994313862216bc2d382b9055e0a4c4e8839d157a1c0456584e70626190c76d81110ece2a324e8c311133b04744334311862202344ce808e939f08ac7d4499d85220a5c08e90c8932b121c7fc431f89021102188c31109ce2b2c2708acd1ee60232189c29305220c4c18f89eb061e279a18fc29305220c5419189e286270a4c14889e513d20c6c4f64311957a0ae4157839d05260a4418889e513d20c6418b899d22622752188c29305220c444f18321063e266489889d086230a4418783130622273c4ca913180de0232172c0a705ca02aa897c0fd1979421e07e9086a25b003477a48878a02221c253512b8dca057a843cdbd210e004436c504181360c0482051298c660bea893c2170ac144967a48a6ea247138461147538f261d4c21f512182be3f3c39f86e4a23f363c26e8d94a23b00941eb90908f4303143d0511b8c2a0e2c3415119894a01aa39ccd471c6515ee2bd8738a22f0f3c22451158806048431c88250aca1ff61fa84ae8f43009415380330ffa012c0db80c70f4120262338808a2273b9c3a48d1ea143234423390a08b4714042d150ab9f5642ac53740a18142387a848c2032121400e279862f200535462808f3c8b2f13cc2cb862f0882400c2418d509f5700cc7d551118a0a2342887c2f501f13f8e0fc8fe29ca7102c729510d813641027f1c2f71fc5442e23d81010fa53f1601984191f890f9e01381c307cd437630990dca213003c0f6510780d21b0c0628dcea20b03ec42ac09b10950e161c28854a2070f4481151018222219a811c1fd204543fe40e8d10a04715142828eed08510f9623d83e5204543f62828cf8a1f70f7c0da4f0583f63c1287cc4eb085d03661ef80d89e0b0f442098e8f0002213e7828bcd109d036606c8058a0fb0f4483e4fe382d23f8a87bc78311a1033e10f80cea1eb07f46ab50a584024292879c7f501c528d651a8a33059543c60fc8bfea1df07e417d50ed8826104461650d38216434a875c1fb157115ee3c8857a817302e40a14f8b8c4e3e2a337c4e70cdd43a62748d88a1cf3b640344b6184062d82872c10b02123182871c10b01fa2d5a870c10b1565437e07180e7001e0fa40f54cb581fa042465a50dd87160cb2868c80301ed359e3f78d6696c307fc86847a382561e8c7a243358212042c6af41af866a03e20d5c1ab035e0b2a159c1ff16c10ac615982b0a1b707fc17d5099820a1e9a70bc12b21310ac615882569177101c70b84af0c4622ea86cc3e107c61c9286bca7314ea16d286ac4131911434e07e8cd0a1a307ec67850cf82563d1219ec33d015543360fd8d0ea19703541d550c981aa0292863c4eb175543160a7815911192d860fd8b609dbf108423e81371dbd430e09a8caea17336fc85c50c1839a35a601f8d6890ff016c43f805e8e5704f439550bf86e6162a85bc10905f5093612690b6a17b044c424428587320a1285dc291052a064a85cc6ab024e32ba85bc24f059542d6084810b170942ce09590a48c071aac3af8603205542c627884caa15f01a43f787490d7e36fc20a87f11082054c79450ad82d23b4a855c7330d7d42a610c8f54a14f026c06b50a585ee3b4c00780e2a14710543a487470e96) (ReplayFast.packedGroup 6 0x26f44d98569137505e6114894480f305e412b8079150206641fe8a2d010a256c53583570e921be46fe821f14e244040f78a6905ee42b21abc5b10b66169c2d783570efa435a1fec0790b6216cc2d385af03320d5c86b83fd1d39148e2078f79103a29ea1fec0790b6216cc2d385af03320d5c86b840f07522a043f78ebd14d620bc0f7850f07f90d5e1ab8a80899701843464357807e14c413b83db0b0a018c51683b114d214042a2820301fa44620ccc07903322a0213bc0610a6106664ff83d7099628b42028523052a0a447278a6b0eaa086c85d819904ee14041ab452388ce1d3c262834714f50d5e2a28293052215742ad82010c160d5c53844cb93fe009410180690fde1d24265840f14e60f5c262882b14f5132e4ff82758406038601283d71d1d01e620a80e100f204ac07e8e3f04ea132c1e786630a46019c0008003098e252c50e466383de20bc33182031571198e10a90ea899710540708079025603f43e1827503de38fc15c82bd01b604fc0328fb109960edc70e80290cc620bc40e8ab28cc70aec15e8089008a1a62265c6630112132c50a47c38e923b543a346639f62203c40e8af484eb038403c80fd00d6105409586bf1b7e01f401582b9057a036c09f8295052e198c34c8275102e008a34cc7c30a61198e40385308a4701e409580e101fa1afc20a8dbf00fa00ac65787a71c7e0ae415e80db027e01940448a1514423fc4265c3d911cd01e607080790072132c3318523004a0f4c85745238a4628021fec3fd00d603ec401466381c201e426580390a460ff43f7881d0e922a641e88fb08a47105440180fb00d61afc3f78dbf0e9201f4713812707ee3de446144cb80f203840f781450406289441790ea828b105401283d32146359c21590c5108901e60708079028a2a7c50084c384061a620a2c07901c210542d882bb05720af440180fb09861afc3f78dbf0e9205141018699142a198c0158813028e03bc4a48a1d08a21dac29184ed09960f3c79a8a2890270fdc7bc8a1c8cc70a4c14b86628d33009430ec3d7215d0516512802d1c7e389c0938144898703ec422806b144a044c10b8a0e80f3038403c86bf07fa018c40180fb00ce01ac01481ef0d1a20bc55643fd953e3af4544882f043207bc34c8a9080f3207403c43f785260a5c84440799b7e1054149829700f201f4713812712c625ec72e8a9c828b0a4c14b8a9f0c3a2c6a03cc97300f225ec54f40798056002c6f580e1082a0ae415e82930a620f6c1fb806307fa0f1c09f8a990406398412484e71cce08dc03c8aa310262a740a287c309863e7a4bdc0630d1925ce0158a9311df018c29840e181c239a447749639526187457b495b843620ba486c5011ce123be070806105760af429880450ecf10146e440e181c20a4c519890d0ebe018c20a8a5511de10546578841148e1a344fc40e1882a03843b38a551227258420a88788ecf0ae415e80db027e018409584150b5e169c14a829305220a5c489808511c62384011802b00fa36fc3a38949019e190c3b38ae6929310547bc4913825610544a48a1d09ce04044b086e51226057a4a4c12b082a3df442048ef9b7e21e63a38f788f3b0f5c4504767863623ba070c34701c10f96042870081c30ae415e80db027e04ac1498a5d01c2290413d82f70112238a176c7471bdd038615c82bd01b604fc095841505260bb413d808913f21f14471884101c20e0e43886cc85db048415c82bd01b604fc09588c901120bb413a897a85db20bc4b981fd1471095e0bc88790f3a09ec1768a2d0256105415c82bd0576036c09f8293011227e43e288e310820bdc36a8a41044223740f181df11be095c2a685931f3a295423d826885db0ae415e80db027e0e0c3b3827b13fe0f9453f848112920f4c53984ed05d9252607e827b13fe211436180c507ca29fc240802509da0bb478d89130095203e01f853107b6203a3b3c38301fa0ae415e80db027e105409589490ece07bc110806b0d7e36fc6de87a7195e01f400480e305ee2ba472e8adc8ecf20bc095841501fa0a4c3b386bf1b7e020403e823700560514298476780ce01ac01481ff155204843b3494981fa04ac71f838305720af406d813f0526022446488e305ee0484507438381fa0e0c20a812b1c7e256c03389490d7e28744b0cdbf1b7a1e8a4adc001000600a44a58ab3043a25124a4c41501fa387403386bf1b7e36f43d387a3162e397457a438381b629ec78c812504420e0c13d89fe8707139c07e8293052229bc36286e91bca4034305835707060594489c0c720951e7643c879d02f124360938293052e28b4519813501f2123452d480385720af4149829701e2200c7fc47f1843a20ba3cec2bb05720abc15e82930f3a1d7c51a8a691226225c8258a89018e00a40fd87f11219244e1e784c6921b09ec500479da22e1e7448689ff14d229ec51680630d1a29cc2078ea50e921fbc7c981ef03f620bc535490d921a244c1c78a1c922710547d8810b0e921d1c3f78dbf00ce01ac000802903de389c03e81271226251614a82910a1a0662489c29315123ecc55b490d882a0a4c5198a5500c63ec42988747005636fc713807d14b6242e0938fb28f3b2434016890b0f3a2952485c41505263aa4547890a921b29a453d8a2d08062a3c2098411150a371453f490b9466049c09a8fb314b5)) (q (ReplayFast.packedGroup 6 0x139c7bc87490e120b3c82c45f7845618c478845f1841e3e4c36386c508ce379443b83e9204117a60fb823b10ee409435045d3820a21122e1c98900de241a2dcc02500d916ce08b8f748b5f04ac65745ab80d61b1c36284671bca169e42e85608a9f048404d833d0ebd05ce1ef846f076605cc02f44ff8a9e13fa2c2d04f0d9915ae2008ebe8a5b101c3178f108a47023c6fe450f820a019a286c3d3081e2a3a256c4270d6d0e9627984ac873f07d47c943678dc61bfc392435d8052426a1adceaf18cd037e2a285ec81bb10541a986cd0a8a080c40d806b000a0004003807d01ba037c4348ed286af1fbc20a8203103601ac00380fb10950d4e3f7881b000e143a1a4c029042a3b1c1f18e8e81cb1b74072433383863bf218fceb90e923a3c37c8313800a376214ec41510190a562a684071d7d09ee0fd8da8843b00b43fc8250832f0aec1578945032e08740ed426d8ad2240a0cbc295052214340cb425187ae378a118c2370c8105d66ec823d02931bdc12e4079846223c2029c05300f205d42d9814900f20944540820f04da1d243f7806b1dc603ec4018a6884db09b41288f4d14fe09ec539877b0a4627fa13dc29d0862131413d848114f50a7672e83d713fd09ee26b84eb1dca2a1a136c07904f605d2128c079047605d2113cec30002426a0bac14900a601e40ba81f703ea29720bac05300f209640a4808d05760ae41288909046205c4119830d052224644928175044e19ac136891f0d361a5c49389290b720b4c14e870f0f36174a136c30d00f20964029808d12120a4c48d829112320abc27384e1062624741a4826d125224ac199876f06cd0c4e3818dbf0e0a1fbc029815b02aa01ac7858a2c844f05d438287ef00f2096415d82b904a2014c04682af074a2474113805300f20e440ad806b14c905d603c825900a6023415d82b904a224940ba807904b205242cf422780f20e440a48079163a2a1c0bbc4151cfe10ba0bac07904b20524029808d05760ae4128829112322424119830d046205c4492825f0b3615dc149891b06ba19ac0bb891f0d1e1a6c34b892b124e24a42f8864d053a05d43da41778cd615dc03c825900a60234149891b04be0d7418689090522246415c82bd02b6139c11388cd028e0d4c32a89291256170c3d9414980a601e412c85850b5e05240bb86c70992023413d825d124a24242b485ab124214b4491427b847a15aa113c25f02aa237a0bbc17706ae161403c825900d637e413d80fb01fa0c4c1ad82271511052603c80530aae0d5c18685af029219ac3188591063e15dc0bb858504b20a4c148808d122a24f449a892512d6089c2fb85c314d6186c6fc87a50fde0e7c3a48ecb1e9a25b432a8a7e863f0964046823b124905260a4807904b20ae4157831e829301e412c82b9055e0e942c285a704f61b1c3f784c90e9217a420a866302922a1c27583910862098429c853713b215a44f7466384f61fbc3a485e9082a10342a685af0b0a01e42c58647150e1fbc3a486c70ec6132427583910d0a10c429c82608bd310bc7bc84eb163116c607e88b084f705dc1ab85850b6201e20bbc05300f216bc15c82af04b209ec1d28a65072205da1acc7ad02c105de12c808d02ee28b218fc3a506ae0a4c148863902420d6213dc27b00a616bc03c8259063e16ce11d8a2c863f0234492427b86ae014c2c280790b222984209823d063e29547bc87490df217a451c822704f50c7e1ab805300f21644530823d0b5e096418985b309c20c7c52d45b38b6613bc046891e8b6728cc15c82bd14b6050c09784f3135d16c612c806b1bf203ec870822706b516be15d807904b20ae4128456b84762a121abc0790b620e1c02982590b5e0ae4157839d011a0d5c2b589428b63014c03c8a410b6216cc56e8a71116203ec07e8803152116ce12c82bb05721a3404682510f9629c22d8c053148201e42c28a0f0d121afc6df8a71082a1e2a2d7c07900a616142d7825905760ae404682510e3a29c22d7c07900a6161412c82b9055e0e741c3808d121d161602980790b0a07d40f98a408b0b014c03c85af03e2161451c427b80f2096415d82af052a3d5413d81da8b5f07d403c4585844e2512265c03904763b0a1adc2b9055e0a4c148835506b618c41d243fd92ea01bc46f43199b7240f2029c053023a3c6212bc11d078506660e38f6280a701e4029819900f2014c5078a7102f308ec77d417784762472029c17700f2096415c82af073a16bc2d3838700a605e41ab405380a601e412c808e82f30d1c321405380f20e1c0bb825905720abc1ce82bb05260a441288053150208ec0bc89e113be247418c806f1321014e13b84cb00f20e1c0bb825905720abc1ce802b00c216c42d785a70b66058c0bc881d0c860d5c029806f1b5e200c28082570f0a435c5348a7b075240ea1abc29305220c6e49789390636251a12bc6cd03a70b3c6a9417980c237f4029831082ef05e403c825905720abc1ce82bb02ee2aa40cc8a0f03a606f45388251011e08ec479419989962b747cb8a7082ef05e403c838703e605dc0cc84cb155a3e5c535419980f20e1c0bc825905760abc0e98a05038e06620bbc07903e605e412c82bb055e05dc0e981bf03330a4c14889b3130201bc47b417782f2018412c82bb055e0a440ea81990a0236bc02988f702ee24ba0ccc1f3037e) (ReplayFast.packedGroup 6 0x32aa3c3c0ed078603b40888cab18b615ae20a86971f610d160768d4318b60d1469e856b078603ec08e81110fe632ac30c847b09ce1f447d8456b868a34f462d84151a8603b40f7842d0ad61d2428282cf19ce08943f986191c0515ae0f78c5b082a3a6c6a145259f62316a1a2c0ed01463dcc6a041738a9a109c6e940ed81da2ff40b98d43080620542018bfd01da34f45bf8dc91a6a143469541739a7a05cc5bf8a6f0fde1d2469a832589ce1aba0b9c17319ce028c6a08e5d1a6a34ac1e8834882e705cc2ab80a31a822b5c56d9069102a0d7c72e8d350b3e216c1f683f10a1225d432d858b0b0e06c429241738aae34f408583cf07b634ac69a840f1d4a1d243f7896300d503b60518d410902100407681210f0d03b65fe80ed1a86028c6a08345104a14043f981090ff201ac363846711a235142b5853f0ab903b61a280a31a8234d426383cf15ae2b6c14a9115112e35143f98ce7082600a41088e8e8147316c4ca8d3d1a6a136420881731a5612cc09a84f5064a32ac4d58bfd011a042c71f87c311da23545bf8ea5022603b401f83cf0fe60e8c49d805912820c3c05189329357265469e8d3509b2316c25984f5064a32ac23a8111135604343f989cf1a86151438c87471e9d26ae4ca8d3d1a6a136462d84b309ea0c946558111013623544bcce21011d0c9609a84b301b604043d381410dca1d94476897902c22b84046806f023a26ac19287f29367100c7db49af8886107c0858846932b05cc4158d2a85db3bd4176498987ea15920b9c173079e34d462d8189807224e20b9c1731e6e2ff20b9cd3500ca316c01c808d12720f4c5bf881d01aa05cc0c48d3c93032f3478449759a8a34ac29089748b9317242d7497ba1ee37ba4bac3d113e125ce2a9856a92db07f443149638406350a4adc1111bf5252614882e3059525167068e0a927b035c5b081fd17bd24e67de8fc2925f389c3ad8f4c9237009c0de8dda922f0f6c01f805c90ef07fc43b476f88021dba392c40b0e4921be1d490008f1f044443741d18842074239ec1f11f1917de04d8e568a93102c2fb4439891210e20b5c54902d51c860298b0685f3018c390428b85160be20b7d04d02dd0b9e20c873c81af035c17d418988861dda06bc0d71056357c06b818917120f6c01f8aed15d6397430e841105ce301c3c78303078e110c63288479cce1ddc35f8eba86070fb47db42e78ece035a0c4cc6507ae105406b882b1abe2a3c3b38c0681af062406b8e69180d06266a68b8907a6035c6038405081e062475287471b7e0ebc064879718c9062606b8c071a9a357c48b84e11ee6187206bcd4d124e246c1ef881d00ca03541af80d7024a029c05680190ba201744238df281af0d7c06a83df081e026c05485d101ae33c41738e13005211bc17180670886383c35f802b0e660f441de40d781aa026c054881507de0fcc1af881d1abe103c5768aeb01ae062401d83d118ca3ec43e18127026a03e430e8303125741a442d491b8efe2e223c7c0fb123632d419a8c010f1e20943af806301a602ac1bb803b0311249e07d891b196a0cd405384c7090e351a492c02d1247092478e492181360444246812701e5246e04d8cb4836b0f740da491980721954213858b0b0e08dc2898db0922f100417d83d300660edc02384c7104a03240e384310e963d840628c0704a2013c66c811f19e2031c73d4719883e36fc38c800d1c4d243e1d4907490a30414210812b10a21afc52180010006252a330c4270cc1237e36387ef1173119c3a48ef290ef080c0fa8d1a8c3b21dc6b1838f0c3921de46f8d5d05f6318c20a8f4911be357445c8c051f2622e443b48e788ee375a46fc81d0c3920e600088388d2f1d2434b87469173101440a861c9143102c40a461d8c3a318a434c027037a0132356c40b112913fe28e84fe8c3b187404488b9170e1ab46b1822310d20bec7d4811119b232cc4508d5c9173023c30e46ad8c3a023c12c86ad180a10143b380c90d5a3cdc602485d8e920b3c81f83b48d5b080c5c3885d05f518765c386ad080a30140128c630806358c17d88b90c39230e3f7874907ae3c22356cc63170e0bec43486ad1aca212e75c8f5b0e8d1ab646181ef1bfa301442586ad1a32112c0fd8cee91872e1c17d88c3180a21761eb82fb004a2172461c6ad1a32394c42548b983de37f443bc203180921b60138dd11df9212e4258d6290d30f5c17d484b970e0bec1eb82fb0d5a34645c3884b19de1d5460280250406217684d8c629097393c5c346ad85f62e1c3568c050cda318a356cb87038e37f40f782fb170e09641eb884b07b2352c3bd82fb081e0f5c3a787470e9613246df80c50d5a013c0a8884118c521362a0886d11a1212e6d787ed11f1205e1c887f2902708d448b480f88423992403c203212d1fe610b820b1a851f2e19b8f2a8f6f3db442687b58a32150420c857c8f67121c08a84a88f5b1edc0858e4d0eda00041c48a4289231244820478b8fee22ea3b7c09b022a30042a7c54f18151c9608c822300ed1c7673883c30ada12ba37fd0030a16141c3fb84408def12043c346b7841e08ec45c4601a01e180234cc48d00c63aca115c22b1e411a5e36e8dbf0f451a3e01f83c909f6016a342c11d00e5198e2a089b88c9b00943f7850e8c53122424583f9084e19542c88f110ae2161c3148d588c63))) (q (q (ReplayFast.packedGroup 6 0x9247854a9f87e20eba1d6c40107591cc603184870e611f3671b87cc855b04ac15644df8822137a2c3c1b104d6161a1d8c17308060ec2127c24f0cc121ce20f847510e50aa610782a9048600046f8482387be21fa33fd0290042034a059c433016619fc21f419d833a208a34dc69b1c592a76789806a953338a41e64a95882a3e0a1b4c19d06d12a4e1c9901c8363161c0d8858a93cb105434b842e928b082c06b46b7841e08ec35b8545000a00040f38db90f091de64a289e50ef22fa21a4c34916a919de412867710b5280624285ff095d0d2607d90e302122d445008b5b098e2a4c1a4801d1fea2d32500ca03140218e41fd91149527280c5008825098e100488a8b5b06922d3433b885b0a123e2c24284ae86930f3c1a44a91805207ec546c41521cd2a2676c8df8950f3b6479d433f840e06fc280833e8af714642bd8faa950b1fdc2544a818bc2177c1e24a7f840e3a3a53dc5931d81153e200854e82e735540b94a77823a3dd2539c54503fa1572538c3e90ab529b620581111f1229540474a6b881e0f4c7524a69822e087c1e14a6583f6193a530c4e31dbd297620a807d0eb63ec252dc7090e763aac2504a5584463ea2523c48d01e5265612c8e69132929062a08415040609243cf8005000228247304a3f8a823b1a51cc20f11a21e043c48dbf071237840008f3a946b045424386ab0bee051a519c4bf046e191c2c5484f87a2213a516c20900b128a610481bd1d092896657875b0ef928861a68f268e83071c7b340e581ca1b3233bc09d02423fd228fc7a70ec90f260e38e8484fb010c28f83c88293052439e41d1805a3bf413e8de0806b090c3c0878908ce00d43a0870b0e9e074412f86771bdd1f9e2a282010fcd2866016874713e336fc491490b88a604fa477c54d0b264012471c029220d23764538337866e3eaa417c4e50861074e0e98748862707d41898ca68e2f109c2c887168187068c02e40bd818602f2059c0b30199200e1eb8eb88fe3001403642698a8e1064134468d83863b22328cfb90d7d17e66df8cb88bc715042108268852f092401481fb0f3d03be4f880ef01e3014c13b881d15f603c455787f1105e0734826872103de086428082fb0a8a043c30c85e281e309dc01480f10ca22a52078ca77103a2bec15c82bd05260a5c03180f10d1a03ec5778a430d7e36fc2fc8caf12162bfa328c6510d1a0fcc40a465184ee00a453b8e1d15dd17e66df87a71c4e2a5401588ee83b304d446441979b7e3842077c9f104ee019415c82bd0526014c0448a1914ee17e40cb806303b2049c0a380ef0ca21d7c57d4651805a27c413b8a6f0d7e1b146df8de5195e01f457783e1081a108458681730e424084588865507ef13c432841d9805a0a4c14b83f701f22bec2468a6f1c6a2bfa0cbc05314ee286413b806501120aec15c82af057a2a5409f812b032e076455781c311b5065e14988e304ee065c390820305ee3f9446e45f980a629dc15c82bd10062a5409f85d581fa04ac464427780a629343b38aef075209dc15d82bd008a29dc0428e55083637f4390821f05f6440454a903b068e2bea25dcde91b72229a1b0c05316190b5626e8fce8553090c2108f80806b104c2a087810e8217543c4870b1b7e090c0e88de10102097c16a8361225a12ec01a85f905510b666a982d90f0928760298aee941f014c53b4a099b723c724ffc053149927e611d8d53204a09724f8c053158d24fe37c887c8f07354c3c1877c91ff2414480852911fd24de0298a18861f24dc187893e863308ec18c879686d30da4058882284f300f402d426f84f209ba4f7c48d221927864f081f503f6337a4f6d12f181d17a62a285e8928b07dc4a249eb9a6207c468349e98406343a4f3d10d09222b624f2c1f512890fee1f983fb095d278e59281c317b927865fa81f117c91ff61f687fc93bf277c08680d693bf035c07f8cd089a30fb41f784d0900f10842a0880693b31c3417d49d5827e03c686880f093a3085c30c85aa834f15042f641a3834e068a4e7c3d10efa2f347954059939e016468b8401103a032402c84c71a2d273e02c882b1a2d26ee09587a7225526e601290a280b3016417d4995932a3cda4d5c84512eb0f5c33d4059989a25d402c83cf1f6215ac3a48c9f0fde44045f78a6f14862dc400083db1355016620a897500b22dc41eb856b151e327c8808bee80b325d406a8059111e00ac4d5cd15016e25d41e88fb10ad624e43a48747193e18743f78733220212347d68bef1a3a3e4c0b9887692eb023c1ef89751e6e2fba4cac40507b203224c0c0c91e6d2006240840900c2047c412871d0952415427785ff100125d6032808c908f107c423496380720f444c08fac80271be4438823d0026398a4a0c135101d24ee6578f2b096e10aa499c09b06ad068e0d1802291db1e046d9462f8c5e12aa0c2c027009105f60c2800502f9235646a8cdf038e2d9a46ac1bf03862dda3fac2f720de05a43fa8ed28b4b335409a8c3e89fb169427e45a78e120b3c2d347f9804e41e2364c54502d2158436481ea86870d0c0544787823a273a292c1371e3d03b687a86f51aa5028e05183cf1e6e03b2051c0a31a690d161b3876c814703b40518d41080a0d142928d3d023e120438e45258a4a1d2437c834501da1e1c1148ce703de10140518d4118b6218c2b58d451b8a) (ReplayFast.packedGroup 6 0x1b7437c80c51b9e2e9c0428dfd03de2aca265c0150d2a04442658aa919491a5600a843f078607bc2658d390efa15143a482cf121a157221fc01500c2102c21f8a551caa044444a8053081e0ed434a8f150b5d1a565ab8c9707ce2d5c6698c971536009c0b981c31d92333a2ecc12b0b87070c78f443f881622542058815081600540eb88d5076a09b6047826d1bf90a260b4886c802b39a401c884f102e103c1db80150512096410d805309ce3a9449c856b0e921d1c38482cf0e663cac2218405076a0f0c53b8111087e11dc4c0443f880a018421f8cd5154216ec42d84891b950a2640b840f011e3a942b587490e8e0b3c6df8405076a37f4880850103de37343cd4015902e00e42078289002a139c752893914ba15ac3a481270d621c241678477132a095e10f8256802b205c01c840f09ce3a9449c8a5d0ad600543a48127080a0ed428085c3022204745a885a715d1170e273902315d21a545d64289902e103c1448f9719c61df420283b50e9214041678cb50a8a01642ae811d03de0f0a144c817081e0a24088811d09ce3a942b580150e922d4457483218e120b3c23b428983ae205c2078289080a0ed41e1850103de10b4162c7490e960b3c0628dcf1b9a2dea144c8170efa06fc4e78eb50e921d3c3a385d9048208fc37784c90d5236fc65780b5080a0ed41e1850103de05f429e8261051216f416986a70e1e0a1c162830d06421a4c2e148178816228444a8039109e014c20580611416295408889390ad6280c00a8a8b102e359c64c4a0396b22d745018d6782e60ed2505cf970072213c0298787081601845058aa719ca0ed40b98ce11a3e1d1c6df878f1182323a505cf970072213c029840b00c2103c2168f650e8e2df45058dbf076a32bc0b9813516f1359608e9047054e01540564a678ce6299a6b1ca55011e3b6a2ddc4270b75357e24583fe8b1b16542c64d5d9f6642f43dd4d598b660162495c92b0769008e0b3802299af1234858479b8f2e32a22ddc48b0aaa0ffa23bc90d08ed10fe5d78c8b19ae00cc52e8939024e32dc6d3419f8b761e6c0cf843e8bb72b742ed4a71899239ba23bc61914e211da3a9c433094217043a94d5589da13326a6c6ab17b12626030898886c70d8c3cb4d4b8dba1be486f4073810a01ca6a3c2231891351637e8deb0e9e1e0475c88d11a870f3c73543a588120e926a0c4e120d934f63d280a307160162164c2c9058604fc8404d358c6a2b8a695c3e90fa5169e1098619021a169a68ec50106bd346e06a809b0226029a49fc93f07de3e2242fc61909ce3de43a48709059e217a5c3cb871ef134662738176927f044404d8e5f11ad0d8e0f8823b127e1b320e0ca69022e068604788668297430c7238f42802b29ac3a38dbf106e1ccc63381a10bae0f4c2078ed10e9603143a487091d5204c409980391272139c1d480271dfa381c00a81c102960d8a358cc9b196e344a23bc6190d610bf623b82fc85f3044404d85f705f119d62138f010ce9248601c87471b7e389c2d78caf1b3a24846684c9d8a961cea40bca6d19391e961c388168f2738dc21e45bf94d616fc48d461b976a00e449c8195084e2f9a2f9c709020211ec74584a10be61e4c3d2861b03e2406268bc2a71eaa0354798487f839e21fa440c3df1101313646f806a8443164c110428584320a12312cc4d0cc1088611086251d81220606a835f00be22040c780a89a2b0f7c45a4cf180723e0a0d7c48d035e291a56fc48d15bd0c4e3f786f9062533be0fc8862869b0d344604ce78476222265ac3d1171132ce80a84a891130bdc23e81371bee1b3436e86f9111203aa655c5011dd9327e06a85ee923315342c889189113003c0f24861911221825fec505037e2ff2632c74f0ef91cf637c873c98c7087c7904c5b8812419a504c1f9141131361fc84ac981712047434c0799b2047c73d88248dff164437f4989823e20944c4871c980b16fc68f47ff821e1ffa600c6190abe1b2c8414a09849228244314bfd8ac605f4191826097df074c2164bcd84923bea5c4c42d170f1d245bfc2cf0fcd0a3e3f7874910050a3604488ca829308f40de81f102910056146828f002906a60d4826a96e304dc20f81051c352c7608f848716312c6e2a2855a959703fc5654b19813603cc58bc5f71c792c4601c841b1296000c70e4b0d8eb62502576c2e3031e3f9a48dc3d3123525962078aed0ef914d629a8964960f03f4457c8af0b5d0b360e381c319c10b1616682c4945b084c51643a582460e9257bc109042e01aa57ac541006a1572560c0250777042c56043b987720eec3bb4aed979a0efa575d0cd18492ba65ad8ba70ad62d1a3eec7dd05f52b9e17b8ca295bb0adc161839c892f125c39d4adb9a4214646994ad98b7a0a8256bc23d04923142162c3231ea50ad615a82c485430b4c1508f38855b03f41564acf8b8a0a1a41ac2211f4109a61d4826888e30f7c238427d884a09f21b9c3731069246620d8918959b13748904acb840242ca3abc3f11f6d18a61f786288e3b100438e4713875241ca21ec10d20250e8621e87570e250b86170836d06620e821b7c36f217d2b1e01490e6958304d470d4abd88361ada55cc6cd156f1b7437c90a495670bdc86f4aad83fe3e4a554c12b1449279627389e4855b003c0058dbd1b7e0ab23efc1fd0fbd2a963a38dbf1547)) (q (ReplayFast.packedGroup 6 0x1de2178c6a91d220bc4387874383ea2d7a387c015103a2782178c5f31d221ac41e8840f05e228145af8a0716ce1df42008e8f153a1d243a3800101f61fbc1678733104a0ef428084430e1e2dac28587178a0e1e2a387c5630c1640ac7718b4c85e30f4420783df0efa3a3c54e8747000203ec3998965077a144c06a80a7102a110c23780ad17062a7c1f6846b05e21a6e34d85888d6343fc5b646a9881e33d2317c4f30c5d1a560fd82648c731d1c4174631805229fa2f9c3d112c63ae4758884f0e9200043f78067148603f47828c451866388c59c40e581ca32ba2ebcfc70d7e3e4a2e3c10b0c323bbc2d545bf824e0e6a2decee71fdd152e273810b1fd114f640e8b328a77153438b4511840e00a42728a8c899f18e453d44cb859e1d12222cf2f0da50d6e0428754869b11d426c87d11e9d0c9e2a281fd1b650b4e0e39062858b01bc2b48984850f07cc0dc41658e8e3cd20abc77d0a0a1d241678a7280af00e41a6401587a200541a7801519b207bc0ab80570a8a3f547e8405782ae059400a8cd903de047c204840f00ae318c75680d705a60a1c1628d4685a7326c162c2d310490a1e70886cd0dba1be40dc405782ae014c02b8165002a2b4c2638825050e20cc60385090fee119462d4287802a059402b88250a0233640f782c519c5055e0ab8015104a140466c81ef1d19055e02b8165002a1c040ab808518ae00e449c906a82af059400a8b47007224e482d4057802a0d3c00a805702ae1dec3a482cf064d055e12c8165002a047c204805302ae29dc06b8387098e20944198c070a1211942558a851c022a8456e899682af015c0b2801519b207bc0e388250a023dcc1438c9b1a26138435787490e9e1d2c36e84c9018a0984288804f02ae3dba143c91b0d6a0a1c35d4057881e015c2168749059e0054193c40f075215144388473099d015e00a81650e0210241938a7700ae035c00a8b5b1a82416a193c01508122094280881502ca005466c81ef16d63dcc5d684e108621d243a782878dde1324354828684731c042048815011d06e609582f701fe437a02bc4c700ae301a0b2c0150e02047c52a881d011d02c62078cf0802b0f447348405076a14040588257002a05945a18c610372111464041b98162095c00a816518c22d0c53e8405076a019413b80610d5a29b46228c3d1b9e0f9c35a8c830dba05cc8378c7e82cb39a412b8165081e0edc2028ea50e9603143a482cf0e1209641938ead01f604444c0840f1d4a1d2436e8a670e8e1ccc167870909ce08e45a38a83187e3b44633851703710c9e193823913290c9e5a38dcf1891059620287870d5a295411180fb022226542078ea50e921b74533874b018a1d1c39984e7075205941ad8ed11b9e175c28b81b91865059659b847b10a6296c2c98b488163101440a80b102ca1ab42028a77076a14041938d3916ee0164222c2010f550c9e20283b50a0205943568a77064e1e0c06b4327880a0ed428080b102ca1ab453b81f30f062e9c0e38f470e0a1c1c26486dd0df203143a7878f009e10c44ef8cd102a62aca0b2ce6901622354193816519be1af45bb416582ca10141da8501088a04741e181ef0f06343c1628ba6864f10141da8501016223540298787064e337c5bb80590066094435a86ef094307e43fc43278a0201841938445a08633b45c281690066094401381f11ba10c9e2808707099203143a1874f20fa10c427083270066094455a8d1102e63432193ca1f175205cc5d242d38a020b16019825105131ad437787f882cb132463240b1802a0a2435680b102c908e6273847683731b74384810d075211ec745849f1eb241bc250854b0b8210cc04a8dd482cb101453b8059081e32d462b40b18512101440a86ad080a0ed42808783080a29dc3be87510dd6139c06b810d070e05947ab80b10e9e13241db81f31e8e3be40e381b9038a08e45118a270b8d0a261448e69080a103c1da850105a6139c75287490e961c2416780c5058a07bc1e1811d00b20c9c23b8ce2864f28b46e78b7a858b1d2416782c51b9a338a169c40f07521df43a4870909ce0b4c0f783c301f6044408e8327088a18c4648847b15ca3a2a222c77d0e9e1324783843fa086035a193c209040a035a169c77d0e9e1aa426487490dde0b3c1438d530efa1d2c062874f09921d2436e8f0716d63d8c02782610006031c0a88f450bde326a143c1bf1e8e05f429e82610b7a0b4c143839110310a2600a840b102a014c3c3840b00c2103c1da8ea50e921b746b180fb02220a2402c8327154e2d7c6478eb119ca05cc8378ce0864f103c752874b018a373c59d4289881e3a943a784c90e921b7402982891672071c75881990006410c6798aab192205cc36c861c8513103c75287470e7e1d3c35484c90e921c2427385010aae014c1d481bf0b7e3e1c83e853b14222e2c5098a0d16a2145c0b9847b093e187425085c1204e11142f94073864e272200ac40f07520054265807305121df45128749024e04ac2a2887108e630dc2028d5b14ee021465883b516ae08042808fd0851310fc00a89210ef901ce00a80730efa28943a482cf02560a24088811d192e32c428282131b990a2620283c303de0ed42808dcc80e7132c21f8015080a343c34a83c300e607bc1da8ba70a02070c144469581f6044408e8cd101ae04ac2d786cd0d9e) (ReplayFast.packedGroup 6 0x8fe69c84e7002a103c1d483d11d4a202c3a4874700021c2436e80b50e660efc1de851715a2346c11f8ca885e320740ca801505e2035c19a801504163e62178c09d07a20bc407d82a7067b035405642f1802a103c0fa8a9c848307fc456416583fe2a72079ce1f0b6900560b282f1048203cc00a8a25024e04ac6a642f1802a09045e2816581e620740b242df8c3e197a120c24100720f44079801505be289449c812702561aac5ea42df84820f4421380f3090213b47cd4241829a03cc00a8bc30efa15143a3840104822f044378bb30a9e180a120c0f3002a05345e1877d0e920b3c2a282411772080412acfd50ab909060798015013a100451880530cee04842dd862707f507867aa8121054e4272079c1e1007200540a683d101e6213c61789650a2e103c6138ea51272273c52e81310e92297c53183a9059e0e320a6c897013903ce0f0803907a2005420783a9067a24e40798a5314ae3094611877d144a3b0c4b289cf0e921d3c0938131026604ac11b85130a36110c3b182f10c8e195461484eb10e210d4223875d0ec211fc38f85f504a903ce1e881e10072005419e8939081e0ea42b58ea514ba1d243a381271b7e1ccc41b8f2b096208dc2218241029a30ac5ea8cb510e2026c30e8473022603ca0a6c51307a2103c752874f0ec61d241678709024e139c00a83a90b1a0bc432382df196a21c40a687f308e642f45ed42df97ae30c424690bd2236035a120c3d103c2103c75287470e6612c42898f2b088636fc41b823700722974093856b002a24e412082de871b02d42a28871038a239a19ec1e100720f4400a833d071a2fd449c8c23123230a43cc8f34871b112c04e433d83c200e41e8809d002a103c2b58ea514ba24e43a381271b7e1ccc41b8f2b096208dc22185130f2e112c16fcbcb17ee0bc42468d5c84833e5c0f0c3d1013a005420783a903c228bc5df84e714d61d243a387331e7e3b4444b8517178609045d98ff7196a2ee2120c6dd0e123a2c2a1823f8202127c23d86730ea5078600a8b1f07a2103c00a809d177e3a943a483a9032a2f0c2a28cb51d162ee48658bb2838b185c281855a833307141c68260832b345404e418988f641ea0b2c015109e3ac401c8b1e828b15446af409d802a0274058816517d21df43a387331b7e1d3c3b18749059e1c241e8814503122f9c2138bb50072289476185af139e12c409382371792110c28982f1091a1334323865509ae2fb40a684ed17c9053630886810d0614a40a68d2b0ab5059604e8015016205140b2818917cd059604e8015016206545f2840707a237145e48bb50b5e08846df816517d9062604e801501620f442708189086106560a28015016202742a683d1081e3a943a38bb50c36164c7cb8bdc83131d1c6df90c317690516058809d002a2fac4278039176902c635e80b0816b11e464e40b18162051404e83d1002a066458f8039109e2ccc2a680b50b26062459784271232065431c8b34831300540cc809d03122c7a05ac015033202740588b1f0072213c59989f713f605141e88b2503ae022c0df877d120623e44e78eb512ca1d1c2c8823f0482144c28b8dbf166a32bc27280b511fa119423188c5120a23fc47d82df0bca159c21986a7120e18343ba4199871e0512058c145013a00540588b2d080e27f402981e116661bfc59a8199165e0a540438ae2833306640c4c3d1031107864b18199813a02c400a8b1e82af39441da40b182ae00e40a28053013a0f4400a81e10162164c49c881d14b2308c1ef888b076102c600a809d033206fc0f880b083c3055c01c809d002a213c0f04157813a00540ab42b388061eba0abc81d177d051604e8015028a055c1598b3085e3109c26a83f90b1d0ace00a809d178600e44278c2f081e1df44e787490e9e1d1c22186dd0ec636fc657812709ce1e8c8618bd71856123466b842709aa30c4323911b1a36035a12ac5e70d01088634f8c0b024e110c3e58cae828b027400a8157028a30920f0c53d184d066640e8bf4828b207459840af881e1b3439a87491275027604e850d1d22027411085f3056602bc0cc81451889066674981ef080600940cc877f008e0edc267810903c102be01281990efe03bc07d8e9303de011c0eb8aa719be14b405180af098e20942b2850707ea095441342b3880600940cc877f01de03ec55d8d11098e209428585070fee12a412ac45b1175088604e877f1d2600940198e9107a2103c7bd874b018a012c4f480c701fa38cc1018c9a83c3100406484c6813b0784748869b16d6100c17885f316da11bc0f788a30a0e29ec2e6860b0a9a281c12a825901de1df43a48709056620d41108b6f1ca2139404e900d169a044c19e89e68d53080c67a41e187be112423782551d22103c1d4877d0e921d1c6df869b18923ad46578815024e0fbc5b090bd03c23a2c64d469b840611be354825585e23a442f986b108de1a6c5b38255080207bc26782b28d373a4440e83df0d361124687469b840611be748846f16ce10047488a0705e2096407783d1081e1df47478a9d0e921d1c00080fb059e1ccc41283bd0a02110c34d860b0b9a158c38b8b6a8d3740ac07e8b4c88df17cc74886b1103a311401c83df07a2103c54e8eb5139e259407d82370886144c06a8815015a11bc23583ed07e21a6a178ce9105e21d0c1ef80150892))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c5e88c95042200a40c885930a9a1c3403686bf18761ccc6df841b007210ac6578837084e120409382370b12144c1e084431aa9068620d803905d1015e02b81910b26096407783b7088d015e00a82fb0e1a015c60d81a120dd015e00a82fb21b6015c6218c7700523c348374057802a015c1598d0480af015c3d380030cd108861148cd88323027445f81908343199436885af1779064604e8191002a314440e8221034208b60478700834300545f181f1045906462038221002a15340c88bf300c23afc58e801503221534203822117e6018475f8d2f0072328c46086cd0dba08ac83782fa8323101c11081911b8a388c1378119034109be00a818f17c6306c595802707aa3b220c8c407044200542a681911d7e01845f181f104dd064611080150322331c60d842b04561b3417d86dd0df20a1a0c8c015044205042a68135195e1b4437483d303de14b422b82fb1f3a3c845f1808d184206fc1c888db0322239222bc205192a342c07f903287a708841e9822b002a09bc5f143d3802a0bec00a826f19ce3252110c221103a0272110c221002a02dc5ba80250a9a100c04e8ebf1a5e22fc1ea818f1d923142110c065012208841038171013a00540eb818f11e2240c2b4882484430194048809d002a225c55781d71562063c3e386ff222a1e941d188f682e70e442748160813b00541db8221013a34b457d8593071e2e6c01983d302e6340c6e786b3088e36fc7138d8887a7027400a8c74856700a470e4173802a0274110844b1a5902761108015076e027401c80ef02e60e3c44b83d308ae164c2238469005200e400a911708f22dc41598b5488f32e7466381c3212511a65b28c951a0a00945b84457912e2dd40c78ca3222e424a1e9c4031b8a225c01c841b002a0f4c01484031b8a00e420d8015222e0eec5ce81c30216115a1e9cb65158234120b9c22101de02741db838f112e05cc2c983d3088e11a2237c0270b8511a601c841b002a11a423780390836005471381350d9e03146e78b2b16aa1e1c0808e2510c111be5f18c950f0e04ac08082fb05ee2182234c41b002a2e746638d05004e0f542ec444788060ed42a684271dfe161c32d90691ca10f4e44b84031b8a00545368b2b17c6306c01383d50d1905ce1c7889708060ed411080ef013a155c00a8ac907a62dd40c78cdd00c2009c1ea8efd02e61acc2fc8d2e888b04dc430442b8072005471385af198d0ba60958860832b100c2a688990ae215d42c88194813b100c2ab809d002a0ba42258c43102a0acc5a042e98442100c2ab809d002a225c66e81fb11c620545ba42b383f6238a110c2b3044209641748897080607d44db8039083600543c286cd0fde37e440a8b648567088400a82b30a920bec0f1c38703c50ace11082590855088644b82b30aae027400a81f504b226dc5b28df90d8e1bcc5b28029031e0882159c557013a005415985011bea310a21ac23b03e23e02215c0150f0e0bec69e81e383e6078a1e9c2e901390dee031837a85d300545288bf3149a100c1c7808b16560f540e38897076a2f8c0eb80270f8e05cc7648c1a84df06fc01c841b1f05078e01c841b01bb11143c2409d802a31e406e809d002a1ab4621840b11422d041da81e31b9d0646174826e815b018c24783fe80ef05c420283b500ee1fb40c8898312fa02b456c8469130d0e3626e906c8513101400a8a771cea341a116c01516562f8c0e18dcf004e1ad437782219aae14047e041e38a020a220c7c18f16ea06fc5b241958bfe18fa04ec015013a31e400a844b01ba095c8778c42813b005463c8015177a1e1c04e418f838e070c66e414d83e634b2074c1c713c5037600a8bbc815f0afc135822c813b31440f982fa802b00540578fc9029a0054057802507a6103c3bf8e8f01f60e3400a80af004a0f4c04e840f085a3a3c3a581ef0f4102be1e883a9081e00540c781e3015e03743be40af83c6258c057818f029a2eba057c77d015e078c00a818f081e0ea406ec7490fde080c06e806b01f621541a440af813a065422581e30072063c20780af174e03a4215893909d62eb41108bb081d302740ca844b031e02bc5d381e30e8e36fc65781270d5616bc5ad40af813a0654225818f03c6005420783a901d21b343a480af106e32bc2158bad046e049c27286251761078e0f1818f002a103c1d48e9d04061fbc1a9806b220a2cda18fc4f31e2d078e0c7814d168d03a63f780e916b63fdc55680d681d31b743f7810508f63a2c287806b03c6000c07441959d42063c00a8195063e199c07d80fd216a0d2426384870e710c7e18f818f002a027407e8ff706910c7e18f8195831e005404e8195086a01ac08490b5117e035a21ac897128a2dea0cac015031e02740ca810b01fa0d2444b854f174d065600a806b031e005404e889703ea2dea0c7c195031e02721dfc4010c050cf657b87ef0e92085c2738ea5079e171a0c7c0fb01aa0f7c053833d06be063c5c14195832a3a8418fc667002908fe0fa831e832b005404e823f032a0efc1fd81cd03c2249a1fdc3351fee434a0f0c21903c10fd684e8f54877f0f440ca8015081e0efc0b280d6877f08fc04e81cd077b086468b438d83fe035a178c08d110108fe0ca801505e208fc085810901fa34e402c854f195108fe40e8015081e34e411f83d11d4a1d243f7887700d5) (ReplayFast.packedGroup 6 0x336209cc82b00e7005c3c3805700e63b341c78b63002e0f5c6208415005a04e47c28cda8273014c03a893919f503ce09a851080e7005c3c38ecd00a6005c2058061071e015c0398b91167e285c0798dc516a60ec41e7856a81e7015c1c78b3f002e2e4c07982e916e503ce5c9840b044629ec30583c301f60d32039c01700a601cc03a840b0a9a018421383ff091216ec6e280271d9a0e3c02b80f302ae1d040298061158a394409c819482af005c02b8ecd081601cc03085bb00a6153421383ff091229d40ab4139804e07bc184874102f503ce62e874100b101d6205854d00c2109c1ff85bb0b26088c77f80f280e73b3400b838f00ae06440f280731a460874635407380ea075c20583b50496136429e856900e600c462740738ada15a40f78c4f037a04e403982c484971ec46368d25059a00b421a41e580ae3b340f28d7718d6009c1eb868c846300b449c41e5802e102c11188a300ae3b340c885010f62139c25086f30e9e3eea0c8cd4918ba14f430e417b9a46328408382f703ae070c4bf88f500de26c209cc3d70d0d01d6205808f00e903ce0c885711c5e15ca075c1111f5103a63b38016805f0ab46e14017802e00bc02b8ecd19ed00be00b8ecd071e015c6068057171e100c0e187d51d3d007e30a843d0716049c887832c802f015c00f802f17c20e3c5b180170a5a0f5c5f0802511de0bbc84d8c408063071c481401f871e015c00f802f165200c45b98e090c8100c61c7801f00ae00bc594801711de0bbc88b802921362cfa017c82b002d007e00f8231004e005c1c7805707ae070c5dd8efd018a1d2c01781d701161f1c48182950b22304426f8c16805f08c400f805707ae2eec0e180271dfa1ad43778017080e23bc17787d50ff1007e1eb8231071e007c0eb808b01d2154200fc01f002e08c4212854d0b263bfc477825908221cc401380530aee070c37f80f309be1d243a586dd0dde1be40628efd04a228bc5158bb91766002c004802f006211f417b80eb027207e40bd81e50536092a079cbc70a4a2f6a00fc3d70462005c1c7801f03ae022c07487c7052a2fdc7da8bc0803f009c029859311de070c00f8415005a009c77e86b31b7e01fc11b80f30c3a05a40fc8fd510d9007e3988bc117722ecc00f80f302d207e417b8501046e141c0bf423187ae0eb400b80570462104413284471eca313a132c411004e23bc17784e104c908c61d68017071e015c11881d70116070c3e3829518da19b46924231875a005c203805711de0bbc0e187d504610eb61eb801703f6070c1188501075908c661a8da881e70a5400e84250a9a3bfc2038e770b12196c28e8d3501e5007e14a801f003a10942a68eff080e15bc31a862309fe03ca00bc38f0462005c02b8ecd16c5005e11880170a5234342ba8c448a5308c400b8ab500ae14a467c40178462005c5da853b0aeb00b42b3c3d7127114ee02b8be117ce28f4294452d99b619b462040ad805a2b0200bc23100ae005c6208415005a009405683bb19f502b6201854d10f6324c2e986bf0fde36fc3a4829d046e14ec68083d7105d005e118838f015a022c00b82838822449200bc1d70506005c0e3866d120616442ba40178506014c5538016850733843368c46815b1094012823100a60e3c2c9852d082213641eb8d1f04ca1d243a3874b03de1fbc6df80c50ba602b414e8efd046e06dc0448282815b15342c98eff1866100c05688a28a5b14b42b3457587ae15346258403105e21ec3a4864d1865159e1188c4707ae1054547444b83f6112a199c4e70665159632a845109e216fa2a8c3d911f115267288fc08a5b10942a685931dfe14a602980178b420f6400b83b084633b341184511882a36fc39f8a331e15111e1eb8630866737e413dc2470d5d08c61c7805704f614a41188b910cda31aa118c057071e08c4199866d18da37e43f787490c820f5c41782370a7631ca199cdf90fde1d2426c86ae84632cfc2888b991bf21fbc3a48f4f172608c429d427b871e015c2a4838f00ae14a429683330052015c2a883d7038609ec6279093194109ee02b80530b2609ec2238c6c84f7070c1eb802d04f5154602b8b53167e143c20a89610d7d0cce02b854900ae445c0148d1f0e921d2c3f780c50a1e019c1a48333187114b62968057080637145c98f6518d914b602b852d0a932e447b28c6a8a7b00b428d452da22e136420880290d2914a65dd8f651651146e12883d71809145e40e8d228a1b2074607450b82422322283cf2d0dd9140e080812b083e137481c84e58dce1b9436e8dbf1dd5133e1ee883c8963105409a84e1097912a61ed8f36891f002470d447f840e2a3223cc08d036b00fc0da446989d613846c14457882a348c4898ca0889700a403487ef1ad510ae691856b19410f4e1e98cdb03e633a21e9c1f903e20162177c2ef17c207fc67442ef83f643c2174c1bf1e9e1d3c26481f11ee10ace1ed888f10b209f4177426f85ea20120eac2f7136106462a684270c520ffa04ec1a303a9015e0c880570446336404e40578322112c0c885930a9a015c802809c80af027402b8063002a15342038ebf04de2f8c60d8bbd0072389c36780c51b9e388c595428789c64042137c057002a436c85b826f188600a403686c3018a373c40e8b4084df005485c86bf00da16e4014876f16c9015e04e801505f6)) (q (ReplayFast.packedGroup 6 0x14247c8811f180e0d1c23284ab18b6209c2ff87f70bb618f205cc1d7031e03d40be8e97017225bc0ac815d02a626144de89a502461f8a05cc45f138612d425b89cb134a0dfc05c414381b2016c202805303160f3c1da8501028613740be8a7705f641fc2d68f4282fb075c0c780f51389050e20283b50a0235b45cd81c702fa29dc17d878f041a0e1c3ee8cc500ee04bc03789ad136a275c1b882b5028505f65cd81c703ae340c4e082091b9e10ec35a86bb0eb20b3c37784c9053e05f45fe8199159d03d64e0845b08ca118c4e1896f01ea271a0c5cf3700b50366734805b80a6016c06c809103162cac0e3890307b20ecc3f681f71229062e4158091041e24541ec83b3075e1fb41f68903038e2e6c5a086511f25036602d81f7011a3edc1f683db0766216448a868f031a0aca02dc05300b6024406c8401031629346108a511656071c48181d710660ed4284819f0fee245432f820d2251062e02d820f0122245402980d90802067c481818b0f71067e3f683b48317016c1078091122a014c06c89b7174613cc845823281b3024406c8b2b181a30641ea84dd12ae253c4af845b08ca118c4ac88c712d203d6219819f1e45036604880d9041e24545c78d6d038e009408584dd08ea240c44d895f03ae1fb40c5861702e20ecc231824a81b3083c4db8b9b0a8a116202dc3df00a60d7c1d783ed07e60fc404680f5015e3bfc0d485891dc214c402d81a5039203620d4c26b035209e207ac501103a0f7c2908729129e1f844b3888101ea137c23a884d1ae60ee463d44df9a06306451f8d8c89a715043f08fae88c3031c6d644599656175c5c744478536257a1b7c41f08ea21cc005800d0a8a07dc11d886a85d3003c6da42cd883e0eea05ec021017903d6104820f17c5014e07a8053059a0ba400a87671a490ba65bc83d7002a3494048836e859b34fc166801509523492166cbf7059a0bc467042cd842a3b1c1f18cf5103a34da132c4150d6d014e02980f5002a09943b38d7e84cb03d40298e69080a023c1668f770c3a0e1c4a183a3088e10141668f770c3a0e1c4a18dfd05d2257c1ec869d1b5e253c4b487ed04c90b360eb82cd1205111e2738dc9002a2e4c6bb83d71f2218740b182d39d320b4a174c01517261abc3a784c905a629dc30e42cd859a06fc5b4405381ea014c00a8d7f05d2024413d8bac86df0f644a742e981ea014c00a84791afd014e07a805301220054174820f06de0f644a783d7168a105467a84c717490dbe5c9866d18d90ba600a8c11165e09ee1ec8fbe84df09ec41f405381ea20741378053011a21640db82e91782308c8768c2d1cfe3fca174c20f088e0aa422c8d9e80a703d440e826f007e0f7c029827d084a20f4540844f011a0acc44780d908ba11841748fb706be0a6c1f8885b0ca60dbc35244a1841e06fc75b44858486421223fc4f3211511661078447082a33d2223cc7f19122f042098cf484df00546bb8c1104bb139c1078f9319ea1b1c3f783e3117103d612e8d2f1b2a111c22c8d910c3a31dc1c3820d0a8a08ec449825f0e36049c3828cc70df209bc07a445982460c7a223cd9104ba34bc60d820f103a2e744db882b1add0a8633187890e1639ba12ec25d1b1234bc6c882a10c3a36246c883ff18ed10de418864287ff0e1c10687e70f121c2c38a42a18c1634bc1ff8d05041214142b187811bd6341469782090a8a0a8443e43ff8c1634bc21a8c1b041e3e4c36384670e89097612e8d911b12187430c8d2f021a268c10689dd046601bc4b5425d87fe36446c48d2f086a306c107825d173a0a84269425d9b2234bc21a8c1b041e3e4c36384c908ce0f7c63b808d129e354c11d853704b910d62028a7681db14140df802901d90ffe6c88d050a0a34bc0df83ff1d3e306a1ffcd911a0a141469781bf1cd22e7401380ec87ef07fc5594287826a32e471b828687bb00545b943b1805211fa1d6c1d7031e240a1bac4f120b908c63038230834304040d0432388f6140a18dc4190af50c5621183f685bf121416f41e58aaa0792058c17101610c3e0fb89f885df104c81740c383fa1b2201ec03d01850b1e0fe87f4802f225c00b41db856e0b1c0ed42e9811a257a05ec43701790b161e788b4817b02f422c42a1847631da14dc29b09d6138c8744195884a00fc0ca83dd04fa2e32136c42504fa2a04136429b8cde447a14ac443108d09b67148c5f0595099629c8902849725a4150893480af09f402b42318f760dd41d3421d8b0613520f2c48b20ad06562f0900681d314d4481407586360c3c18a8323125901ce22884d480af3d7c714883c802f01cc02b80e9002e018403a82951ade0e3c5c78cf7004e070c6348ec902f70f3c79b407582f601cc02b80e919ee0e3c5c78c69032a01d469091171f6901d6074807300ae32ec63482fb19ee07e417b8aef002e102c1118a7b00ea38046b78141026a26a20cac073071e015c0748b8f005a33dc0e180170816153443d8d6f083e065421a8d20832b01cc02b80e90a9a005c205887b1ade0bec67b81f9071e2e3c0138223114614046ab85f90dd906461a3898882f71e1c00b4139844603aa039c13900ae005c0308073052a05ec67d838f16c60f5c1188c4082f704e400b807300a60e3c02b817b142e26220bdc38f002e01cc0ab81d7038609b44414119890e046438e41578446) (ReplayFast.packedGroup 6 0x25d4537419b8eb6200a0b6c28f10890156153811d1aca0fd2010c225023a0a9c82382ab0336008402a80a481770a9c33f90bd0bee05b405d82ca828f051c85e43ab867e13d4223438d939a2644037891c86e3043426e838c86db0db41b88fb2873f1234300438d826a1f344a04265802a09946bc4385802a303a1b5c40f1e050d1e2098c58816f104405b433f8b3e005c2ce432998021b2c1f487d108510c7e20a841117810c4e32284910c750c0e00a8c6a84cb09946354105820a0d94001848e85d31004443882485b30fe41ba8552831b00546bd40b7882a4352041c2430842151c0fa83130f3e1b340c640538daa020a018c0b70062014c69880150ece349a125c82b1a4d014e01880b71a620054693882b00a502b608a809880a700c405b8d3117f2014c2088d3904962dec0568c56849700c405b8d31002a11e469340b7816e08e4018824b002a0b646918767016d0b660298031016e092c3b38475002a10146278abf158600dc02c82d90b66336c2a281fd0e3223b216cc17b0855092e05b803100a634b4628824b0ece3482125c3a904950af6221828285773ee443c4283807e133a01bc41f09ba11d47a180370eca150438c4037826a11d47a1810d0eca1db46df873f0e321bac7138f6b010212fc2a18161006e3b2c1b58384849704d420b8475070632ba0a1c0271e3d02de01880b70286092c0488b25002a09ec5f8424b802a11e45f8414380a602dc125803101460aec048828302860f640be8fbf16ed0a0e00a828308fe348a141c01505062dca15dc05300620aec05b417d821613842088cf51fd20d342ac817c857702340da80150822313c09a881d1a46042c14fc7c31e9d091e6f782471d7902de12580310146014c5f9829f057618cc2008b75016e2b2407784c70a9e04841e78ca30ffa280423e812f01fa19c433b818e8577014c01880a304960a7c6968bf316ea29bc35f8dbf1972314214fc08d08fe06d46968bf31a4231445888d1b194509ae10a82e906c9092e01880a300a6092c135881d053e00544158bf0853f20ac1018015082203845b942898bbe0f2a135c24b04d620ac690426b97e610041358ca309e61eca135c41707520fac02c424b84960a2402c8bf5021a09ac02c428980b23fb457b427987aa3b42135c6190699092e02c8d2d17e611d410184dd00b5082e79986bf0651069627081a4840f00545dd41c9890e046c35581478bee3f641d54099909217dc04c8146808b0af415d80450a6106a616c8781001641420d2cb0d1bdd067e1f785f6831b00046f040f38d9a020203bc41f015900c603b881d00ee39a4029803101e6063420880151af2304c0c5c1f519e901de0c680f300a600c403b80151b0e062c27984e1033d062e0c58f9101ae00546c38b9509c21abc3a890350dd606920c5c0151b0e104400a8c13172a00947bd83d70e923a3c3f7820b00ce035c07d831e80ef062c0c680f300a600c4208807709c2067c00a8d79172a33f479b8f790a3611943a480090bde1b748308cc080ef10142088a7701ae138400a8d79172a3de408683d7038e1d4403b86eb0222069681c8cc08317063407980530062104400a8c13002a062c5ca419f83ae3c1c4e2418d8ece20ac0c641999ad213ec325418d88f2063401880f300a60664208842f0e8e36fc0cf842f0e921fbc1cf419f966232e45e14199984a2e9c3368c80831b00c40798053082213646128ba7031700941eb8da082b305dc62040f380a600c40ac80f2830705dc59f417d800e16f20acc4e108223f5c73840f38062014c07984e1082234747a04123800e21c207ac0150a1903ce018805301ea005404880f3166a09ec60b40f3802a02443f0841101e613847a6895f0e9213cc7bf8c0e81e71f8413d84e11e9a257c3a4874709e62cb423a84d31dce2ccc29f8b1f084a03ca07ac031002a0244029841101ea048c5cc8469004a2a1a091c0530062024407a820f08220f644a783d719ea20ac5d540f5841e005420880f509c233d4543895f004a13cc5c840f5841e0f644a780f504f6048c0a1c4f309c2257a091c41109c22a2467a8b6681eb0f641078411098e0f5c270842f0e921fbc03590e31fee42d205cc5051ce501e61eb8b42806301e4734803100a6366403c80f51a0e2e7c01387671ae2048c6c5888309e6140474b8dcf19921ad466c811f211607bc05c41239ae2341c5cf81bd080a13741da85011b9e1ae4374812305f61e3c81c8cc8824727ac14440f5880a1c8458580f51b160b7c44184f310b6120c62d40f5880a29dc17d878f071a332203cc053006203d409180791ae230746838143103a362a0a1c1bf1a3a00a410384171b6a002c1dd8c78824701e46b88d07173e2b5460e4079824620746838b9f037a024460e820703ae01e2091cc1d1a0e362c09183db067e0eca091cc1d0052290c35f8dbf02462e7a07ac031183a36640a1882b1ae203d42008721161613cc4128509196603ec3f441438062014c60e8d8b028635c43ca82f1173d050e6c584dd028602344af830308b9050e6c58c1d173e29bc35f8dbf024732e463c40f5903a2e7a06cc1f51ee1016e0878f510ffd00c602d8767006102e617d80ff030500c606c805b00a602e43808dfd03de10140cf83ad1eee0bec0188b9b0a8a173a05cc0d900b61014030805302863cdc44180b91066))) (q (q (ReplayFast.packedGroup 6 0x37c5928b7d16760a3c5208b7a851f00547668b7281bf037c026828f060a005462783170f3a328218bc017002a349c627840506d63d941dc8d5919b50c1606f804d002a313c177cbcd1a510a3e02680df002a313c5f8828f002e130c693428f802a313c6948bf1004a290c23c86be84db040423d834482df216c0b742518b3600c433583aa81bf01343b380df051e2edc128801717f200b44978bf7091a10541eb8a5d024e42f41dc805884a32edc3ce8bca81bf094406f912484a32edc5e68bfa81bf10541a3404d809a037c128826d002a2cfc1778b53060a095c5c04305882a005c1a58b9485df2cfc20a8017172a07045c38b80806f04341a6803684db00541368b3f13ca2d4a136c251002a139c0e08b97170209b45ca83211bdd09b659f81c117023fcc3a486f919de225c5b1417b9b7e05ea128c25104da00545948b3f16a6105400b8b95040604ac082426d802a139c1288b3f04da105400b8b95085e24cc3a442c5802a2e5a128c26d09ce00545cb8b3f04a2005444b8a9116c509b600a8b2884a329045ca40df809a037a123c7ef0dba412452140df8ece037a096c3d904d9037e09680df04a2022418282c5048e0ac41f58b390432080c48a8cf51f2616541f086c5169637948104247968e091c27382ee858b0c1406f8b49082a152c4f2802905890c1606f8251163e2cc420a8f7913ca1d2459082cf064e3fdc59142ef9fee2a445b542cb84061fbc1a9834900d50b165ae8ff716d9037e12880df164e2cf406b82b1882a1aa206fc2b101be2d1c20a83ba85632c7c598829f882a2e1a128c01716922ccc20a854b0052225c5b64247968e27945ad412d8ece04b20bdc13502f6105a096c12d053d06ae15881aa825b04b412882471d9a139c24990e308263fa42178001000e1d1c6df8923166e414c5a342479d9a139c24690bd024e3fdc209842f0e8e36fc551824684a3139c24982cb2016438c1288ecd20162d1c1628bac859704b427383d908923fdc1658247968e091c59c42cb882629045b582978a8e0a5a162c41309b23d3c1628747000e426477a8b5a858b10bc3a487ef0a1e0d247f442a58a8209240fe816910d60034442429f963e05b459784131ef21d1c6df824900fe069e01585a082db104c7a787471b7e092472d889c825b0a940d382a50aee124c1ec8ecd025a0ecc5a3829f02da2eb214fc413026a0a7a152cb271d9a10cc598425188260bb40038fe8834f069c5208b3c82f715e4785404d809a05ea0bfc305082101360bf8767009906061ec816d88b61682094ca091a2501360bf804d0252124c5e690e502d904b676683348253104c5e68bb91d9a2e1c5e1404d82fe02240c08541223a2f341eb88030e9603140268bb51bc600ac00691130b422f02026c54110061d2416781c50e960314517874709ce0f5c7fb82a7176611ec17782a5025244b400387cf025a06ec026418182fe0b2c5e68ecd178505fe209817f0596139c7bc80150e921c241678181177611dc12b8c5c8303104c50c8f7882ff0b2c00a847f058a2eec52a80fb112e0054401874b018a1d2437786dd0806310401382510386002c00483b50f0e29b42808c5d08da05fc0c08317113d0b1624182c514323ec2241c015090600542248a6d079e15ac23644839eca2f8223fc01518de304c7b2840513ca33f47ef8cc088f336fc492446d99263d9461c434d8c220d32208c41109b23f3a234c6931ce10fe67fb80d680b7085c02d4325882209d213dc00d108505ee0bd808904f60c941fc8415224a005460a845f9d9a30ba1fcc415224a005c0168015182610941ec83d70ad63aa449c8bd7024e30ac246845110ea13542c1894e864b0054223845f09ce00542238017178629bc3f78749002e0f641eb882f1a3e253464684f1190d09ee0bd827b064a1054892879d17b210547b28beb1fee0ee4604432584f610540bd8325224a1e7400a8bcf002a10547b28be11fee0ee45ff432582f6022413d83d71d52049c273849307ae10941ec8fbf129a165427a845110ea160c26a83ef1b910876228821d10e909ee0bd83f904f60c945e2427b82f60fe400a827b064a2eea13dc17b07f209ec192c9750ba509ee04483250e921c248858bc70b2a09ea1fcc3f9051e2f121fcc01507f20a3c5dd43f987f20a3c5d943f987f211b4085846888db0fe44d584699c9e2ed2232c1fd17690fe6232810b021a0fe2232c08909260f64232830d0c3208041eb8fbf1222254c2ca846c88cb15141fc8203004a0f5c7df85950a5e244430882190fe50fe67fb8bb88653393c620417b86520fe4232817b0ad5119600a8767088d117e7668c8a87f30ca43ce83f888bb0f642d08daf08b721d402188a887f300543b3825707f23172194c4050652116400a845b1b92330a22dc015080a005c6e48cc088b329a43c7444798e210ee00b8c6e87f3139c192832186421d22194c32909ce0fe400a876704ae32b2194c43b021a0ca217cc48d05f10ca6100861909ce0ca221dca69132910ce2098b8688570fbc39744298426217a20bc4750e310fe6086861904020ca21a2c18905ee08041a243f580523da47ae43eb9d7a1fbc3a486c708ce14147258f788797104c0fd80e086530f5c19443bb83fe33d21dcc3d717110eb62288cd6854b1d4437587490dba04047a282a502bd0b2e2099124851f) (ReplayFast.packedGroup 6 0x225c0a4818b16c601340c58149037e005c0b48b968293062c02680150292066c0d381f11f22035c0e38c6f005a07cc54a41f1809a062c0a481a70336220c280801507ae33f40de81f10ff21bcc37886bb0e9e1c1c02790650861069e026801503160524609866d18dd066e0268015031605246bc819b07ae071c0d38405098a1d3c2648a77087d069e00a81c707ae33f401384c50e921d3c3a586ef099203147c380d7023a07c4136419b809a00540a4818b1af2304c1eb867b13b5052600a818b002e069c0a4819b062d052600b804d002a062c0a48c150cda111a0a4c1a7009a062c45f8148834f225c02680150316005c0cd8d7b034e33fc1eb81bd002e0054262874f09923e1c3c38d4e8337225c026801503160d1c0cd8c40834f225c00b804d002a062c0d38d7b19fe0ccc60a419b833621920d3c04d031605262098015047e05245f0418b90561d9c76681a7174e2cc40268ecd034e2d1c20a818a86a710bc6f78175882a2d220b4c16903e205d20d3c767105601347668179178632040128ca70d861fbc06287491e9e1b6c0d38c86869b10e41f7848b06f10d1e0a4804c847f0f5c11f434589ce138463f43258ed621d401585131bc2385424242ef803200ac71d8a46859713842738ba484eb139c863426d837a21a4230804e8497215c80f422985ee04ac6a586cd1d4e002c00490f303d5065e88480e281c304447c483ef163102fe17b820121b101e62a2826c80a306b405f404d80f201440268b77002a20ac5b9405180f201440708015059609d400b8015049610541148f9100b21514100888307ae065a13ac01504ea0b2e4158c4e84eb005441582ee845300544158f6519b503860288079009a00543b38d2280a301e41658229002e09d45db8c5700a20c9462a4051976e0f5c00b8c570902080c02880e084eb005c00a824b082a0054415827517e10b2e03c804d18a62fd420a82cb002e09d469c42cb809a01e46298bcd1a75087610089a8819304d42708aa51bdd01e603c804d01920b2c1a2821d002a318c5c080170802047c1a78ead1ee60d1a10ec0ef04390d1e5b18b9516a60b1c5c9421d802a318c50b8b3f170208743928a5516a603ec0958f370b2e0f3c5cc84eb1e6a0e2c1ac421d972e08745ca4345809a01e406482cb068a005c194801516522cfc2638825079e14047848749059e39021a2c04d00f2032416582c520120d1419488bf002a2ca459f829716c50d1616280151652290459f4329802a2e52165c015172103263b380c8832f32ac2164129859e0c9a064c079009a20ac5a180c9002e2e9c59684150252026c1ab874921f23d345d583ad174904a620a8b5721c60b2c09587c30d9a01f47a6802b0b422e92064c0c91d9a2e9a064cba9168629045964079809a01e409481970192101400b857704ae035c00a8d79023e20941a78ead1982111c7b984fd025603fc17b8141061225da064c405002a0324181811f1d5a0ca2190ce4f19f10326202801504ae10540168321098e0d3c1e780c912723dcc0c88cbe86431054202801504ae35241eb8f65085a33e43a48ead0dba1be40888acb19790c162c2807e853b00b40c8c0ff02562ae4753412980f201340cb8405053a3cdc63180c9002a0c140948c6f14ea0642094c0150252361418bcaf9032104a60168f37079e101408f8f731d5a29540944305802a0c1410e8c70860b005479b83cf005a24e410e8f731b010a7618180151af63cdc1e7884a843b131c4128cd9079e14040f790a0832f1d9c03c4129927204a2028c0250406206c33e87ef0c161d247a5805080f3065c00a80250452005c026807908020a741828c6f043a0ed2182c015004a005c20a802d09860f5c4dc8f291e6a24e48628d871afe13dc71f429d905601e60448015002e01e46358d79053a211457b8ebd13da35247fb8cf8853b105400a86bf0fde36fc3a4829d108232e487c8237024e35dc3128d7c80f3009400b83d9060a320403c8fbf0b2a32147e58f34843b14042a282031b6d065e114804d043a0c5c00a8bbb005a065c2b38c10832f13b420a801508020c843d98747032e2f3a190cfdd098d0c5e415821d802e0e145df8c25084a105401683d7085a1d243a38dbf00fa049c1ec80891f7e1f5c49c8871184611cc10e430587ae0c12147c015182508a60268229062e0a3c1a28347040e00541904347868a0d340128015068d0d361038345868a00545e68c14868b1204276882901f6230c4224317830208a2182c9b91e1106061ec8181076508a60268229051e0c140128015062e0d141a3cc71098e0f3c8484345816e131c1e789b91ef50c5e1828015051e0c5c190cc7118de22fc1e58c40862f0c14147802d0ace00546bf8d81117e12ec67d4305840e00b400a892f18210a3e00a8c6b179a35ea114c04d051e08a2158c401104a3544257428f905602dc13a8bbf0aea308a144c5e1051108a6114882b1b462f346404229905602dc114802507b222d41eb842d1d1e26e40fdc1fb188908a65df8bcd184d037e2708d9c809b013406f82290ece0f72114c0df009a08a4592801716f60ac459d4229809a037c1478b3b045227945a7422996fa0c145bc8b3b0826148c0f7822916f6070442f80588453101400a8b730d3214fc0f78b7d04523cdc5af83cf049221f47f58eb8860b05b459d428f809a)) (q (ReplayFast.packedGroup 6 0x350c77c4083802a013472a80851af2356c6fe8cf903de3514677403580b20244181818d012201647ff8015006a033c69187870106303a067c015009a033c06fcd1519f1033e00a804d1caa0a5c60740358122016400a8d79019e348c01a8265181d00d62a08015080a00d467c85b3197a04ac718880f1b7e1d1c75c85330a560c3a01ac01515e605c4104803521fa2342067c091002a35e402680b51482303a05ac085019d016602c838f0099016606f84e70122005402c8d2918e205dc6c24059802a037c2738091082601646938c6f1bde069434b87490e8e35fc66087ef1b7e203c6f081270002290c65b8c1280b3104c00a80df09ce02446f785410e921c2416780b5080a11dc02c8c4f18ba062c62085b3187211ec009405989ce37bc3a482cf0e1211dc202801502b201642d9815c80b305dc02c415989ce37bc3a482cf002a056488881ef02d20f0a0acc15919b505a61e9811702bb05dc22b40b58826005406f8091016a313c7e68bba816b024452080b481bf037c048804d002a31c46c2841502ba30540428dfd03de087c42f8d4e82bb0054048815d02fa36020aec091002a105419e8d4f0216105400a84e7085e27943e18adf1985048e7c981750f3d037e04880df009a02146fe821f0826139c00a842f0e921c24167812318de11dc62e41238826139c21787490df2005402680851bfa087c0f78d5b024633f467780d68247104c273842f0e920b3c384801508ee25ec2828ce881bf024400a80df0826139c21787471b7e02d441c854a816b279420984e7085e1d1c6df874f0f221d2437c82cf002a29245228c130a8210cc1248aa3038a421478e81330a2a002c006912d03da02d417e40df98de013c5dd40b7837e05a2048cecd012202dc0ae40c9855613ec7aa40b782f205b40268091016e037c45b81230192367c68884e11521048e05b8345188a07ec56340c9809a22dc06482971a19037e0bc816d009a024405b81231b3a037c6408135085e1f0c19a8d1b21a505e60b68091009a12a40918c23177e309c61281350eae100c45b8be50c9e151c12481f91546300c36988350f222084614416d8122048c0b68179009a26cc085803f07b6322c6d38fb707da0a541e34179809a26cc0b68091016e048c0bc8c871ef2152c3a38007113905e605b8f790a961d1c00089f082db0134254812308be024402684a9024605b44d9804c82db30ac0b68bc282eb001445241238122155c091815d84a20234254804c8247024402684a9024605746cf8c2719063d34497874900021b020aec123009a12a404880b90a0205742a081750406405a0baca4118fd057661180c9177d048e0488123016e013c02684a909ce30b45e28475085e24bc13d8746824701341ed803f02460734707804c8247048c027c203009d048e04880b71ef21d24167874709ce013409181ef02ba02146fe415d829205ec2324149864e2f9a091c04d07b63bbc4bd40b987b60eca027cf930fde1d24273842f07c6013a048ce5d0099013e46f8f92809b013c00a8091082a2cfc4158175012210540ae804f1686042c04883e3009a05740a4820f189902460c1804f009a057400a80b902f22e4420081230292083c03282590aae024427084eb03522e4c5cc87c9211a2b8a0c1c04f009a057400a80b902f22e442008a17142a05241078a89085e2d8c3a483b510661fbc16785010a121fdc035856301f63f4a0bcc04d02923f340ae40b9905602e40bac12307b2013c13a82cb0caa0c541f783ae8173057405c804d1f9a0522091c04f0246104c0ba4123809a057400a8149041e013c09182c5167e0aa451c82430a6e089a091c17907b2048c0ae84c7009a0524107804f05960c9467a8b4282f301340a4815d041e013c67a882b1751048e026815d0292083c02783530e921d1c3f782cf1b7e01a40358001000e05e41768b49082a048a0bcc0fb07d211cc2af849b02f237841588b4282f30ac45d44123809a0524107804f06a61d243f7812300d105760ae804f002a2ca4030840502f2060c5c8819b0353013c50b8a1509c213ac5c98b9909022b8c1ba862a833705240268f37079e39c4218850103a5060e2738015009e01340c1814882f305e4027801503522e445cb804d029213842758b931732120479b83a511060f3c5c08501033506a62738179802a013c5cb9009085e1d3c264879102f100c62cd803082f3052402681f7047a092c7a04163847606a46a9415d9056013c3b38b1f009a052468c8b2c8173013c026814902ee2d0a027c04d029202e4107883f0d8603140e383d70fca09bc0ae804e817302e40268163002a05e45dd41638172013412c81490aae071c1eb808b07b23efc47c859b067e075c13982b503b609f4335817112920d444988ad912a102e61eb8767047e220c280804d0292155c05c8f9102c62fba05cc1490aae1d9c11f888309fa013412c81d707ae071c00a826d02c60f4c117842d1f1e02e4649830903aa33a2136c23f1e4207bc3b388830a0200540a485451c9e405c8168cfa847f09b402680150ece0f5c0a48557047e10d40b182d31a9108fe02683d7080a08fc0a4426d880a1d9c1eb804d002a0524190823f90ba13120f8c48906e9069e202808f1eed02e63a580c50e921bbc0e38209004e02e20cdc20d2141062e1048db28293062c0a48329002a) (ReplayFast.packedGroup 6 0x2a5a177c00716150bb60038afc85a7001c17d42cb800e292a162c007183d0aee0038a4e856b001c60e42b3800e2bfa158c00716010aae0038b048553001c589429f800e2caa14bc00717a10a560038c20851f001c58a4289800e2c3a142c007160509f60038a7884f7001c5cf4275800e341a139c0071ae109be0038d9084db001c6cc4265800e34c212ec0071a6509460038d2c8497001c60c423f800e362a11ec0071b1d089e0038d888423001c60d4209800e2e72103c0071b2507ee0038ba083db001c6c641db800e366a0eac0071a5d074e0038c3a8397001c66441c5800e332a0dfc007192906a60038cc6834b001c662419b800e33320cac00716a9064e0038cba831b001c651418b800e35ca0c3c0071add060e0038b8e82ff001c67b417d800e30320bdc0071ad905e60038d2082ef001c5784175800e35d20b7c007173505b60038ba282d3001c5ba4165800e34120aec00719b905660038d0a829f001c5b24149800e340a094c00717c503d60038d0881e3001c5f940df800e294206bc00718f502ee0038c768173001c62140b1800e31d203ec00718d101a60038b4080bb001c5de4059800e31e202ac00718f9013e0038c50809b00e46e3403f87fa269a01ac113017500561128054800f001c03e801500ca02c40278059009a00d400b8577088e01740468c8707b600fc41e8859103a110c05c8c8100d2061c097837b0b4902c60268e5d002a00d40278059087501f600a804f00b2013401a80170aee2f0c254844680bb013c02c80350aee0174223406982fe3d3a027c04d00d201f4026804f04ba005402c881d18d5013e058804f00f902c600380150a2e013203ec04d1cd200545dd8059809a0164034c007095202c202cc04d000e016400a8035002e20746bc84e700fa304c69383b105e233f202cc04d000e01a4032808d036a001c0348065011a00d400b805901ae005402680071a460fac4408cda81af0974132406980d201341ed8f3700d2001c058c08d036a0132034c06900fb39a40264069802a01340038bf11a3203d202ec035009a0f6c00383110565001e01a8017009a01f4034801518de430401a801700fa01340348007002a31bc02e8c490052290c3f787491cba3d3c6434069809a01a4860804d00d200fc1ed8035107a110c212800700ba01f400b810b09ce211c0588a91000d02c672e8d1280d3013403481cd077a00d400b807d000e017420a83bb01ad01a603e8035002e005467e80070896017603e8035002e017402c8c8080bb01a401a807d000e005c20a805900ba1d243f783fb0f8601ac09581ff07f2334202ec0b100b201343ab805c80d301f40268035002e037c03e800700ca00d400b804d01620f6c40e8a9f1a1e00a402e87490fde2bac034405d80fa013401a8017007e0f6c144883d084a105407890f91b4a01742ca86571165037e40e8c8081630054026803500fa005c40e8d7880fb001c027807d009a02c4003881d017214042a28203202e397463f40cf8256423a058c0b1009e001a058c07d009a2074181407d800e01f42a28203006e10543c4846707121d3c76b806b029e10ba03ec3df0099017622a807c806f3bbc2ae4007809a00d400b8059006e02d40038c251786105402e8e5d050630ac221847509621dcc3a68f7880fb072c0ca405d806a005c0268037016a0a3c003c07d00ba013472e8037016a02c45e080cf036e07345da85451d460c9c0038808819f01346b4805c816301f402e8035009a00dc05a8e5d063e0f7c21280cf039a139c21787490e8e0b3c05840cf809a017472e8037016a00fc03e84e7006a0a0c227831f07be0a2421280f1032a02e421785011f6e1d243a383ef07e20b3c058821902de197417f86090c162c6a058cfb9029101f602e8035009a0a0c2278443006e02d472e831f007e0f7c144805901e22efc6119123026a3d343a48747059e1cfc25e84c1204e0fa4239864717a60c9c5f281cd043205bc05c85550602140479e860880bb013406a8059009a00dc05a838509ce01740e68207082a10bc00a874902522f8202ec059009a00dc05a838509ce0f7c02e8b83003600ac00a8bbb082a02c4497842f18221d243a3848d059e36fc193807d05de2f84093821903260cec07c40b193ca00545e7403780b2013401a8017006e07346b080b1184a035c5e1810d051e105472e8283122e30ac22180c7026a2b32058c04d006e35840e68059019e35a40588015053e2eea067c04d18060e142a282011cba308c05c8501202d02c600a8bfe806f01347348059009a00d400b83df006e30945e1828f082a109472e82bb185500de02c8035002e013401b8bdf127a02c42a285051cba405c30e4037806a037c02683df019e397418f8429006d033e27380cf02b22eec5da840f220505667d880150e922f8477785a6806f28dc51d8bb5006e2f9a067c3d11776033c5f040df809a2efc6018be5070a084c2828e5d0506308c22190171e9a0fa43a3873f0961033e20a842881632f7c0588bfe81231bd453940838b2a0a1202cc81d009900d6026881d012201640c6809100b20c0c01a809100b23ffc00a8d490106303c0848a411af2033c67c88b5079e0592067c211222e0d72041c059006a024400a8d49009a020c6918387019e02dc06f40cf802a35240418d2304862bcc6bc820d15ea)))) (q (q (q (ReplayFast.packedGroup 6 0x32bc3668317156d02ce00b80011ee613b4240882b056a0a5c787817d1052106c09083d2815f000402d821f049602b627680bc80b70f7c40e8f3704950076280844a800302b400b800104de0074104802500b60cf40d480fd1c3a0a040c383e30e220f642d183b280b7000400e8209002e09bc15880ad01a2089c085805b024e02bc02482d2815f026c03281131fee3e9c055816506720854146405b815a000400e820901a2089c53786bf1b7e026c00b826f0562210465787bd1b920fbc02482d302262c5c85e401d80020acc00b826f050a02b4032881d06be089c280810b003a0cf40d48b11030e06d46b4808d036e07341358164803b0d7c280881507e20fb440e83df01aa019404d8d1b01520b4c57689d11ad2017c26b829b011a11c42ca85eb015e3922000c0ad00ca005c09a80010112016c0a08105016603ec07e831103b2072c0d28cb910561b3400e87ef1d7a06fa059c41f119202cc04c4105826a107c00b807704f6065410181048167005c09082d3016609ec0e5802503fe0ff2059c41f04160a040ca405b8136034402d80fb0212042c05582d302de08fc1538cb9070a052202dc09b026a107c04c807708ea137413d805b05a6044c7fb80a7029e031c10a83ba81330a040b74001815a019440e8099016600041c483f68167207400b81cb047e2c440a58272800320740238135032213743d6814b03761afc37287651486057c0b08ae100020b5c30b80b2837736fc84c83da832304d40d2847d0f4e06ec35f817b1dc63af46b48251039a052204cc81507de0d7c1ef80d5015a026c68d809901520b4c07d8aed1c1e00ac71382410d99061607e828082970f7c1d783ed135e0a0a056c0ad030a101479b8e691b920f3c10f82df05a610ec00b82bd0296061c13781a9007206420a5c2d3002e052c181c2730342072a0a5cf430eca36fc65c814b03050b7e2028257011e1a1215ec43b080a005c11f817b044e05bc0d2803919721b3c0628de3029229dc1e9421f83821e3a0c2c0ad002e084415a824b083e04d423a81850282087c14f808919721f141c1421f849606141c48297008e137423a8135083e1e9c27289bb057a1d940b086dd093e2b8416b8f450b820024059c0b30eed061600b82b50136087c14f802d19721b343678709018a3d0c16981131fee029c09480c70386061210fc017056a346c1698f430e120af2056c017103a20ac263843b079e02b4143870119b22c74047821f067a210410d82d30d9e0314168c02d1bc60a72143c02d098e0f3c415843b104a100440e817d0422037c4ff808919721b3c06287371bc609e40948443003a20cc28482d30fee372c1bc82df052a0a1c3018302815b124c00b829f074a02b4380811f085d06ee65786cd0dba387407e82d082a71e4c657404994de1b146f286c3018a1afc6df86c70e4e042c012802d042e18642f683e307d20a0476e8f6b00b6128c0aa8153065e01242e281ba88ab0094209444f82124372225c7d307d2103a068ce3301a228d2223c10905010e8622981b0854705bc2f8816c839305ec2f88174803b124c0b8830d054e07240908141067a02ac47488e1003a171447583a1054510fe032833d0622386a21dc41b0f7910e61048195026e36ea214cd3d085110d6858890b095902fe05f834a86cf0654192854504020d9c3c4856088670bdc0614431869606fa171c5cd06250b561f78e5e813b0b8c04e42bd826a107c3668771195e0b5415e817c885f10240428ead18c609ec1ebc3d705a502b658e80ad053d03660e380d8836319542ca84270b1606c412683970bd61fea214c2d30c8a0e8c2148690861305bc042824a80df0b4c1008309085e11a4037442f885a06fa037c61905ee274c36f806f133510660168418885b0694013c619004d10a63098619047910660e3841887bb0f741284425847a0524309881e883307dc7c14415840617f2209c545040618442fe44118a0a21a4396907e810706dc041440f8c22156a1fecf330cd107662ea81d886930404885849d02e507661a481d916b10fee14b83f98a8a0d5a18cc193063206fa1fbc0fd03490fae17b82d287bb2af40bd43db995e064a1ebc209029e0b1c0ca43d383220b4a1e8c50503fb07f43fc43cb8bfe10da0d0c2f703410f261f883b4878f11ec14b42f9884e0be21dec0251c390eee2db806a819f04ac12386e7019d0ee670e818a87633bbc4e843ad8d9a1be42fd43ab863e02021d2c08f0e0205ba1c4c10102160a5a19ec12b06790c1625d8164800b10841248807040600140008304870b370475e437587ea09d21b5ce3910810d7609382f5073d045e08b82d286b309244c943579d161b347534353841a0f22013c505004e070c3ef41478226051a152c4210549040e08183f686a3106482240bd88021eca00ec01d0179007e086801e868f107c222433b88420cea12dc21700d908161c3820504b50d16186812b01fe00fc549838c867b04d40d4429d837e053c14e8274867709246ef896c866b090c3d482299c2a1ed20fcc1f901fe08a2056c48701590cce093812b0d560a5a194c73d0d990c9e6ef8cee800f001c573414d800e05320c7c007031d0c9600387d88643001c56d431f800e2b5a18bc0070fb90c4600389d8861f001c4f54303800e1c32180c00716110bfe0038d9685fb001c50d42fb800e) (ReplayFast.packedGroup 6 0x10a2043c0a106f1012e020829f001e03c420d801708320ad2020c0011cba0f7c0208f3702f901061ef8f370072106c1d48041002e02f402d4041800239740208e6902f90106734800100b6003c078808d00810126246872a808327fc06f8017056a12341ef85e90a8a0d8c14a812919ae12b4229813d10fd00761068260801f003c0328001002e012402082d30622012c2498125003a021c04b81cb04f604ac53786c70d7e1bf46de8102812f01942498125062202243df82d3002e109c10b8619051a235c322823507960fbc1f880ae810f39741398193042e04ac1b280931c41007600780010092010416980650622012c00b8b110396085c7c982dd024e0074066404b802e021c10b806b0d8e1afc37e8dbd009606e4055409582de20ac0c1404b9b7e012c21385af034a065427684810b95012e72e881d02f616bc0d240418092003c00080170096042c0208301039604ac588824704e61b3437383d90b42397422888751b9200ac13d851307660fbc03d8a6f0a0242c436386bf0d8a09b4122816b1b7a379427490cf09f240340678161012e025430782d705150106000800f0092012c04c80cd0082049c0958195032629bc1ec84510d8e1b1474483b308ce37940cd850102090106025825901de010412386cd01ce13c40f886550b2a0e6433a86a30c5a188416c81b10cc2114c6d582371d8a060a073c10b08f60c74001825901de0a3c0ba816d07b229bc14090690d8e1afc1f183b30de636f428084f9040607f417a856102b2182c0f2885a8083042c12c80ef05f606540c98a6f050216846e486c507c201041f88de5204206c40cd40cd82162c441798195024e009453786bf0d8a36fc6f28837046e18940cd861120420fa420a40998002003c024804b1cba02640c9881507de0fc40018175015f093c21a400388f6042c27486112042226c3b280031b7a433a04cc00f00020124025810b05e6049c333801d9622042c36386bf0d8a119c6df8de5106e08dc312819b003a0d7a025c0170096021e0e5823f103a20ac13d83bd04e5012e043805700960bcc05580af02de02640bd802507c20f8c1ec806707661afc2808dbf1b7a3b1407381df1d2902be2768481024220a2055c1a51056064a043c25901de109c093812b05f6069420084ed09022b8c34f84cd0c6e066c226808712e5015e07d80fd034a100437b404b9cba20740bd81a504062c1a024c00f0002005c246805701560b4c066804b009209ec1398a6f0b42114436386c50032335c39386e904da07fc00f4049800202ac169800f00ae042c2498065042e3e4c36386c50e4e1ba408d80010092178466b828e8093003c02b800101560b4c10b8f930d8e119c30c80cd04b203bc02480af0a7e42541e4404982da0aa4024404b801e019400080cd01560b4c02b810b0926123400b841b009609ec53782810d8e049c393839f095a0bd4136838b0c2a07fc196404b8072003c0328001019a02ac16980570216124c24682170c323e4c16e86c70d86049c39380c5073e12b417a90dd065a05b40aa8151004a2744778804a819b000405582d3001e015c085849300ca005c12c80ef1cba03341398177042e20547c983f10d8e1b1405787270dd205d408dd0dd06ba10f2066c3df008e000405582d3001e015c085849300ca005c12c80ef01ca0bbc18082ab102a0fc4057864504da0e2c30a8153024e04c404d80d5073e0d7c05482f505322bb4170832b137e25c439182db1b7e033441b83690dad0396085849300ca085c30c8f9305ba1b1c0938727073e0bd41968155076102ae00780570002019468d808904b203bc07280ab056e0b0c0968176820b042c22540e59a36042c2468427083602ac17e8679024e0a02059c4e90c2234742d54057801e000400b825901de02cc1698105077e08fc176816f042e1a2436386bf08ce1c9c6df80e5024e04f4657817b07b2114402b8cd7214e1092072c2d3002e08fc10b848d00ca0e7c25680e4820b003c00080b305a60424032801704b203bc72e881d02f608fc1768217102a01ac16e83f10d8e049c0578727073e039611e82f5089d02ce000800f00ca346c04480b305da02aa059c48d09da046c414400f84b203bc000801700b6124c059810500c210142dd8e6902660c5c8348dc9076a1404169840500de0de4007830280df0bec0d08176801f0b4c249800f00de060a007c6190926106c14e8213029604ac23d80e506ce003c736414b885a0652099ce6905bd04160598297002e016c15a8001020a05f41ec84510a8a0ebc1d983ef0a0242c414a910b0b5a103a082c03908360ea400b80bd87f60ad2059c001016602f40e0840505f102f6059805b002e09640778001056a037c044906901560b4c30c80bd015e0fc42aa83c905b208041bc85cd102502f615a82d30c32043404d8493052a19141c588d7128e0db417583428157026c246806304b203bc4f78113217a0ddc17280a7015604ec1268e4506620ce40d1827e8167016c249801704b203bc00080471cba0f7c04d881501aa346c79b835f01520fc405382d3056a0aec16580df02fa0a642e88aed015e03ec30c841b00720a54189838b02a6049c09981311f660bd4170832b12e226fc39182db1b7e033403f819d0dad02be1d08cd680b7005c057805b0166092c11f81a505be1d9c09582d302f6)) (q (ReplayFast.packedGroup 6 0x149c0d9837b052d01ce0008005058a05f428c80390752150421085010a42019406a83df08d6110c1e08735059e1c4c84f8497093227ca032c519000a0a7c0448fc512aa12544ae404580020602021c1ef03d1006601682430afd00160028019008a01cc834804302de0bf449b840700ee2b8a021c005008615dc00c8065004a01d40458ecd0806225c22483b503ae063c1e78521120207441904075800a3b3412c80ef00320114834800500ea101c27687b315c60b2403bc6230a9101d6039804311ba05ea039c01900ea01cc0ca80430a8e2142039c01900ea010c21082490a8e0fd4091814f03fe3fdc169405b884601ca002c05b000a010c00c8045105602b4263827303960f3c2e4406f89da1204200882510522b8c28080fb0242182c03382d300de1b1a002c0050142010a002c04300ea001400c827a80eb010c0658a6e80b70014021c001003207ec012805b038a010c0f6882b0771010e000805b038a03f4095801903f601145888281031610342d084510085016e0008019008a016c0c0818a80870f6402183c511520eca02dc001003207ec02280ad03da042c20d8281024e123485e82d3013603e405681ed14de1b1437486bf0e661b1c39387bb03fe007c0ed84f10736110c13c40198002017c000801903160f7c40e844903da0bfc0858b1104060b740e281351a36016c103401980320f7c224800506e9017e40a83ed03320d7a00cc81d00be00640e684210492151c09181ef03fe345c169405f9a2a0282029c24900a609a200cc065011a0354440881521f60f7c1f9801900be02740544045812e01d403b8137008a10840c2407780ee025403a8045097606fa03bc09700ea011404c889700ee0286002823e813302540228099000a225c0e54099812e025403a80651e4e04dc36686dd0df2040c1698121011205042ea4097808a025c0b28005112e09ba04bc045013201d204ac075008a025404b809982e20c1204bc095012e0b4c7fb8164812f0254068822700ea0094022810f0196019a04ac0d1012a01d40228421026a111c16984bb1fee052204ac07700e901ee23a84da80eb0114002827b041204d45328897029d011603a8001004a00b403d804516e2081a022c075000201ec06d8025005a081c0f6882b083e3c9c09b84c703161b3c1e780c51bda223402280c71e4a10fa03dc1c500f603440f6407b804a00b4166820680eb00040fd406f88ce449a02bc2491d05012e11d8e828093065472e81a8808b070c07a404180020bfc432824304f63a0c41b826f1cba09ca01ececf05a500be17f81cb04ea11ec17b86fb1fc5003e12d8de70311000e20f810708890006022800f0082005c00080490006072c1328273025603f4228882b047e091c3738dc902e60fbc858826c8007012401780030082083c7c986c7099201bc35f8dbf0dfa0114000823b0a8a079c00582ad00f615940c9402f8082000c1078049008a00f405580951dc600b436386bf0dfa36fc017400380820124022800f000206340bc882b04a2000c6e48ee901450126022800f0082005c02481cb0b620992024c045007a003c0208abd031a0ef40b44045809600f40208065001e023400b8001008a0994139827b009216842288025047e006466b8a43021609b419f86c509d20e44374894302c20e8c09381ae808b012c000848d007a003c020804500ae083c7c986c70d7e13246df806f19ae12b422881270ed2060a037c041092600f406c82a280af042c0b4817914de0f6422886c70d8a335c2338de501463bbc2254045809600f40208001012a011441f820f0d8e1afc2648dbf091a08ec76286a1024e12b40ba882b0479012e020800f002e012c08580571162099202bc0410096042c45880410096042c20d8001091a00f40078169004a0a0409384ad0826028a025c0170096012411f404b808a2af40204049815a0002022c00f000202b4128403d80820194007808d002e000472e83df103a0114024817b02f209cc0c981c9041e04ac278836501260354440826308e200f445e805e8093011440e800f0082005c00080491622072c55e818c809308fc12881a500ae083c4574045903a000472e804100ca003c0468017091a0114025817904e605dc50e810b0392083c0358cd709e212b436384530092049c2338823039e05fc25085050052392c0058e1a80970104022810b1162012c0228041021600e420d8001091a003c00b826502ba00a410a8e1b024e12b405980a280b70394169404b8082019400782f0808b000440e8e5d0082003c00b83dd047d010600b805b001e010403a804b00de01143b38179030609cc0bf802d1e6e0b7c1e7841105a501162028dc9008901be0258075001e005c02d8001056a03c40be829708a204ac1a482951b920fbc858404b80ea003c020808f002e016c24983b70836012c79b83cf008a075c0c7899d05a611a44838619039609ec13a812b028501160308001080a16ec022800f034e0b4c037892a80eb003c020808f002e016c249800100c6025c04c84050382148c2dd82d3045e10dc050829105260abc15c839d00e9028620280630b761d9c0bb80868133025c007801700b6000415a80f102fa114466b85e90529025e031800f0082023c00b805b092600041db804b080a07042918867008a16ec0f780fb045e021c2f082ef19ae) (ReplayFast.packedGroup 6 0x1b5470c4007800a000c00083a900be05f2001c00705a6095c0014007821a003400180150842001c2a08619002600b4010824904020cec03f84310d9a086c44882cf0df2262c2b08e6104ce20b2010c00d000e004c04d802d002a150402d86190006008418682010676059410d8ead05aa263a010c30d000609640778061002a0004523848d027a04ec4ea8e5f060e16a40154013802a150402d8619061a000c12c80ef00c20004009809b00420bf41048a47091a04f409d8e5f005706ac1ac4021810a24fa009c0150a82016c0048012800f00340038003000201341378135004209ec0428e7d01c200ba010c007009a09bc26e8135002a10841b580c70bde01341378cb90d9a1b7470b81ca801b001c00a8421022200840e5800d02560bdc0168860804300542a38249022210841a5805b002600b403f8b7f0d99004e0398048801b39a413d400980ee0034210804b00ed001e00185570f0e088c72a8a5505a603ac07d8007005a00542108249064e00b400a8421049201fc36686dd1c2e225c0df4007802a10840ca83250256013423d8249087200244304003802a000c21080070042020400380e1011e00840098d1b05a50086003804d01c2327c04740078042013400380210002094c00a8003048609bc0d4833d02821e1c08082d303e600fa010c01305a6047400a80030a82000412980070486108402881a903ee17a4740816303361c0c28084f104be00ac0478e5d00420c62015c8cd02b6247a009c3ff0005001e0018015084211d44a086cd000e00ac00981ca8057000400384b3002a000c4a086d10ee6108409b807b0061001e00180150f0e0dc41694003802a0c7c0158265009a1e1c0ea82d30072063400381070006002477b4039805601340ea8265002a04440758dfb03de3f840ae402b802a151c18f80950136044404b81d5091a00e407b808f00560bd403886f90085025e00a8547012a044404d84b308ea016c09a80e105a60a94047815d01aa3e5204ac0150a8e0c7c2108051031901de23d854108420d5c2f180090dc6433a02dcf43082e1d92028c095001a012e008894a8073005403b8e5d079e1edc0bc401580020014162805105fe1e1c16980010072081c09a84dd002a09747ab86e51b7e012a00ac00100a20bfc00a81c5000a04e41624051800200540e28005058a01445348545000200e4103847505a63d0c38c876480a3000401c8051040d00e604b8001002a071401c809904b900e60008015038a00e420f82070836062c72e848d009a00141628259047607dc2f48253011e076c4848315044a0b4c30c8387021a24a4345838c8073000400a81c5000a0b1401c805b040e027412e80818476123465b872f024e0bd41d68080813b000400a81c50133000400282c5043604441e1405b8072000400a81c5000a0b14259809901f6016c75683ef021a051c16940998072026402d8001002a071400282c50222224204cc039000200540e28005058a016c04281fb026a13747ed836a80b70004028c36f04b900e60008005058a00540e2895b05fd00560008005058a026406d806105120d8400a840d0836107c0c582071cba014417a82f705a6411c1538a77023a089481b808f07de0d541ca83730072016a028c001002a107c103841b031639740fd804d08a21034095809901b60a241b08005058a13e473c86e11b7a097423387650436442c0ed84f100a213341cd83ef0916196453b830b043a0b4a028c06100720dfc18a83ef14ee1f9c16940398726114409f805115310056000847b002a081c026803903f600b470886cd12960044438403980020054103804d1cba062c01c83a907f10056000810101320014162809d03f6028420582ff0a3e3d0c00a82d28143000404c8005058a29dc1ad82d30646097204ec0010202026400282c5005a28841a38011013a29dc1f5409d80020014162840b19d6151417f40998002001416280f5012e081c20f8137080a3cdc40a83cf08de07ea04bc0010132025c0e24099808a327c10f4097800203d4022812b080a3cdc6e48815079e062c0fd841b08dd00ae3668249084220340154077808a108412480770d9a390c65b4077809a01141678daf0a0223440f78201022e0f0a026c0451e6e0f3c03b809704e6000402682fe812f0f6403b8e5d04f6000417f8421049200b403f86d30f22151c43a85130af9012602481928057151c12484210d9a1e3403f8e59010200ac0c18127084611441e6858100b502560958e8b01e5023667782d280ef0114000808d1caa01dc766828905fa23740bb408d8002094c022808d0492025c16980991a2a025472c86cd0da61be43c88cef06a2057204ace5d012a05e204cc08f1bfe063c0eb88f2812b397468a8094812f1e1c0224095816e05fa046c04500020974766818b03c6022e3c382d280ef225c022800504ee3b3452a822308160184000906901d60474224854905a60f3c0a2840d00ee151c026819303f205fa03bc18b0342071203ac2490a8e38ac72c4073849208a472c4045800a0114032c2b5000200141628ecd071e05f446e829e808b000400282c50926155c2a0804502fa146403284f1052a166430880730a02148420789f50f020b8c1e3890e80e70ecc1af8463011207740744065800a05f401c83a900020b142a0842100e60d7c0328357035a))) (q (q (ReplayFast.packedGroup 6 0x116022800a807b010c00a8047147e00aa008c0350056010c00a804714de005401286bf1b7a004401e8015083a11d42a0802502161b6401f802d022600ba023c013008200d40218015215600aa022c043002a00ac0fa803511560052021c009005501067668018807f001c04440319f26379c57040098062004c00488970045002601880130816001c0048dc907ce006201cc0310026000c0ab80338472000a018c0070072008c01880030812047c3808ead011d00c601880070012101422c83af1b9200b41e7801908f600cc17340318072008c003808f208e00c4169403b858e00b201cc5050122001c1e880088023004483b4035800e0022018c0070016023c6ff82a1002500be03387c11bb90006000827c805b00040e9402b8002035a014c0010175008e00080b8804300045074019800201f200ac00100b9004e0008058801b000402a400b8002013a003c001071e0164003804f1cd2017400580ed0171002e73482f1000f0004003838f00b1001e00a8001001a02e400386c70026002c035805c802b0004005820300b9001e0008467001a02e42a281cd00160174101800705a61f6c2ee40078002119c005805d0406001c05885450c3234742b0400780021bf400a81d30e4e003405c854500260734005805d04fa283c01082c1057e00a400c8023215202ec16982f7000e07a422790df046e0154093839709de19641c084d11c02129a014c001090202ec011c001002a074c00680b90a8a004c0e6800b00ba0064854802905a5008600086fd002a074c00680b90a8a004c005805d0042008c090848105a602ec014d06f05ee001a011c0010042048416986fd002a074c3938467001a02e4009800b00ba0bdc0038ffd089e02ec02a84ef05d1008600086fd002a074c393800d0172004c0e6800b00ba151400c90a905a60e9c17b8007131a3ff422790df01760154277899902aa265c13888ce803307340b381eb03c20faa00ac001001a02e4005805d04fa283c0318487022a1d7c04d85f705ea034c01d85450406008c0f540138002002c02e827d141e03f4084810b03a60b4c0588487043200d2006c001001a2074058400d8002002c02e85450a0a0854014810b094a01b2005c3df0002358405c8e5500b202d416980851cd6000438080b10c3210cc06181d305ea10ac7c44009800201a2003c6e10cca1bf436287f11da500162338e04800702c4000c019000a001c009800b0002000c11381ed1cba0cd40bd4005903a00340038001000a20ac162829f001205f2006cf73001a004c40e8208801b001c009800b001a18741a980130002081a006c0130002081c7c880070026002c5148164800f001c00a801303a9001e006800707ca006600a80190842004c104883b002a006400680130d9e1cdc7d5882b030d005600a8007800a00840be8019001a146440e829f0666001a010c82b001900660008005058a004c0008207002b3dcc006c001000607b40068003000a092a006c003002a00340bd40158006004c113800108b9004e00c802104b2004c02380010006005411681ec803300ac00ac0130042002c2a080190c92096425980148043004c2598003000a0084143824a8057000400282c48043000c0108251000600ac22c81a48057000400181ed002604dc2028dc902f614640034021802600841a7801319721b3c0628c6305a6102408f8ead008e107c00585571e6e0f3c1684013805612cc0058003002639a40b7821f023e10240b48c631d5a0f5a009c003000a004a015c003000a096401580138026092a015c0031cd20e92010c4b30016000412e80210a821924415831b02f1008600580158002155c018400b800a002c0324013903a0a7a005c00b00261e1c00a800300421b3437c8001011a07b2010c003002a008472a816f0002229c0f640218006005400081ed04a200840b7802b002a000c1288001065207b2010c001000600540f68243037a219436984c90f0e081416940158232055c11582d3023e000400a81c5016e063200ac0ff002a1c040498978802700040058003047e0bfc00986cd0df2417c4314013802609ec00088a705fd004e001823f002609bc09a83e500020bfc0058171061e193a009c0031ee608fa005c0130016001415a8003047e3364000801300160bfc00282b5000608fc7c882d3043609940208a710da5002e0058005000622fc125400b81160004001822103da37fc0028021061205bc128814d070e002c6ec86fd0da600ae02b8797044e39740bd400b8002000c0f6842100160372010c001000607b41248421005a01fc36686f90dba011c6fd80fb14da069409582f70492151c0cb40158256000412982f701c61994368802104ba0e1c11d8014804310841d5401583e60d12009c013000600140948f730291004e13a80030292059400080f5000a04a400a815d048625043688773163a06fc5308012802b000c0a4800502ae04a2009c11f0f0e336431781ef11121fca006c4210a3201d2004c33710c9001e1ea83408007000c0028015008a0844003813708ea0024029817c8013005400280031d9a0ad40048007800a000c0328007002a15040028003008a084409a829708ea108414f80891972016c04d86cd05a61c4c39d811302fa1f140538dc9033e3f62003c015000a000c0228211026a11d421080070bc6) (ReplayFast.packedGroup 4 0x186400e8595003e009c0028061080a086c0038029084e0f2c018802d04620bdc4e94031880a01842dd80210002021a003c0050022005c009854505a640c43b38018800b004400b8013006a0054012800701f6204436382d30c320012013c03905a500760058011002e004c1698619006a071c1c3801d09961c12003c035000e008c00882d3002e009c0094007800e00c42028eac8063001c00882d3003e043400b80130c32003c00684930042000401a8015007e29bc01887bf11ae1b1c35f80290dfa36f421380bf079600b41f783f11cbe027c0d8400785a604340038011002e004c005808f041a232c43382328073008c00880170026009c01a400f800e003c16f8011002e004c01a84550029003e3358011002e124c322800e803f005c1008012801f0b4c08684e90022005c0098611006a00e400a8a6f004a226c10b800f0d8e1b14239802d0e4e1ba404d801e80730b4c1c5810d09d2004400b80130c2219ac2498039005a026c08889a1133e13d4246836d0e5e0bac17080a48073004400b80790025006e008802b006a000c01c80150036004c2a0802500dd006e0158011000600d445f804107ce008a008c011005200f4022803500860054023802b004a3b3c52186bf0e663eac01182d3003211442d0821908460f641e2801b0191)) (q (ReplayFast.packedGroup 3 0x11040064007800a00ac004803f002a00a40008003005a050409780fd0a15001600380050029001e01a8025002e004c2a2820310361b1c233800104aa000a002c005004604cc16980010006005c0098029163a00ea002c005000200ca002c0010006086c66c4001806a004400b8013000e005453786c70de600041e88022800300040148011002e004c0038015006a29bc35f85451f8e006400e86c708ce0f6401b4001800e005401a8a6f0d86031401f8025000a003c00680110042000400f80190fd637b4041800a803f19541a68314803b001c00a8011002e080c009400782660016007800d0022005c009849305a6) (q (ReplayFast.packedGroup 2 0x1c2a7802c800f001416980db000d0016002802b0052002400a800b005a042401a80250a8e421c1be400b800a00ac0048015021200fc01a80250052107400080030016004c2a08a350d561d7c08a80c10c0a00bc46984b911b1002e0008003090e00140158009002a042401f80290ebe045430288d90c92) (ReplayFast.packedGroup 1 0x2801b084e0004001800702662002003c03f000a006c00b80130002000c3808015006a00942a2806e800b0004001800505a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29244 : (runProg 6 (evenMask 217) (s29244,get4 s29244 0) p29244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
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
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h56 h71 h74 h80 h85 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u108 (R u98 (R u74 Z2158 74) 98) 108)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s29244 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4182,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1104 21),Z5966,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z6984 u104 104),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4546,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1249,(R Z6158 u71 71),Z1249,Z1249⟩,⟨(R u101 Z2304 101),(R Z7160 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3285 u56 56)⟩,⟨⟨(R u16 Z675 16),(R Z4794 u8 8),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1483,(R Z6611 u104 104),Z1483,Z1483⟩,⟨Z2541,Z7538,Z2541,Z2541⟩,Z3539⟩,⟨⟨Z907,Z5077,Z907,Z907⟩,⟨Z1603,Z6830,Z1603,Z1603⟩,⟨Z2832,Z7789,Z2832,Z2832⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4258,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1136,Z6010,Z1136,Z1136⟩,⟨(R u37 Z1974 37),(R Z7015 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3188⟩,⟨⟨(R u65 Z450 65),Z4642,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1331 u10 10),Z6284,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2353 u38 38),Z7334,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3313⟩,⟨⟨(R u74 Z716 74),(R Z4820 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1512,Z6715,Z1512,Z1512⟩,⟨(R Z2641 u116 116),(R Z7652 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3596⟩,⟨⟨(R u27 Z954 27),Z5176,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1655 u80 80),(R Z6861 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2917 57),Z7836,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4354 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1156,Z6058,Z1156,Z1156⟩,⟨(R (R (R Z2143 u10 10) u34 34) u44 44),(R Z7086 u71 71),(R (R (R Z2143 u10 10) u34 34) u44 44),(R (R (R Z2143 u10 10) u34 34) u44 44)⟩,Z3208⟩,⟨⟨(R u91 Z557 91),Z4726,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1388 91),Z6458,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2407,Z7367,Z2407,Z2407⟩,Z3373⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R Z4852 u8 8),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1537,(R (R Z6740 u71 71) u104 104),Z1537,Z1537⟩,⟨(R u37 Z2703 37),Z7681,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3666⟩,⟨⟨Z1003,(R (R Z5386 u56 56) u106 106),Z1003,Z1003⟩,⟨Z1791,(R Z6896 u71 71),Z1791,Z1791⟩,(R u57 Z2952 57),(R Z3979 u8 8)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4462,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6094,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2259 108),(R Z7122 u71 71),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3258⟩,⟨⟨Z628,(R Z4771 u8 8),Z628,Z628⟩,⟨(R u91 Z1421 91),(R Z6502 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u16 Z2444 16),Z7507,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3447⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4886 u8 8),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u27 Z1560 27),Z6795,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2778 u38 38),Z7722,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3724⟩,⟨⟨(R u21 Z1046 21),Z5521,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1879 37),Z6950,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4035 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4198,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1108,Z5982,Z1108,Z1108⟩,⟨(R u101 Z1940 101),Z6990,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z3155⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z4570,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6238,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2313 101),(R Z7165 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3293⟩,⟨⟨(R u16 Z685 16),(R Z4799 u8 8),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1498 u85 85),(R Z6619 u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u98 Z2577 98),(R Z7544 u104 104),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3550⟩,⟨⟨Z918,Z5086,Z918,Z918⟩,⟨Z1621,Z6836,Z1621,Z1621⟩,⟨Z2855,(R Z7803 u104 104),Z2855,Z2855⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4274,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,Z6026,Z1140,Z1140⟩,⟨(R (R Z2032 u38 38) u56 56),Z7026,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,Z3195⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u106 106),(R Z4658 u56 56),(R (R u74 (R Z509 u66 66) 74) u106 106),(R (R u74 (R Z509 u66 66) 74) u106 106)⟩,⟨Z1351,Z6358,Z1351,Z1351⟩,⟨(R Z2377 u106 106),Z7340,(R Z2377 u106 106),(R Z2377 u106 106)⟩,Z3326⟩,⟨⟨(R u16 Z725 16),(R Z4824 u8 8),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1522,Z6722,Z1522,Z1522⟩,⟨(R u52 Z2649 52),Z7658,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3613⟩,⟨⟨(R u91 Z971 91),Z5210,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6872,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2935 121),Z3875⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4378,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1164 21),Z6067,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2194 u44 44),(R Z7092 u71 71),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3219⟩,⟨⟨(R u16 Z570 16),(R Z4751 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1392 91),(R Z6464 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2427,(R Z7374 u104 104),Z2427,Z2427⟩,Z3380⟩,⟨⟨(R Z776 u71 71),(R Z4858 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1541,(R Z6746 u71 71),Z1541,Z1541⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7699,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3690⟩,⟨⟨Z1018,(R Z5413 u56 56),Z1018,Z1018⟩,⟨(R Z1814 u97 97),Z6918,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u121 Z2974 121),(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4494,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1234,(R Z6106 u71 71),Z1234,Z1234⟩,⟨(R u108 Z2269 108),(R (R Z7137 u71 71) u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3263⟩,⟨⟨(R Z643 u5 5),(R (R Z4775 u8 8) u106 106),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1425 91),Z6514,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u16 Z2451 16),Z7513,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3472⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4898 u8 8) u56 56),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1570 27),Z6801,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2792,Z7731,Z2792,Z2792⟩,Z3746⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5656,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1885 37),Z6956,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z3075 u44 44),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4222,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1112,Z5987,Z1112,Z1112⟩,⟨(R u37 Z1960 37),Z7004,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z3172⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z4602 u106 106),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6250,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2322 101),Z7309,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3299⟩,⟨⟨(R u74 Z702 74),(R Z4803 u8 8),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1502,(R Z6626 u104 104),Z1502,Z1502⟩,⟨(R Z2589 u116 116),Z7555,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3566⟩,⟨⟨Z927,Z5104,Z927,Z927⟩,⟨(R u16 Z1626 16),Z6850,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2887,(R Z7809 u104 104),Z2887,Z2887⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4290,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1144 u85 85),(R Z6032 u71 71),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z7035,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,Z3199⟩,⟨⟨(R u27 Z518 27),Z4674,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),(R Z6372 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2381 u106 106),Z7347,(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3341⟩,⟨⟨(R u16 Z729 16),(R Z4828 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1527,Z6728,Z1527,Z1527⟩,⟨(R u52 Z2656 52),(R Z7664 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3620⟩,⟨⟨(R u91 Z980 91),Z5315,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z6882,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,(R u121 Z2943 121),Z3881⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4410,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z6072 u104 104),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u108 Z2201 108),(R (R Z7110 u71 71) u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3236⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4757 u8 8),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1397 27),Z6483,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2432,Z7385,Z2432,Z2432⟩,Z3386⟩,⟨⟨(R u16 Z783 16),(R Z4865 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1545,Z6768,Z1545,Z1545⟩,⟨(R u101 Z2734 101),Z7704,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3696⟩,⟨⟨Z1032,Z5447,Z1032,Z1032⟩,⟨(R u52 Z1824 52),(R Z6924 u104 104),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u121 Z2981 121),(R Z4002 u8 8)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4510,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1241,(R Z6126 u71 71),Z1241,Z1241⟩,⟨(R u108 (R Z2275 u106 106) 108),(R Z7143 u71 71),(R u108 (R Z2275 u106 106) 108),(R u108 (R Z2275 u106 106) 108)⟩,Z3268⟩,⟨⟨Z665,(R Z4784 u8 8),Z665,Z665⟩,⟨(R u91 Z1429 91),(R Z6572 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2467 108),Z7519,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3491⟩,⟨⟨Z883,Z5010,Z883,Z883⟩,⟨(R u91 Z1585 91),Z6818,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2802,(R Z7773 u104 104),Z2802,Z2802⟩,Z3752⟩,⟨⟨(R u21 Z1096 21),(R Z5779 u56 56),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1892 101),Z6973,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z3106 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4242,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1132,(R Z5998 u104 104),Z1132,Z1132⟩,⟨(R u37 Z1970 37),(R Z7010 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3178⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4626,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1307,Z6270,Z1307,Z1307⟩,⟨Z2335,Z7315,Z2335,Z2335⟩,Z3306⟩,⟨⟨Z706,(R Z4813 u8 8),Z706,Z706⟩,⟨Z1506,Z6670,Z1506,Z1506⟩,⟨(R u52 Z2600 52),Z7638,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3574⟩,⟨⟨(R Z934 u66 66),Z5131,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1647,Z6855,Z1647,Z1647⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7816 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4306,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1150 21),Z6046,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R (R Z2112 u97 97) u106 106),(R Z7059 u71 71),(R (R Z2112 u97 97) u106 106),(R (R Z2112 u97 97) u106 106)⟩,Z3204⟩,⟨⟨(R u91 Z544 91),(R Z4710 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),Z6390,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2394,Z7352,Z2394,Z2394⟩,Z3355⟩,⟨⟨Z740,(R Z4838 u8 8),Z740,Z740⟩,⟨Z1531,(R Z6734 u71 71),Z1531,Z1531⟩,⟨(R u52 Z2667 52),Z7675,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3649⟩,⟨⟨(R u52 Z996 52),Z5352,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1773,(R Z6890 u71 71),Z1773,Z1773⟩,(R u57 Z2947 57),Z3888⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4442,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1201,Z6080,Z1201,Z1201⟩,⟨Z2222,(R Z7116 u71 71),Z2222,Z2222⟩,Z3247⟩,⟨⟨(R u108 Z611 108),(R Z4767 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1401 27),Z6491,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2437,Z7501,Z2437,Z2437⟩,Z3433⟩,⟨⟨(R u16 Z790 16),(R (R Z4879 u8 8) u56 56),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1549,Z6774,Z1549,Z1549⟩,⟨Z2762,(R Z7710 u104 104),Z2762,Z2762⟩,Z3715⟩,⟨⟨(R Z1039 u116 116),Z5461,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u108 (R u98 Z1846 98) 108),Z6930,(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4014 u8 8) u106 106)⟩⟩,⟨⟨⟨Z317,Z4530,Z317,Z317⟩,⟨Z1245,(R (R Z6140 u71 71) u104 104),Z1245,Z1245⟩,⟨(R u37 Z2284 37),(R (R Z7149 u71 71) u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3276⟩,⟨⟨Z670,(R Z4789 u8 8),Z670,Z670⟩,⟨(R u21 Z1461 21),Z6596,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2511,Z7533,Z2511,Z2511⟩,Z3519⟩,⟨⟨Z901,Z5066,Z901,Z901⟩,⟨(R u91 Z1592 91),Z6824,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2821,Z7784,Z2821,Z2821⟩,Z3763⟩,⟨⟨(R u21 Z1100 21),Z5954,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1901 101),Z6979,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z3117 57),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4186,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1105 21),Z5968,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z6986,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z326 u5 5),Z4550,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1250,(R Z6159 u71 71),Z1250,Z1250⟩,⟨(R u101 Z2307 101),(R Z7161 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3288 u56 56)⟩,⟨⟨Z679,(R (R Z4795 u8 8) u56 56),Z679,Z679⟩,⟨Z1489,(R Z6612 u104 104),Z1489,Z1489⟩,⟨(R u52 Z2552 52),(R Z7540 u104 104),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3545⟩,⟨⟨Z908,Z5078,Z908,Z908⟩,⟨Z1606,(R Z6831 u104 104),Z1606,Z1606⟩,⟨Z2837,Z7790,Z2837,Z2837⟩,Z3811⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4262,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1137,Z6017,Z1137,Z1137⟩,⟨(R u101 Z1995 101),Z7022,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z3192⟩,⟨⟨(R u74 Z497 74),Z4646,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1332 u10 10),Z6286,(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R Z2354 u38 38),(R Z7335 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3314⟩,⟨⟨Z717,(R Z4821 u8 8),Z717,Z717⟩,⟨Z1513,Z6717,Z1513,Z1513⟩,⟨(R Z2642 u116 116),Z7654,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3598⟩,⟨⟨(R u91 Z964 91),(R Z5188 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1656 u80 80),(R Z6862 u104 104),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2929 57),Z7840,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4358,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,Z6060,Z1158,Z1158⟩,⟨Z2170,(R (R Z7087 u71 71) u104 104),Z2170,Z2170⟩,Z3209⟩,⟨⟨(R u91 Z558 91),Z4730,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1389 91),Z6459,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2414,Z7368,Z2414,Z2414⟩,Z3375⟩,⟨⟨(R Z773 u80 80),(R (R Z4855 u8 8) u56 56),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1538,(R Z6742 u71 71),Z1538,Z1538⟩,⟨(R u37 Z2708 37),Z7686,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3668⟩,⟨⟨(R u52 Z1005 52),(R Z5393 u56 56),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1799,(R Z6898 u71 71),Z1799,Z1799⟩,(R u57 Z2953 57),(R Z3982 u8 8)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4466,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1229,Z6095,Z1229,Z1229⟩,⟨(R u108 Z2266 108),(R Z7123 u71 71),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3259⟩,⟨⟨(R Z639 u5 5),(R Z4772 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1422 91),(R Z6503 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u16 Z2445 16),Z7509,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3449⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4887 u8 8),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u27 Z1564 27),Z6797,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7724,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3735⟩,⟨⟨(R u21 Z1051 21),Z5591,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1880 37),(R Z6951 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3052,(R Z4038 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4206,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1109,Z5984,Z1109,Z1109⟩,⟨(R u101 Z1941 101),Z6991,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z3158⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z4574 u56 56),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6240,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2316 101),(R Z7170 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3294⟩,⟨⟨(R u16 Z686 16),(R Z4800 u8 8),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R Z1499 u85 85),(R Z6620 u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u98 Z2584 98),(R Z7545 u104 104),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3551⟩,⟨⟨Z920,Z5088,Z920,Z920⟩,⟨(R u16 Z1622 16),Z6837,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2856,(R Z7805 u104 104),Z2856,Z2856⟩,Z3818⟩⟩,⟨⟨⟨Z88,(R Z4278 u106 106),Z88,Z88⟩,⟨Z1141,(R Z6029 u71 71),Z1141,Z1141⟩,⟨(R (R Z2033 u8 8) u38 38),Z7028,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3196⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u106 106),Z4662,(R (R u74 (R Z510 u66 66) 74) u106 106),(R (R u74 (R Z510 u66 66) 74) u106 106)⟩,⟨Z1355,Z6360,Z1355,Z1355⟩,⟨(R Z2378 u106 106),Z7342,(R Z2378 u106 106),(R Z2378 u106 106)⟩,Z3331⟩,⟨⟨(R u16 Z726 16),(R Z4825 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1523,(R Z6723 u104 104),Z1523,Z1523⟩,⟨(R u52 Z2650 52),Z7659,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3614⟩,⟨⟨(R u91 Z973 91),Z5215,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6873,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2938 121),Z3876⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4394,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1173,(R Z6069 u104 104),Z1173,Z1173⟩,⟨(R Z2195 u44 44),(R Z7094 u71 71),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3232⟩,⟨⟨(R u16 Z582 16),(R Z4753 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1393 91),Z6470,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2429,(R Z7375 u104 104),Z2429,Z2429⟩,Z3382⟩,⟨⟨(R u16 Z778 16),(R (R Z4859 u8 8) u106 106),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1542,(R Z6747 u71 71),Z1542,Z1542⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7700,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3691⟩,⟨⟨Z1021,(R Z5414 u56 56),Z1021,Z1021⟩,⟨(R Z1815 u97 97),Z6920,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 Z2976 121),(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4498 u56 56),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1235,(R Z6114 u71 71),Z1235,Z1235⟩,⟨(R u108 (R Z2271 u106 106) 108),(R Z7139 u71 71),(R u108 (R Z2271 u106 106) 108),(R u108 (R Z2271 u106 106) 108)⟩,Z3264⟩,⟨⟨(R Z644 u5 5),(R Z4776 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1426 91),Z6522,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u16 Z2455 16),(R Z7514 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3475⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4899 u8 8) u56 56),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1571 27),Z6803,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2794,Z7732,Z2794,Z2794⟩,Z3747⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5691,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6957,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u108 Z3097 108),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4226,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1113,Z5988,Z1113,Z1113⟩,⟨(R u37 Z1961 37),Z7006,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3173⟩,⟨⟨Z406,(R (R Z4606 u56 56) u106 106),Z406,Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6258,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2329,Z7311,Z2329,Z2329⟩,Z3300⟩,⟨⟨(R u74 Z703 74),(R Z4806 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1503,(R Z6627 u104 104),Z1503,Z1503⟩,⟨Z2594,Z7558,Z2594,Z2594⟩,Z3569⟩,⟨⟨(R Z930 u66 66),Z5113,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1628,Z6851,Z1628,Z1628⟩,⟨Z2889,(R Z7810 u104 104),Z2889,Z2889⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4294,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1145 u85 85),Z6038,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u57 Z2067 57),(R Z7054 u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3200⟩,⟨⟨(R u27 Z522 27),(R Z4678 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1380 91),Z6378,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,Z7348,Z2382,Z2382⟩,Z3351⟩,⟨⟨(R u16 Z732 16),(R Z4831 u8 8),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1528,Z6729,Z1528,Z1528⟩,⟨(R u52 Z2657 52),(R Z7665 u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3642⟩,⟨⟨(R u91 Z982 91),Z5316,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),(R Z6885 u71 71),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106)⟩,(R u121 Z2944 121),Z3882⟩⟩,⟨⟨⟨Z174,Z4414,Z174,Z174⟩,⟨(R (R Z1197 u71 71) u85 85),Z6077,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u108 Z2203 108),(R Z7112 u71 71),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3239⟩,⟨⟨(R u74 Z605 74),(R Z4760 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1398 27),Z6484,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2433,Z7386,Z2433,Z2433⟩,Z3388⟩,⟨⟨(R u16 Z784 16),(R Z4866 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1546,Z6770,Z1546,Z1546⟩,⟨(R u101 Z2738 101),(R Z7706 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3707⟩,⟨⟨Z1036,Z5452,Z1036,Z1036⟩,⟨Z1825,Z6926,Z1825,Z1825⟩,(R u57 (R u27 Z3003 27) 57),(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4514,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1242,(R Z6134 u71 71),Z1242,Z1242⟩,⟨Z2276,(R Z7144 u71 71),Z2276,Z2276⟩,Z3270⟩,⟨⟨Z666,(R Z4785 u8 8),Z666,Z666⟩,⟨(R u91 Z1430 91),Z6577,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2473 108),Z7520,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3495⟩,⟨⟨Z894,Z5058,Z894,Z894⟩,⟨(R u91 Z1586 91),Z6820,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2803,(R Z7774 u104 104),Z2803,Z2803⟩,Z3754⟩,⟨⟨(R u21 Z1097 21),(R Z5797 u106 106),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1893 101),(R Z6974 u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z3110 57),(R Z4106 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4246,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1133,(R Z6000 u104 104),Z1133,Z1133⟩,⟨(R u37 Z1971 37),(R Z7011 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3180⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4630,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1318,Z6272,Z1318,Z1318⟩,⟨Z2339,Z7317,Z2339,Z2339⟩,Z3307⟩,⟨⟨Z707,(R Z4814 u8 8),Z707,Z707⟩,⟨Z1507,Z6678,Z1507,Z1507⟩,⟨(R u52 Z2604 52),Z7640,(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3575⟩,⟨⟨(R Z935 u66 66),Z5136,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1650,(R Z6857 u104 104),Z1650,Z1650⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7817 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4310,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1151 21),Z6047,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R (R Z2139 u10 10) u34 34) u44 44),(R (R Z7060 u71 71) u104 104),(R (R (R Z2139 u10 10) u34 34) u44 44),(R (R (R Z2139 u10 10) u34 34) u44 44)⟩,Z3205⟩,⟨⟨(R u91 Z550 91),(R Z4714 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1384 91),Z6396,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2398,(R Z7362 u104 104),Z2398,Z2398⟩,Z3357⟩,⟨⟨Z763,(R Z4842 u8 8),Z763,Z763⟩,⟨Z1532,(R Z6736 u71 71),Z1532,Z1532⟩,⟨(R (R u52 Z2670 52) u56 56),Z7676,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3661⟩,⟨⟨(R u52 Z999 52),Z5367,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1775,(R Z6892 u71 71),Z1775,Z1775⟩,(R u57 Z2949 57),Z3891⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4446,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1222 u8 8),Z6082,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2254 108),(R Z7117 u71 71),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3251⟩,⟨⟨Z618,(R Z4768 u8 8),Z618,Z618⟩,⟨(R u27 Z1402 27),Z6492,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2438,Z7503,Z2438,Z2438⟩,Z3441⟩,⟨⟨(R u16 Z793 16),(R Z4883 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1551,Z6776,Z1551,Z1551⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7711 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3716⟩,⟨⟨(R Z1040 u116 116),Z5462,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u98 Z1848 98),Z6931,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4018 u8 8)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z4534,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1246,(R Z6146 u71 71),Z1246,Z1246⟩,⟨(R u37 Z2285 37),(R (R Z7150 u71 71) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3277⟩,⟨⟨Z671,(R (R Z4790 u8 8) u106 106),Z671,Z671⟩,⟨(R u21 Z1467 21),(R Z6606 u104 104),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u121 Z2516 121),Z7534,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3522⟩,⟨⟨Z904,(R Z5069 u56 56),Z904,Z904⟩,⟨(R u91 Z1596 91),Z6826,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2827 u56 56),Z7785,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3773⟩,⟨⟨(R u21 Z1101 21),Z5955,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1902 101),Z6980,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z3118 57),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4190,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1106,Z5974,Z1106,Z1106⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6987,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z391,Z4562,Z391,Z391⟩,⟨Z1253,(R Z6162 u71 71),Z1253,Z1253⟩,⟨(R u101 Z2310 101),(R Z7162 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3289 u56 56)⟩,⟨⟨Z680,(R Z4796 u8 8),Z680,Z680⟩,⟨(R Z1494 u85 85),(R Z6617 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u52 Z2554 52),(R Z7541 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3546⟩,⟨⟨Z909,(R Z5084 u56 56),Z909,Z909⟩,⟨(R u16 Z1618 16),Z6833,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2841,Z7794,Z2841,Z2841⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4266,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1138,Z6018,Z1138,Z1138⟩,⟨(R u101 Z1996 101),Z7024,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z3193⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4650,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u74 Z1347 74),Z6354,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2371,Z7337,Z2371,Z2371⟩,Z3315⟩,⟨⟨(R Z721 u80 80),(R (R Z4822 u8 8) u56 56),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1515,Z6719,Z1515,Z1515⟩,⟨(R Z2644 u116 116),Z7655,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3602⟩,⟨⟨(R u91 Z967 91),(R Z5204 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1657 u80 80),Z6869,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2931 121),Z7841,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3873⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4362,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u21 Z1160 21),Z6065,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2181,(R Z7089 u71 71),Z2181,Z2181⟩,Z3210⟩,⟨⟨Z560,(R Z4735 u8 8),Z560,Z560⟩,⟨(R u91 Z1390 91),Z6460,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,(R Z7371 u104 104),Z2415,Z2415⟩,Z3376⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z4856 u8 8),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1539,(R Z6743 u71 71),Z1539,Z1539⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7687,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3670⟩,⟨⟨(R u52 Z1007 52),(R Z5399 u56 56),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R Z1812 u97 97),(R Z6899 u71 71),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u57 Z2956 57),(R Z3983 u8 8)⟩⟩,⟨⟨⟨Z247,Z4470,Z247,Z247⟩,⟨Z1232,Z6098,Z1232,Z1232⟩,⟨(R u108 Z2267 108),(R Z7125 u71 71),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3260⟩,⟨⟨(R Z640 u5 5),(R Z4773 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1423 91),(R Z6504 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2449,Z7510,Z2449,Z2449⟩,Z3469⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4890 u8 8) u56 56),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u27 Z1565 27),(R Z6798 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2784,Z7725,Z2784,Z2784⟩,Z3742⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5601,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1882 37),Z6953,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u52 Z3063 52),(R Z4042 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4210,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1110,Z5985,Z1110,Z1110⟩,⟨Z1958,(R Z7001 u104 104),Z1958,Z1958⟩,Z3161⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),Z4578,(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6246,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2317 101),(R Z7171 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3295⟩,⟨⟨(R u16 Z687 16),(R Z4801 u8 8),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1500,(R Z6622 u104 104),Z1500,Z1500⟩,⟨(R u98 Z2586 98),Z7552,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3563⟩,⟨⟨Z922,Z5090,Z922,Z922⟩,⟨(R u16 Z1623 16),Z6838,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2857,(R Z7806 u104 104),Z2857,Z2857⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4282,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1142 u85 85),(R Z6030 u71 71),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7029,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,Z3197⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u106 106),Z4666,(R (R u74 (R Z511 u66 66) 74) u106 106),(R (R u74 (R Z511 u66 66) 74) u106 106)⟩,⟨(R u27 Z1377 27),Z6366,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2379,Z7344,Z2379,Z2379⟩,Z3337⟩,⟨⟨(R u16 Z727 16),(R Z4826 u8 8),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1524,Z6725,Z1524,Z1524⟩,⟨(R u52 Z2651 52),(R Z7661 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3615⟩,⟨⟨(R u91 Z977 91),(R Z5218 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z6875,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,(R u121 Z2939 121),Z3879⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4402,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1181,(R Z6070 u104 104),Z1181,Z1181⟩,⟨(R u108 Z2197 108),(R Z7107 u71 71),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3233⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4754 u8 8),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1395 27),Z6474,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2430,(R Z7376 u104 104),Z2430,Z2430⟩,Z3384⟩,⟨⟨(R u16 Z780 16),(R Z4861 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1543,Z6765,Z1543,Z1543⟩,⟨(R u101 Z2729 101),Z7702,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3692⟩,⟨⟨Z1027,Z5420,Z1027,Z1027⟩,⟨(R Z1817 u97 97),Z6921,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u121 Z2977 121),(R Z3998 u8 8)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4502,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1236,(R Z6122 u71 71),Z1236,Z1236⟩,⟨(R u108 (R Z2272 u106 106) 108),(R Z7140 u71 71),(R u108 (R Z2272 u106 106) 108),(R u108 (R Z2272 u106 106) 108)⟩,Z3265⟩,⟨⟨Z647,(R Z4777 u8 8),Z647,Z647⟩,⟨(R u91 Z1427 91),Z6524,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2462 108),Z7516,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3488⟩,⟨⟨(R u65 Z859 65),(R (R Z4900 u8 8) u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),Z6804,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2797,(R Z7770 u104 104),Z2797,Z2797⟩,Z3749⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z5736,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1889 101),Z6958,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z3100 u116 116),Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4234,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1114,Z5994,Z1114,Z1114⟩,⟨(R u37 Z1962 37),Z7007,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3174⟩,⟨⟨(R u1 Z417 1),(R Z4610 u106 106),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6262 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2330,(R Z7312 u104 104),Z2330,Z2330⟩,Z3302⟩,⟨⟨(R u74 Z704 74),(R (R Z4809 u8 8) u56 56),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1504,(R Z6628 u104 104),Z1504,Z1504⟩,⟨(R u52 Z2595 52),Z7634,(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3570⟩,⟨⟨(R Z932 u66 66),Z5120,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1634,Z6853,Z1634,Z1634⟩,⟨Z2894,(R Z7811 u104 104),Z2894,Z2894⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4298 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1146 u85 85),Z6040,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u57 Z2076 57),(R Z7056 u71 71),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3201⟩,⟨⟨(R u27 Z531 27),Z4690,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1381 91),Z6380,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,Z7350,Z2388,Z2388⟩,Z3352⟩,⟨⟨(R u16 Z733 16),(R (R Z4834 u8 8) u56 56),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1529,Z6730,Z1529,Z1529⟩,⟨(R u52 Z2662 52),(R Z7666 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3644⟩,⟨⟨Z985,(R Z5323 u56 56),Z985,Z985⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),(R Z6887 u71 71),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106)⟩,(R u121 Z2945 121),Z3883⟩⟩,⟨⟨⟨Z184,Z4426,Z184,Z184⟩,⟨(R (R Z1198 u71 71) u85 85),Z6078,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u108 Z2205 108),(R Z7113 u71 71),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3245⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4761 u8 8),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1399 27),Z6489,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2434,Z7389,Z2434,Z2434⟩,Z3390⟩,⟨⟨(R u16 Z787 16),(R (R Z4871 u8 8) u106 106),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1547,(R Z6771 u104 104),Z1547,Z1547⟩,⟨(R u101 Z2740 101),(R Z7707 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3708⟩,⟨⟨(R Z1037 u116 116),Z5457,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u52 Z1828 52),Z6927,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4010 u8 8)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4522,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1243,(R Z6136 u71 71),Z1243,Z1243⟩,⟨(R u37 Z2278 37),(R (R Z7146 u71 71) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3271⟩,⟨⟨Z668,(R Z4787 u8 8),Z668,Z668⟩,⟨Z1447,Z6578,Z1447,Z1447⟩,⟨(R (R Z2485 u80 80) u104 104),Z7521,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3496⟩,⟨⟨Z896,Z5059,Z896,Z896⟩,⟨(R u91 Z1590 91),(R Z6821 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2804,(R Z7775 u104 104),Z2804,Z2804⟩,Z3756⟩,⟨⟨(R u21 Z1098 21),(R Z5864 u56 56),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1895 101),Z6976,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z3111 57),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4250,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1134,Z6006,Z1134,Z1134⟩,⟨(R u37 Z1972 37),(R Z7013 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3181⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4634 u56 56),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1329,Z6274,Z1329,Z1329⟩,⟨Z2342,Z7318,Z2342,Z2342⟩,Z3309⟩,⟨⟨(R u74 Z714 74),(R Z4815 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1508,Z6706,Z1508,Z1508⟩,⟨Z2632,Z7641,Z2632,Z2632⟩,Z3578⟩,⟨⟨(R u27 Z941 27),Z5141,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1653 u80 80),(R Z6858 u104 104),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7834,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4326,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1152 21),Z6048,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z7062 u71 71),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,Z3206⟩,⟨⟨(R u91 Z554 91),(R Z4718 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1385 91),Z6450,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2404,Z7364,Z2404,Z2404⟩,Z3359⟩,⟨⟨Z766,(R (R Z4845 u8 8) u56 56),Z766,Z766⟩,⟨Z1533,(R Z6737 u71 71),Z1533,Z1533⟩,⟨(R (R u52 Z2673 52) u56 56),Z7677,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3663⟩,⟨⟨Z1001,(R Z5369 u56 56),Z1001,Z1001⟩,⟨Z1787,(R (R Z6893 u71 71) u104 104),Z1787,Z1787⟩,(R u57 Z2950 57),(R Z3974 u8 8)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4450,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6090,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2256 108),(R Z7119 u71 71),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3252⟩,⟨⟨Z621,(R Z4769 u8 8),Z621,Z621⟩,⟨(R u27 Z1403 27),Z6498,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u16 Z2439 16),(R Z7504 u104 104),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3443⟩,⟨⟨(R u16 Z796 16),(R Z4884 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1554 27),Z6777,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7718,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3718⟩,⟨⟨(R Z1041 u116 116),(R Z5504 u56 56),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u108 Z1853 108),Z6947,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4022 u8 8)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R Z4538 u56 56),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1247,(R Z6148 u71 71),Z1247,Z1247⟩,⟨(R u37 Z2291 37),(R (R Z7151 u71 71) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3280⟩,⟨⟨(R u16 Z673 16),(R Z4792 u8 8),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1470,(R Z6608 u104 104),Z1470,Z1470⟩,⟨(R u121 Z2529 121),Z7536,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3524⟩,⟨⟨Z905,Z5075,Z905,Z905⟩,⟨(R u91 Z1597 91),Z6827,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2829 u56 56),Z7786,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3795⟩,⟨⟨(R u21 Z1102 21),Z5956,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1903 101),Z6981,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z3132 121),(R Z4174 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4194,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1107,Z5976,Z1107,Z1107⟩,⟨(R u101 Z1939 101),Z6989,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z4566,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨Z1254,(R Z6166 u71 71),Z1254,Z1254⟩,⟨(R u101 Z2311 101),(R Z7164 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3292⟩,⟨⟨Z681,(R Z4797 u8 8),Z681,Z681⟩,⟨(R Z1495 u85 85),(R Z6618 u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u98 Z2573 98),(R Z7543 u104 104),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3547⟩,⟨⟨Z913,Z5085,Z913,Z913⟩,⟨(R u16 Z1620 16),Z6834,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2853,Z7795,Z2853,Z2853⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4270,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,Z6019,Z1139,Z1139⟩,⟨(R u101 Z1998 101),Z7025,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z3194⟩,⟨⟨(R (R u74 (R Z507 u66 66) 74) u106 106),Z4654,(R (R u74 (R Z507 u66 66) 74) u106 106),(R (R u74 (R Z507 u66 66) 74) u106 106)⟩,⟨(R u74 Z1350 74),Z6356,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2376 u106 106),Z7338,(R Z2376 u106 106),(R Z2376 u106 106)⟩,Z3317⟩,⟨⟨Z724,(R Z4823 u8 8),Z724,Z724⟩,⟨Z1516,Z6720,Z1516,Z1516⟩,⟨(R Z2645 u116 116),Z7657,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3603⟩,⟨⟨(R u91 Z970 91),Z5208,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1658 u80 80),Z6871,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2934 121),Z7846,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3874⟩⟩,⟨⟨⟨Z141,Z4366,Z141,Z141⟩,⟨(R u21 Z1162 21),Z6066,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2193 u44 44),(R Z7090 u71 71),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3211⟩,⟨⟨Z565,(R (R Z4747 u8 8) u56 56),Z565,Z565⟩,⟨(R u91 Z1391 91),(R Z6462 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2418,(R Z7372 u104 104),Z2418,Z2418⟩,Z3378⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z4857 u8 8),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1540,(R Z6745 u71 71),Z1540,Z1540⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7697 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3689⟩,⟨⟨(R u52 Z1008 52),(R Z5412 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1813 u97 97),(R Z6900 u71 71),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u121 Z2973 121),(R Z3986 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4486,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1233,(R Z6105 u71 71),Z1233,Z1233⟩,⟨(R u108 Z2268 108),(R Z7127 u71 71),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3262⟩,⟨⟨(R Z642 u5 5),(R Z4774 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1424 91),Z6510,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u16 Z2450 16),Z7511,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3470⟩,⟨⟨Z830,(R (R Z4894 u8 8) u56 56),Z830,Z830⟩,⟨(R u27 Z1566 27),Z6800,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2790,Z7726,Z2790,Z2790⟩,Z3743⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5636,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1883 37),Z6954,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u52 Z3070 52),(R Z4046 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4214,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1111,Z5986,Z1111,Z1111⟩,⟨(R u37 Z1959 37),Z7003,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z3170⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),Z4586,(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6249,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2320 101),Z7308,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3298⟩,⟨⟨Z691,(R Z4802 u8 8),Z691,Z691⟩,⟨Z1501,(R Z6624 u104 104),Z1501,Z1501⟩,⟨(R u98 Z2587 98),Z7554,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3564⟩,⟨⟨Z924,Z5100,Z924,Z924⟩,⟨(R u16 Z1625 16),(R Z6848 u104 104),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2858,(R Z7807 u104 104),Z2858,Z2858⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4286,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1143 u85 85),(R Z6031 u71 71),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7034,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z3198⟩,⟨⟨Z512,Z4670,Z512,Z512⟩,⟨(R u91 Z1378 91),(R Z6370 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2380 u106 106),(R Z7345 u104 104),(R Z2380 u106 106),(R Z2380 u106 106)⟩,Z3339⟩,⟨⟨(R u16 Z728 16),(R Z4827 u8 8),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1526,Z6726,Z1526,Z1526⟩,⟨(R u52 Z2655 52),(R Z7662 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3619⟩,⟨⟨(R u91 Z979 91),Z5228,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),Z6881,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106)⟩,(R u121 Z2941 121),Z3880⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4406 u56 56),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1183,(R Z6071 u104 104),Z1183,Z1183⟩,⟨(R u108 Z2198 108),(R Z7109 u71 71),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3234⟩,⟨⟨(R u74 Z593 74),(R Z4756 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1396 27),Z6482,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2431,Z7383,Z2431,Z2431⟩,Z3385⟩,⟨⟨(R u16 Z781 16),(R (R Z4864 u8 8) u56 56),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1544,Z6767,Z1544,Z1544⟩,⟨(R u101 Z2732 101),Z7703,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3694⟩,⟨⟨Z1029,Z5436,Z1029,Z1029⟩,⟨Z1818,Z6923,Z1818,Z1818⟩,(R u121 Z2979 121),(R Z3999 u8 8)⟩⟩,⟨⟨⟨Z287,Z4506,Z287,Z287⟩,⟨Z1240,(R Z6125 u71 71),Z1240,Z1240⟩,⟨(R u108 (R Z2273 u106 106) 108),(R Z7142 u71 71),(R u108 (R Z2273 u106 106) 108),(R u108 (R Z2273 u106 106) 108)⟩,Z3267⟩,⟨⟨Z648,(R Z4782 u8 8),Z648,Z648⟩,⟨(R u91 Z1428 91),(R Z6570 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2464,Z7517,Z2464,Z2464⟩,Z3489⟩,⟨⟨(R u65 Z866 65),(R Z4948 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),Z6805,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2800,(R Z7771 u104 104),Z2800,Z2800⟩,Z3750⟩,⟨⟨Z1095,Z5740,Z1095,Z1095⟩,⟨(R u101 Z1891 101),Z6971,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z3105,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4238 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1115,Z5996,Z1115,Z1115⟩,⟨(R u37 Z1969 37),Z7008,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3175⟩,⟨⟨(R u1 Z424 1),Z4622,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6264 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2332,Z7314,Z2332,Z2332⟩,Z3304⟩,⟨⟨Z705,(R Z4811 u8 8),Z705,Z705⟩,⟨Z1505,Z6654,Z1505,Z1505⟩,⟨(R u52 Z2597 52),Z7637,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3572⟩,⟨⟨(R Z933 u66 66),Z5127,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1641,Z6854,Z1641,Z1641⟩,⟨Z2900,(R Z7815 u104 104),Z2900,Z2900⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4302,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,Z6045,Z1148,Z1148⟩,⟨(R u121 Z2106 121),(R Z7057 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3203⟩,⟨⟨(R u91 Z541 91),Z4702,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1382 91),Z6382,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2389,Z7351,Z2389,Z2389⟩,Z3353⟩,⟨⟨Z739,(R Z4836 u8 8),Z739,Z739⟩,⟨Z1530,(R Z6732 u71 71),Z1530,Z1530⟩,⟨(R u52 Z2663 52),Z7673,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3645⟩,⟨⟨Z989,Z5341,Z989,Z989⟩,⟨Z1765,(R Z6889 u71 71),Z1765,Z1765⟩,Z2946,Z3885⟩⟩,⟨⟨⟨Z185,Z4430,Z185,Z185⟩,⟨(R (R Z1200 u71 71) u85 85),Z6079,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2207,(R Z7115 u71 71),Z2207,Z2207⟩,Z3246⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4766 u8 8),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1400 27),Z6490,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2435,Z7395,Z2435,Z2435⟩,Z3432⟩,⟨⟨(R u16 Z789 16),(R (R (R Z4872 u8 8) u56 56) u106 106),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1548,Z6773,Z1548,Z1548⟩,⟨Z2753,(R Z7709 u104 104),Z2753,Z2753⟩,Z3713⟩,⟨⟨(R Z1038 u116 116),(R Z5460 u56 56),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u52 Z1837 52),Z6929,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4011 u8 8)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4526,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1244,(R (R Z6138 u71 71) u104 104),Z1244,Z1244⟩,⟨(R u37 Z2281 37),(R (R Z7147 u71 71) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3274⟩,⟨⟨Z669,(R Z4788 u8 8),Z669,Z669⟩,⟨(R u21 Z1455 21),Z6582,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u57 Z2490 57),(R Z7531 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3517⟩,⟨⟨Z898,Z5061,Z898,Z898⟩,⟨(R u91 Z1591 91),Z6823,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2806,Z7782,Z2806,Z2806⟩,Z3757⟩,⟨⟨(R u21 Z1099 21),Z5953,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1897 101),Z6977,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 Z3112 57),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4254,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1135,Z6008,Z1135,Z1135⟩,⟨(R u37 Z1973 37),(R Z7014 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3187⟩,⟨⟨(R u65 Z443 65),Z4638,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1330 u10 10),Z6282,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2351 u38 38),Z7332,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3310⟩,⟨⟨(R u74 Z715 74),(R Z4819 u8 8),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1511,(R Z6713 u71 71),Z1511,Z1511⟩,⟨Z2639,Z7642,Z2639,Z2639⟩,Z3579⟩,⟨⟨(R u27 Z945 27),Z5146,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1654,(R Z6860 u104 104),Z1654,Z1654⟩,⟨(R (R Z2911 u104 104) u116 116),Z7835,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4342,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,Z6054,Z1154,Z1154⟩,⟨(R (R (R Z2141 u10 10) u34 34) u44 44),(R Z7065 u71 71),(R (R (R Z2141 u10 10) u34 34) u44 44),(R (R (R Z2141 u10 10) u34 34) u44 44)⟩,Z3207⟩,⟨⟨(R u91 Z555 91),Z4722,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1387 91),Z6457,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2406,Z7365,Z2406,Z2406⟩,Z3372⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R Z4847 u8 8),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨Z1536,(R Z6739 u71 71),Z1536,Z1536⟩,⟨Z2700,Z7679,Z2700,Z2700⟩,Z3665⟩,⟨⟨(R u52 Z1002 52),Z5371,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1788,(R Z6895 u71 71),Z1788,Z1788⟩,(R u57 Z2951 57),(R Z3978 u8 8)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4454 u56 56),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6093,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2258 108),(R (R Z7120 u71 71) u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3257⟩,⟨⟨Z622,(R Z4770 u8 8),Z622,Z622⟩,⟨(R u27 Z1404 27),(R Z6501 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2443,Z7506,Z2443,Z2443⟩,Z3446⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z4885 u8 8) u56 56),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u27 Z1559 27),Z6794,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7720,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3722⟩,⟨⟨(R u21 Z1044 21),Z5510,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u108 (R u98 Z1859 98) 108),Z6948,(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4034 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4542,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1248,(R Z6150 u71 71),Z1248,Z1248⟩,⟨Z2299,(R Z7158 u71 71),Z2299,Z2299⟩,Z3283⟩,⟨⟨(R u16 Z674 16),(R Z4793 u8 8),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1477,(R Z6610 u104 104),Z1477,Z1477⟩,⟨(R Z2537 u97 97),Z7537,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3525⟩,⟨⟨Z906,Z5076,Z906,Z906⟩,⟨(R u91 Z1598 91),Z6828,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2830 u56 56),Z7788,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3799⟩,⟨⟨(R u21 Z1103 21),(R Z5958 u71 71),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6983,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R u121 Z3136 121),Z4178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29244 ok29244)
