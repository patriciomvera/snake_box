import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s34014 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 130854501072956) (lf 57349)) (node (lf 125905692565637) (lf 1035944475614822484) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325151) (lf 7084360466799689891884) (lf 17114325151) (lf 17114325151)) (node (lf 68726792478821) (lf 8190984947447971807240) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 139648446890110) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794187) (lf 1135030264285593664) (lf 1794187) (lf 1794187)) (node (lf 1859763) (lf 6936642381429482881036) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 138548935221372) (lf 10403094675) (lf 10403094675)) (node (lf 1482931) (lf 9150368770466037219352) (lf 1482931) (lf 1482931)) (node (lf 14430036119) (lf 12013633548) (lf 14430036119) (lf 14430036119)) (node (lf 1139548161054703804) (lf 8191048001141289992206) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 86322065875085) (lf 864790093830291508) (lf 86322065875085) (lf 86322065875085)) (node (lf 11585104751532957909018) (lf 15033663560) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8634112179769926238370) (lf 999897534573559844) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277077) (lf 8191246162823429537812) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204359) (lf 3408215) (lf 8781532981377116962864) (lf 1204359)) (node (lf 11745419427) (lf 15033524336) (lf 11745419427) (lf 11745419427)) (node (lf 581699) (lf 1117015864433901612) (lf 581699) (lf 581699)) (node (lf 1135037413930598604) (lf 7231790284410349322248) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 122891) (lf 125357412974692) (lf 122891) (lf 122891)) (node (lf 97318524477583) (lf 1116987275252531244) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695943) (lf 1144039658134208584) (lf 1695943) (lf 1695943)) (node (lf 16712114389) (lf 6936714439023520940044) (lf 16712114389) (lf 16712114389))) (node (node (lf 117110136348821) (lf 878300894658461736) (lf 117110136348821) (lf 117110136348821)) (node (lf 6936804533563976614036) (lf 1135030261601239064) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136354475983000) (lf 806229005224329230) (lf 136354475983000) (lf 136354475983000)) (node (lf 8523849849) (lf 129751902421006) (lf 8523849849) (lf 8523849849))) (node (node (lf 6375596047) (lf 1135006071473012788) (lf 6375596047) (lf 6375596047)) (node (lf 68723839311925) (lf 6420223629252828135454) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307497681061) (lf 16577708126) (lf 130307497681061) (lf 130307497681061)) (node (lf 3277089) (lf 8191147086930162090010) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 8707863109667572662340) (lf 2483134469)) (node (lf 11342766245) (lf 126456924340326) (lf 11342766245) (lf 11342766245)) (node (lf 56630687899719) (lf 1144009971320029230) (lf 56630687899719) (lf 56630687899719)) (node (lf 110621361578709332567638062) (lf 96766150443016) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7527046286980775231620) (lf 83572212760600) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62125695688749) (lf 9664593992) (lf 62125695688749) (lf 62125695688749)) (node (lf 15034073232) (lf 138553498501232) (lf 15034073232) (lf 15034073232)) (node (lf 2023639) (lf 8707655913298387664908) (lf 2023639) (lf 2023639))) (node (node (lf 14429659287) (lf 878297596391964716) (lf 14429659287) (lf 14429659287)) (node (lf 1466519) (lf 783720903631814700) (lf 1466519) (lf 1466519)) (node (lf 191323345469524) (lf 792714906264010772) (lf 191323345469524) (lf 191323345469524)) (node (lf 3416479) (lf 8707754993589701623822) (lf 3416479) (lf 3416479))) (node (node (lf 158333969612824) (lf 963877535526600768) (lf 158333969612824) (lf 158333969612824)) (node (lf 139101174472885) (lf 1008900885805629480) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504007367) (lf 1062952873400696883) (lf 15504007367) (lf 15504007367)) (node (lf 3178801) (lf 108862657576996) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 1144052856904466556) (lf 33538393350181) (lf 33538393350181)) (node (lf 876623) (lf 1144016568389795898) (lf 876623) (lf 876623)) (node (lf 958563) (lf 7305793433487435923464) (lf 958563) (lf 958563))) (node (node (lf 9731956877) (lf 107214867234874) (lf 9731956877) (lf 9731956877)) (node (lf 106114751783081) (lf 1135043455203901560) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916741) (lf 16577003528) (lf 14295916741) (lf 14295916741)) (node (lf 17114816731) (lf 5682263785514463297550) (lf 17114816731) (lf 17114816731))) (node (node (lf 10268893321) (lf 810743599766863918) (lf 10268893321) (lf 10268893321)) (node (lf 8120639529) (lf 864790094971142196) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161194702) (lf 882803943590625306) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3293453) (lf 107762072190996) (lf 3293453) (lf 3293453))) (node (node (lf 55528894341157) (lf 117660831105096) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592303) (lf 9371810772940340330536) (lf 4362592303) (lf 4362592303)) (node (lf 16644882600) (lf 1062958375723958342) (lf 16644882600) (lf 16644882600)) (node (lf 3522871) (lf 8191246171619522560036) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286727) (lf 3408201) (lf 130855037943876) (lf 286727)) (node (lf 8412490009117514285188) (lf 1117009268907638868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 532541) (lf 864785691287486508) (lf 532541) (lf 532541)) (node (lf 68727060930605) (lf 5682236760618164142088) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9740205143286557491204) (lf 3383707) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 846773498580074636) (lf 1134993977180651550) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1941709) (lf 9371972915721065496640) (lf 1941709) (lf 1941709)) (node (lf 8389599349) (lf 8707529812508821061644) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220629) (lf 810734803673841694) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1008911879848329240) (lf 1482805) (lf 1482805)) (node (lf 14430150809) (lf 1112485874379390988) (lf 14430150809) (lf 14430150809)) (node (lf 139104597409980) (lf 6493992582353198022670) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 86321998758028) (lf 954862086377865268) (lf 86321998758028) (lf 86321998758028)) (node (lf 855787295844221082) (lf 139648446742600) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 64328745918533) (lf 11811577904) (lf 64328745918533) (lf 64328745918533)) (node (lf 3408153) (lf 8781650059574266019860) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335435) (lf 3178845) (lf 8707863098672456384560) (lf 1335435)) (node (lf 15503515783) (lf 138553499082876) (lf 15503515783) (lf 15503515783)) (node (lf 1728707) (lf 1116987273641852972) (lf 1728707) (lf 1728707)) (node (lf 1135037413527748780) (lf 8781316786604770230280) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1269899) (lf 138548129915004) (lf 1269899) (lf 1269899)) (node (lf 131403519221903) (lf 1135002773273673774) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966972615) (lf 139646433361992) (lf 14966972615) (lf 14966972615)) (node (lf 16980549813) (lf 8707601870102859120652) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230220957885309074) (lf 954870334661230632) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 810734804814692382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 745555) (lf 846775145766289422) (lf 745555) (lf 745555)) (node (lf 8523817025) (lf 8191147080333092323342) (lf 8523817025) (lf 8523817025))) (node (node (lf 105014032031887) (lf 864793392365174842) (lf 105014032031887) (lf 105014032031887)) (node (lf 11658900736126696767532) (lf 8412490003615593103390) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16443547845) (lf 16577822828) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 8191237158922709663770) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 8781650087062056714310) (lf 4630814725)) (node (lf 101716705222821) (lf 1144040762276560998) (lf 101716705222821) (lf 101716705222821)) (node (lf 98531217821732469624815622) (lf 864790089333997620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773452463) (lf 122054918258696) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961593105863866925062) (lf 1134990678310223896) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737416605737) (lf 1135023663994601556) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933395) (lf 1144052858850623612) (lf 5704933395) (lf 5704933395)) (node (lf 16712114361) (lf 8707709956493916209164) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429708439) (lf 878307491996762156) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 94568469561388) (lf 1368215) (lf 1368215)) (node (lf 23354900564) (lf 891811142442729492) (lf 23354900564) (lf 23354900564)) (node (lf 3547567) (lf 8781713106670514438158) (lf 3547567) (lf 3547567))) (node (node (lf 158333969612824) (lf 1026927930309902400) (lf 158333969612824) (lf 158333969612824)) (node (lf 103915996946589) (lf 783718698971414568) (lf 103915996946589) (lf 103915996946589)) (node (lf 15503777959) (lf 1071960077420576828) (lf 15503777959) (lf 15503777959)) (node (lf 3309873) (lf 6936768495413189017636) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4764852231) (lf 3375473) (lf 4764852231) (lf 4764852231)) (node (lf 59927477755949) (lf 1116976280136253464) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695949) (lf 105560633049152) (lf 1695949) (lf 1695949)) (node (lf 2023669) (lf 8191246156226359771144) (lf 2023669) (lf 2023669))) (node (node (lf 97316510998665) (lf 116558702665812) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318390276241) (lf 810733705034629144) (lf 97318390276241) (lf 97318390276241)) (node (lf 16443416725) (lf 891811141637423112) (lf 16443416725) (lf 16443416725)) (node (lf 9372081034554964132026) (lf 6936642382528994508814) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12416393353) (lf 107214061240366) (lf 12416393353) (lf 12416393353)) (node (lf 12416622745) (lf 1026922980091658298) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918370892693662) (lf 1062947928685772826) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3244303) (lf 130851816718356) (lf 3244303) (lf 3244303))) (node (node (lf 88255274414891845003001860) (lf 126456924258376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341883) (lf 1117015864165466152) (lf 8523341883) (lf 8523341883)) (node (lf 7315742819) (lf 1062971565836959838) (lf 7315742819) (lf 7315742819)) (node (lf 3473723) (lf 8781650068370359042084) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548883) (lf 3162443) (lf 129757271130206) (lf 548883)) (node (lf 2751782947) (lf 117657073221718) (lf 2751782947) (lf 2751782947)) (node (lf 106115557171377) (lf 9298023798844391161900) (lf 106115557171377) (lf 106115557171377)) (node (lf 13429788193594314407980) (lf 6936615357632695353352) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 92918464454791) (lf 10470162571) (lf 92918464454791) (lf 92918464454791)) (node (lf 8707709976289488437388) (lf 92368641327144) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906480269) (lf 1144019866925006912) (lf 15906480269) (lf 15906480269)) (node (lf 8389566565) (lf 6493947545257412608012) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182981059645284720658) (lf 86870747643934) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 93091568007182266614972436) (lf 9371810764144247308312) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711950549) (lf 999876089398845452) (lf 16711950549) (lf 16711950549)) (node (lf 140204578824415) (lf 8191093037137563779086) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 103364630315148) (lf 123158390014004) (lf 103364630315148) (lf 103364630315148)) (node (lf 1548349) (lf 139653010391166) (lf 1548349) (lf 1548349)) (node (lf 13134604257418382426148) (lf 13154803780) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195163) (lf 96767358402586) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3293533) (lf 8781532987974186729532) (lf 1597603)) (node (lf 26940786647049) (lf 125353654616164) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953868501719538221060) (lf 9372062976718496792620) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 69826572574823) (lf 8191047997842755108872) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 147337511018506) (lf 107212853936152) (lf 147337511018506) (lf 147337511018506)) (node (lf 1071961176731410598) (lf 105562780532800) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14966972559) (lf 9298122900026426048596) (lf 14966972559) (lf 14966972559)) (node (lf 9298276040562678857908) (lf 107761535320076) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1677910035) (lf 92368305782824) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730989123072213014) (lf 86871888494622) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376087579) (lf 891790799531458574) (lf 6376087579) (lf 6376087579)) (node (lf 8389533761) (lf 7305757407988951777294) (lf 8389533761) (lf 8389533761))) (node (node (lf 122608365592719) (lf 1135009370007896122) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187741) (lf 9297969747952281223198) (lf 106115557187741) (lf 106115557187741)) (node (lf 134706081079461) (lf 1112496871911751728) (lf 134706081079461) (lf 134706081079461)) (node (lf 3408169) (lf 8707755000186771390490) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221568645) (lf 3408231) (lf 13221568645) (lf 13221568645)) (node (lf 12416524453) (lf 138551552344176) (lf 12416524453) (lf 12416524453)) (node (lf 1035941177349128326) (lf 123157382496308) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1076488969238724782) (lf 7305703361494888349704) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 96217938927759) (lf 86871888715806) (lf 96217938927759) (lf 96217938927759)) (node (lf 11215908654132681343016) (lf 139653010292862) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430134419) (lf 9372081032898448162936) (lf 14430134419) (lf 14430134419)) (node (lf 8389615675) (lf 8707745985290935238668) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910037) (lf 1026927928967725100) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 1116987276057837612) (lf 1515577) (lf 1515577)) (node (lf 12913148743045081579550) (lf 1062930883168067604) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227913) (lf 8191048004439824875540) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 107215269527616) (lf 11208532131) (lf 11208532131)) (node (lf 7084401006900703232156) (lf 9297996775047603634216) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16711999717) (lf 999906875724562483) (lf 16711999717) (lf 16711999717)) (node (lf 3473717) (lf 8707655926492527198244) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11208302727) (lf 3506547) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 98966516662324) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679499) (lf 954868681635692608) (lf 1679499) (lf 1679499)) (node (lf 2007219) (lf 8781650052977196253192) (lf 2007219) (lf 2007219))) (node (node (lf 792713258540826760) (lf 15033983132) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 797232803100295312) (lf 85772108431384) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12618104422856248672326) (lf 1112518859460280328) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1024117) (lf 8707529813608332689422) (lf 1024117) (lf 1024117))) (node (node (lf 10404369013426501148682) (lf 1035935128356700206) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16711688377) (lf 963875883843240000) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 11006271524) (lf 6913040483) (lf 6913040483)) (node (lf 3358995) (lf 8707655917696434176020) (lf 3358995) (lf 3358995))) (node (node (lf 99517413499043) (lf 136352529055816) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575599) (lf 1134999473396514856) (lf 12953575599) (lf 12953575599)) (node (lf 16040960235) (lf 1071986465699643500) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 108863462883376) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 8707709976285125509168) (lf 1204357)) (node (lf 11342766243) (lf 1135024766928781398) (lf 11342766243) (lf 11342766243)) (node (lf 106115624304816) (lf 1116987273641525292) (lf 106115624304816) (lf 106115624304816)) (node (lf 139104127639725) (lf 8781289765007005958152) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 756688309476966532) (lf 107215269789760) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026184060943) (lf 864785696119324716) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302181903) (lf 15033303112) (lf 5302181903) (lf 5302181903)) (node (lf 7852564533) (lf 8707556834106585333772) (lf 7852564533) (lf 7852564533))) (node (node (lf 86321931657349) (lf 1144001176099864606) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973625493) (lf 9298122867041077215256) (lf 101716973625493) (lf 101716973625493)) (node (lf 136354475983060) (lf 1062947927746248716) (lf 136354475983060) (lf 136354475983060)) (node (lf 1148555360443678910) (lf 103363622961166) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6375596059) (lf 98965375549492) (lf 6375596059) (lf 6375596059)) (node (lf 33539064504365) (lf 139648446742640) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676963) (lf 13288529990) (lf 15906676963) (lf 15906676963)) (node (lf 3326235) (lf 129752707727386) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409359877) (lf 3277151) (lf 8781713131959281877052) (lf 1409359877)) (node (lf 10920724715757726105608) (lf 1135032463510175844) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 954875284410613892) (lf 864786793483468846) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438324271) (lf 7231862342004387381256) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 6346382602072256233604) (lf 864774700667502616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176664227982) (lf 1135012668878323776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15034073292) (lf 1144030862041284692) (lf 15034073292) (lf 15034073292)) (node (lf 974935) (lf 130851279847436) (lf 974935) (lf 974935))) (node (node (lf 84023517438318590189256710) (lf 1134999474403246120) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515671) (lf 864783497901375528) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 1071955127135223822) (lf 14698569883) (lf 14698569883)) (node (lf 1729450434685173824) (lf 8191237152325639897102) (lf 1729450434685173824) (lf 1729450434685173824))) (node (node (lf 999903581552459918) (lf 107215269199936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139100906021037) (lf 1116979577060458526) (lf 139100906021037) (lf 139100906021037)) (node (lf 13208400242012121219110) (lf 1071953476324278320) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359023) (lf 8781713113267584204826) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 3195245) (lf 11074183301) (lf 11074183301)) (node (lf 11879653513) (lf 1135043458626453624) (lf 11879653513) (lf 11879653513)) (node (lf 180324806475844) (lf 9372080995515052818484) (lf 180324806475844) (lf 180324806475844)) (node (lf 62129856946225) (lf 7231970428395444469768) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7600842263877932630150) (lf 94568469520428) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11216124835161333661736) (lf 1135033559599251558) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5704933445) (lf 806229004821676040) (lf 5704933445) (lf 5704933445)) (node (lf 16980599019) (lf 8781541968785162420236) (lf 16980599019) (lf 16980599019))) (node (node (lf 3825410057) (lf 1116999921515298860) (lf 3825410057) (lf 3825410057)) (node (lf 8120639541) (lf 95667981516846) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862863) (lf 1071955127537877012) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178765) (lf 8191093040436098662420) (lf 3178765) (lf 3178765))) (node (node (lf 55528088969251) (lf 1135014321366990912) (lf 55528088969251) (lf 55528088969251)) (node (lf 9298010295745849426076) (lf 8412580081105698816040) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16644882660) (lf 1071964475467087940) (lf 16644882660) (lf 16644882660)) (node (lf 3408183) (lf 7305793448880598712356) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577765) (lf 15033663632) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695883) (lf 963875880890449984) (lf 1695883) (lf 1695883)) (node (lf 2056419) (lf 5682263784414951669772) (lf 2056419) (lf 2056419))) (node (node (lf 5570207763) (lf 10470121584) (lf 5570207763) (lf 5570207763)) (node (lf 434227) (lf 7084324427007554584600) (lf 434227) (lf 434227)) (node (lf 14967038163) (lf 806225706555179020) (lf 14967038163) (lf 14967038163)) (node (lf 8389500989) (lf 6493947546356924235790) (lf 8389500989) (lf 8389500989))) (node (node (lf 8043492070650799079562) (lf 1116999921649516590) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9150449853405299277976) (lf 105563586166848) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504023779) (lf 882803944261713956) (lf 15504023779) (lf 15504023779)) (node (lf 3490067) (lf 7305793440084505690132) (lf 3490067) (lf 3490067))) (node (node (lf 125905692598437) (lf 139651063988296) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325087) (lf 7084333445201925619756) (lf 12819325087) (lf 12819325087)) (node (lf 16846282987) (lf 76974940848136) (lf 16846282987) (lf 16846282987)) (node (lf 3260741) (lf 107764756545596) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 108864805060676) (lf 155653)) (node (lf 125906229436549) (lf 116557561593940) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 9297969755648862617644) (lf 1581121) (lf 1581121)) (node (lf 59930565189677) (lf 8707493781512778776584) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 40134925950983) (lf 3187075) (lf 40134925950983) (lf 40134925950983)) (node (lf 130304812884133) (lf 86871082860574) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925259) (lf 1144037463540351040) (lf 1925259) (lf 1925259)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 138551552606332) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 9297942723055982067736) (lf 1532083) (lf 1532083)) (node (lf 9076798001593970114710) (lf 16577036300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105000128700) (lf 8707556835206096961550) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 103914386186389) (lf 878307492533633076) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559963) (lf 10469900360) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 999889285216452644) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 8707754996888236507156) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3473751) (lf 8191246178216592326704) (lf 1335431)) (node (lf 15503515811) (lf 15033983088) (lf 15503515811) (lf 15503515811)) (node (lf 811075) (lf 1135030262943416364) (lf 811075) (lf 811075)) (node (lf 1135037413930598572) (lf 7305577260705321746440) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 221195) (lf 9664815216) (lf 221195) (lf 221195)) (node (lf 131403519221927) (lf 1135001673762045996) (lf 131403519221927) (lf 131403519221927)) (node (lf 1827023) (lf 1144040757645852744) (lf 1827023) (lf 1827023)) (node (lf 16712114357) (lf 7231862344203410636812) (lf 16712114357) (lf 16712114357))) (node (node (lf 117110136283269) (lf 864783496760524840) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759972) (lf 1116976278525575192) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136354475966616) (lf 806234502782550030) (lf 136354475966616) (lf 136354475966616)) (node (lf 8523849841) (lf 130851414065166) (lf 8523849841) (lf 8523849841))) (node (node (lf 52228882915343) (lf 1135014320561684532) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311917) (lf 7084306415907579953182) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443613413) (lf 15838576691) (lf 16443613413) (lf 16443613413)) (node (lf 3326241) (lf 8707655920994969059354) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 8781650085962545086532) (lf 4630618117)) (node (lf 97318121824393) (lf 1117019160754192486) (lf 97318121824393) (lf 97318121824393)) (node (lf 98531217821735768226848834) (lf 7084387492795500675124) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110621361578709332299202606) (lf 103363220307976) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1171471) (lf 107212585173016) (lf 1171471) (lf 1171471)) (node (lf 35737416622121) (lf 136349106503752) (lf 35737416622121) (lf 35737416622121)) (node (lf 15034056848) (lf 139653010145392) (lf 15034056848) (lf 15034056848)) (node (lf 2039929) (lf 8781442889593360089100) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 878300894926897196) (lf 10671546515) (lf 10671546515)) (node (lf 1564839) (lf 810742501396086828) (lf 1564839) (lf 1564839)) (node (lf 23354622036) (lf 846775146168942612) (lf 23354622036) (lf 23354622036)) (node (lf 3449251) (lf 8781541969884674048014) (lf 3449251) (lf 3449251))) (node (node (lf 19327598616) (lf 123158188351552) (lf 19327598616) (lf 19327598616)) (node (lf 106115557073053) (lf 774711502401011752) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504007335) (lf 1062952878165819452) (lf 15504007335) (lf 15504007335)) (node (lf 3211569) (lf 122056797306916) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 26941055082509) (lf 774702708455473176) (lf 26941055082509) (lf 26941055082509)) (node (lf 647179) (lf 1135030263882940474) (lf 647179) (lf 647179)) (node (lf 958547) (lf 8191237149027105013768) (lf 958547) (lf 958547))) (node (node (lf 97316511015049) (lf 105563586388032) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524493969) (lf 1144050654458658936) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916693) (lf 792708304630841352) (lf 14295916693) (lf 14295916693)) (node (lf 17114816699) (lf 6051198666989325418510) (lf 17114816699) (lf 17114816699))) (node (node (lf 101715094446217) (lf 878300895061114926) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639513) (lf 1026919681556774964) (lf 8120639513) (lf 8120639513)) (node (lf 8265145767599913156766) (lf 999883785980239898) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326221) (lf 108861583835156) (lf 3326221) (lf 3326221))) (node (node (lf 88253503491431971867082756) (lf 15032975371) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523358271) (lf 92366493515816) (lf 8523358271) (lf 8523358271)) (node (lf 16644866216) (lf 1062958371697426502) (lf 16644866216) (lf 16644866216)) (node (lf 3359035) (lf 8707755005684329529380) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548871) (lf 3457353) (lf 122059079008326) (lf 548871)) (node (lf 8412526037914533249156) (lf 1135023667417153620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 532537) (lf 1008911881190506540) (lf 532537) (lf 532537)) (node (lf 68726792429613) (lf 6051171642093026263048) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9740205152082650513412) (lf 3211649) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062946280693858444) (lf 774711504548495400) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679501) (lf 1035933474928508992) (lf 1679501) (lf 1679501)) (node (lf 8121131109) (lf 8781316788803793485836) (lf 8121131109) (lf 8121131109))) (node (node (lf 46732801155093) (lf 864777999202385950) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661720085) (lf 8412580072309605793816) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950551) (lf 846775145632071692) (lf 16711950551) (lf 16711950551)) (node (lf 2089087) (lf 6936714440123032567822) (lf 2089087) (lf 2089087))) (node (node (lf 103364630364308) (lf 954870335466537012) (lf 103364630364308) (lf 103364630364308)) (node (lf 1126004373065261234) (lf 15033663600) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 59930162274341) (lf 12013928496) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473689) (lf 8781713109969049321492) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1597579) (lf 3195229) (lf 8781650074967428808752) (lf 1597579)) (node (lf 8486285992611741450374) (lf 139653010145291) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1859779) (lf 1135001672419770412) (lf 1859779) (lf 1859779)) (node (lf 1957999) (lf 6051225685288554807304) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 138551552508028) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 864790094165835828) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714439) (lf 1135043453861691464) (lf 16040714439) (lf 16040714439)) (node (lf 16443547861) (lf 8781388846397831544844) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230218758660702340) (lf 123156577738792) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 466983) (lf 864778000343236638) (lf 466983) (lf 466983)) (node (lf 1007707) (lf 882803942785318926) (lf 1007707) (lf 1007707)) (node (lf 8523751489) (lf 8707655914397899292686) (lf 8523751489) (lf 8523751489))) (node (node (lf 122606218076303) (lf 878307492936286266) (lf 122606218076303) (lf 122606218076303)) (node (lf 11658900736126696718380) (lf 7084333437505344225310) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 16443547813) (lf 15972810803) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 8707745992987516633114) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3506533) (lf 8781713137456840015942) (lf 9463472261)) (node (lf 97318121808009) (lf 136348770959472) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217821735768159698950) (lf 1008911881727377460) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773255855) (lf 129751499767816) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 9961593105864873598986) (lf 1135014318682636312) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 62125695672361) (lf 1144030863249358932) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430150867) (lf 1135043453861691504) (lf 14430150867) (lf 14430150867)) (node (lf 2039993) (lf 8781496932788888633356) (lf 2039993) (lf 2039993))) (node (node (lf 14429642887) (lf 107213927022636) (lf 14429642887) (lf 14429642887)) (node (lf 2023591) (lf 123156846313516) (lf 2023591) (lf 2023591)) (node (lf 1826911) (lf 891794098066341908) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 84672327663636) (lf 3383707) (lf 3383707))) (node (node (lf 19327877144) (lf 1035933476740448320) (lf 19327877144) (lf 19327877144)) (node (lf 139100905971885) (lf 1008901985317273640) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143526599) (lf 891820483057057843) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326257) (lf 7231916400593078714404) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416781) (lf 1134990678645768216) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679555) (lf 1116998268757803072) (lf 1679555) (lf 1679555)) (node (lf 2056437) (lf 8707754990291166740488) (lf 2056437) (lf 2056437))) (node (node (lf 9731940489) (lf 116561320050772) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 864776900563173400) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098995421161226388) (lf 999897532694511624) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2072701) (lf 7231790287708884205582) (lf 2072701) (lf 2072701))) (node (node (lf 828746454143238280) (lf 954870335063883822) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622837) (lf 1135009371148746810) (lf 16711622837) (lf 16711622837)) (node (lf 9371950412022486253726) (lf 1062934182441615386) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3260687) (lf 7231916391796985692180) (lf 3260687) (lf 3260687))) (node (node (lf 88255274414894044026257412) (lf 9329049672) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 1135030262674980904) (lf 4228243487) (lf 4228243487)) (node (lf 8255283307) (lf 1112518865231642718) (lf 8255283307) (lf 8255283307)) (node (lf 3309885) (lf 8781713118765142343716) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 130856782774366) (lf 77978150488493595035746308)) (node (lf 3154452519) (lf 117660831318102) (lf 3154452519) (lf 3154452519)) (node (lf 869299194305118384) (lf 9371810775139363586092) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13429788191944845590572) (lf 7231763262812585050120) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 92919001391241) (lf 92368641548328) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 1116985076229275688) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 9298276011418640646208) (lf 1695823) (lf 1695823)) (node (lf 8389566549) (lf 7231817308207136849932) (lf 8389566549) (lf 8389566549))) (node (node (lf 10182981059645083369476) (lf 1116979578335592478) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916265447589) (lf 83570400493592) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101239449) (lf 999897532962947084) (lf 15101239449) (lf 15101239449)) (node (lf 140204578824383) (lf 8707601871202370748430) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1302559) (lf 1026919680415924276) (lf 1302559) (lf 1302559)) (node (lf 35738222026805) (lf 1135032460892930148) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134568224772871192612) (lf 16577495108) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3244315) (lf 107762474844186) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3342685) (lf 8191246184813662093372) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 125357412712548) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953940559313576148996) (lf 9372080991117006307372) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856897071) (lf 8707556831907562078216) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 86321394720901) (lf 878294296514854936) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071953480082833550) (lf 123158188392512) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040714383) (lf 123159530307668) (lf 16040714383) (lf 16040714383)) (node (lf 991351) (lf 108861046964236) (lf 991351) (lf 991351))) (node (node (lf 2080579607) (lf 107213658914856) (lf 2080579607) (lf 2080579607)) (node (lf 1515699) (lf 1134993977985957918) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 999897533097164814) (lf 14967070931) (lf 14967070931)) (node (lf 8121098305) (lf 8707709957593427836942) (lf 8121098305) (lf 8121098305))) (node (node (lf 855771350710796430) (lf 1135014320964337722) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139101174472891) (lf 864777994706092062) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307497435301) (lf 1112497971423395888) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424553) (lf 8781541976481743814682) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000375941) (lf 3457383) (lf 10000375941) (lf 10000375941)) (node (lf 11342749833) (lf 139647305891952) (lf 11342749833) (lf 11342749833)) (node (lf 1035945575395639430) (lf 1144013269854912564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1144045712696787118) (lf 8191147077034557440008) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 113810124972175) (lf 107212988186654) (lf 113810124972175) (lf 113810124972175)) (node (lf 11216124826914795126824) (lf 125353990160484) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14698569875) (lf 806221308240166920) (lf 14698569875) (lf 14698569875)) (node (lf 8523833435) (lf 8781532961585907662860) (lf 8523833435) (lf 8523833435))) (node (node (lf 1677910025) (lf 94567329038380) (lf 1677910025) (lf 1677910025)) (node (lf 4362543157) (lf 1135001674567352364) (lf 4362543157) (lf 4362543157)) (node (lf 12913288357382577569822) (lf 1062947928283119636) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260681) (lf 90169885884436) (lf 3260681) (lf 3260681))) (node (node (lf 15235063971) (lf 1116998270033264704) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401697964) (lf 864783492264230952) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504023721) (lf 999906881429028932) (lf 15504023721) (lf 15504023721)) (node (lf 3506485) (lf 8781442902787499622436) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355786375) (lf 3539315) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723149) (lf 105563586428992) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695939) (lf 9150539929242110165056) (lf 1695939) (lf 1695939)) (node (lf 2056439) (lf 8781713103371979554824) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 125354795688036) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 6346436649659320827928) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856248672278) (lf 1071955126732570632) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1024109) (lf 8781316789903305113614) (lf 1024109) (lf 1024109))) (node (node (lf 10404369013426299748362) (lf 95666840666158) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12416524441) (lf 123158188490816) (lf 12416524441) (lf 12416524441)) (node (lf 7181475939) (lf 12013830180) (lf 7181475939) (lf 7181475939)) (node (lf 3391763) (lf 8781442893991406600212) (lf 3391763) (lf 3391763))) (node (node (lf 125905692565667) (lf 138551552344136) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953575583) (lf 1144006672785473576) (lf 12953575583) (lf 12953575583)) (node (lf 15906726115) (lf 1112519965682810988) (lf 15906726115) (lf 15906726115)) (node (lf 3178821) (lf 122057602613296) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 7305793455477668479024) (lf 1335429)) (node (lf 11745435815) (lf 1144031962425442390) (lf 11745435815) (lf 11745435815)) (node (lf 106115624272048) (lf 1135001672419442732) (lf 106115624272048) (lf 106115624272048)) (node (lf 139104127590605) (lf 6051198663690790535176) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 756688309946753158) (lf 13087408200) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 61026049777679) (lf 94567664255020) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449862223) (lf 136354475212872) (lf 7449862223) (lf 7449862223)) (node (lf 7852433461) (lf 8781343810401557757964) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339658901) (lf 878296496611885096) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996881045) (lf 9371909843336049639448) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159665344664) (lf 1071955127001006092) (lf 123159665344664) (lf 123159665344664)) (node (lf 1148555360443547838) (lf 107761669537806) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2080563215) (lf 107214464221236) (lf 2080563215) (lf 2080563215)) (node (lf 68723570860085) (lf 1135043456009207928) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789637) (lf 14898937907) (lf 15369789637) (lf 15369789637)) (node (lf 3178785) (lf 130852219371546) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3293535) (lf 8191246189211708604484) (lf 2483101701)) (node (lf 10920724719606218145800) (lf 1144039659006836836) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1026932878448541828) (lf 9150449847353957941294) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826438291503) (lf 8191093033839028895752) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7526974222789667537028) (lf 878307490654584856) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 1144019868133081152) (lf 1450033) (lf 1450033)) (node (lf 123159128408208) (lf 9372081013107238862932) (lf 123159128408208) (lf 123159128408208)) (node (lf 2040055) (lf 7231916387398939181068) (lf 2040055) (lf 2040055))) (node (node (lf 10268893331) (lf 1135014319756378152) (lf 10268893331) (lf 10268893331)) (node (lf 2023609) (lf 92369446633512) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 9932529684) (lf 16846119067) (lf 16846119067)) (node (lf 3162371) (lf 8707745986390446866446) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552427150) (lf 954868683447631936) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100906021021) (lf 6420241649148895789096) (lf 139100906021021) (lf 139100906021021)) (node (lf 13208400238163494748198) (lf 1112519961656279088) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440943) (lf 96768029491236) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 12416524425) (lf 1144050654123114616) (lf 12416524425) (lf 12416524425)) (node (lf 180324806475784) (lf 1008911882130030650) (lf 180324806475784) (lf 180324806475784)) (node (lf 7584210993) (lf 7305757404690416893960) (lf 7584210993) (lf 7584210993))) (node (node (lf 7600842271574581174410) (lf 107213927710764) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 97318524526761) (lf 136349106503792) (lf 97318524526761) (lf 97318524526761)) (node (lf 7852433477) (lf 806234502379896840) (lf 7852433477) (lf 7852433477)) (node (lf 16980599003) (lf 8707863078881247084556) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428896601853558792) (lf 1135001673426501676) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 1135002774078980142) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862815) (lf 10335182874) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195149) (lf 8707601874500905631764) (lf 3195149) (lf 3195149))) (node (node (lf 29140078370853) (lf 1144019867797536832) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808193998979228) (lf 864783494948585512) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 136354878750888) (lf 1071964471440556100) (lf 136354878750888) (lf 136354878750888)) (node (lf 3424567) (lf 8191237164420267802660) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511117) (lf 125354795728996) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794243) (lf 1026943873228505152) (lf 1794243) (lf 1794243)) (node (lf 2056403) (lf 6051198665889813790732) (lf 2056403) (lf 2056403))) (node (node (lf 5570256915) (lf 13087506544) (lf 5570256915) (lf 5570256915)) (node (lf 483379) (lf 774702706307989528) (lf 483379) (lf 483379)) (node (lf 14430134471) (lf 806229005090111500) (lf 14430134471) (lf 14430134471)) (node (lf 139105067180221) (lf 6936669404126758780942) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8043618172539944263818) (lf 1135002772938129454) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1531963) (lf 1116998271174115392) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 1112496871106445348) (lf 15772459235) (lf 15772459235)) (node (lf 3178773) (lf 8191237155624174780436) (lf 3178773) (lf 3178773))) (node (node (lf 125906229469349) (lf 963886881576763476) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325179) (lf 1008901985585709100) (lf 17114325179) (lf 17114325179)) (node (lf 1126030764565946594) (lf 6493884492663606050824) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3293509) (lf 108864268189756) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 122058944790596) (lf 286725)) (node (lf 6641602578041397330052) (lf 116561319690324) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575921) (lf 7084387488397454164012) (lf 4362575921) (lf 4362575921)) (node (lf 68727060930661) (lf 8781280757807751200776) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 1035914785378320414) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634058124478226382986) (lf 1026926275673751616) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9224480056518695862450) (lf 7305577262904345001996) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 139648446849150) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 9371729699350954491928) (lf 1466531) (lf 1466531)) (node (lf 15101255893) (lf 792710503654096908) (lf 15101255893) (lf 15101255893)) (node (lf 139105000063164) (lf 8781343811501069385742) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 103914386186381) (lf 98965375221812) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001394393243) (lf 136349911810120) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930162520133) (lf 1062939679261089828) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227927) (lf 8781541973183208931348) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3490135) (lf 8707755012281399296048) (lf 1597575)) (node (lf 11745419399) (lf 136354475827320) (lf 11745419399) (lf 11745419399)) (node (lf 1614019) (lf 1144037462198173740) (lf 1614019) (lf 1614019)) (node (lf 1067481769849749676) (lf 8191020976244990836744) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1155211) (lf 13087408240) (lf 1155211) (lf 1155211)) (node (lf 105015240155279) (lf 1144008873016803372) (lf 105015240155279) (lf 105015240155279)) (node (lf 1958095) (lf 136347495825480) (lf 1958095) (lf 1958095)) (node (lf 16980549861) (lf 7305649320498383061004) (lf 16980549861) (lf 16980549861))) (node (node (lf 6641530511650192507012) (lf 878307491728326696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 1134990677303492632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 9529876494) (lf 1794139) (lf 1794139)) (node (lf 8523849793) (lf 7231916388498450808846) (lf 8523849793) (lf 8523849793))) (node (node (lf 87421577519247) (lf 1144013270727770164) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810925) (lf 756691606333358110) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906676933) (lf 15839158380) (lf 15906676933) (lf 15906676933)) (node (lf 3457315) (lf 8781442897289941483546) (lf 3457315) (lf 3457315)))) (node (node (node (lf 2483200005) (lf 3375461) (lf 8781713136357328388164) (lf 2483200005)) (node (lf 11879653543) (lf 1135033563021803622) (lf 11879653543) (lf 11879653543)) (node (lf 98530627489893313900199942) (lf 1008908583192444980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203773485287) (lf 107761266884616) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 9961448981879698046982) (lf 1116976279800709144) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62125695688745) (lf 138548129792072) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 1135043460572610680) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583224) (lf 7231970430594467725324) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14429642899) (lf 878304193461829676) (lf 14429642899) (lf 14429642899)) (node (lf 1564823) (lf 837764099160358956) (lf 1564823) (lf 1564823)) (node (lf 23354900570) (lf 882803943187972116) (lf 23354900570) (lf 23354900570)) (node (lf 3482023) (lf 8707863079980758712334) (lf 3482023) (lf 3482023))) (node (node (lf 158333969612824) (lf 123158390112320) (lf 158333969612824) (lf 158333969612824)) (node (lf 139101174472877) (lf 9297933724652820332584) (lf 139101174472877) (lf 139101174472877)) (node (lf 16040911047) (lf 1062952874139287612) (lf 16040911047) (lf 16040911047)) (node (lf 3244337) (lf 129753378816036) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764803079) (lf 3309935) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416805) (lf 864774701003046936) (lf 59926672416805) (lf 59926672416805)) (node (lf 876635) (lf 963875879145504832) (lf 876635) (lf 876635)) (node (lf 1007715) (lf 8707745983091911983112) (lf 1007715) (lf 1007715))) (node (node (lf 9731956873) (lf 107215269888064) (lf 9731956873) (lf 9731956873)) (node (lf 106114751783057) (lf 1144052853481914492) (lf 106114751783057) (lf 106114751783057)) (node (lf 16443416773) (lf 882803942382665736) (lf 16443416773) (lf 16443416773)) (node (lf 16846250171) (lf 81373390077966) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876937) (lf 864786795295408174) (lf 10268876937) (lf 10268876937)) (node (lf 12953526453) (lf 1135006072613863476) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161194654) (lf 999897533902471194) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3162383) (lf 122055723565076) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414894044227608610) (lf 15033983048) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228341807) (lf 1144006672785145896) (lf 4228341807) (lf 4228341807)) (node (lf 1925227) (lf 1112519963132674118) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 8781541981979301953572) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3490121) (lf 129755660517446) (lf 155659)) (node (lf 8412526040113556504708) (lf 1144030862913814612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 532529) (lf 864785693971841068) (lf 532529) (lf 532529)) (node (lf 13429788193594314408036) (lf 78074452492296) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9740205152083657170950) (lf 3277185) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1062952877965025420) (lf 864783497096069160) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15906480325) (lf 1116998268758130752) (lf 15906480325) (lf 15906480325)) (node (lf 8121131093) (lf 6051225687487578062860) (lf 8121131093) (lf 8121131093))) (node (node (lf 10182836929063844724740) (lf 878307491057238046) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 864774698855563288) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101255833) (lf 882803942651101196) (lf 15101255833) (lf 15101255833)) (node (lf 8523735135) (lf 7231862345302922264590) (lf 8523735135) (lf 8523735135))) (node (node (lf 103364630364300) (lf 963869285632622644) (lf 103364630364300) (lf 103364630364300)) (node (lf 1126003273486450842) (lf 136354475507832) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 64328208785445) (lf 16577331248) (lf 64328208785445) (lf 64328208785445)) (node (lf 3490073) (lf 6493992588950267789338) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3244381) (lf 8781713125362212110384) (lf 1335443)) (node (lf 1384489) (lf 139653010251902) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 1144008871808729132) (lf 1613893) (lf 1613893)) (node (lf 62129856929895) (lf 84671522357256) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 147335430619140) (lf 139651064135806) (lf 147335430619140) (lf 147335430619140)) (node (lf 131404458745999) (lf 98965710766132) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893165199) (lf 1144050653250650184) (lf 13893165199) (lf 13893165199)) (node (lf 16443547829) (lf 96766418878476) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957683957892) (lf 123158389915688) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516135) (lf 86871888166942) (lf 516135) (lf 516135)) (node (lf 745499) (lf 1112496869630050318) (lf 745499) (lf 745499)) (node (lf 8389599345) (lf 8781442890692871716878) (lf 8389599345) (lf 8389599345))) (node (node (lf 122608365592731) (lf 102263910432826) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187765) (lf 783713204097630238) (lf 106115557187765) (lf 106115557187765)) (node (lf 15369543845) (lf 15973376110) (lf 15369543845) (lf 15369543845)) (node (lf 3309861) (lf 8781532969282489057306) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3539301) (lf 8781713150650979549278) (lf 10000343173)) (node (lf 11879653541) (lf 136352529055856) (lf 11879653541) (lf 11879653541)) (node (lf 1035945575865442498) (lf 864790092018352180) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1144045712696983758) (lf 130851011411976) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 81605370723245044522893318) (lf 1143997877564981272) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 62126769446957) (lf 1135024763506229334) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698586323) (lf 1144050653250650224) (lf 14698586323) (lf 14698586323)) (node (lf 2056315) (lf 7305793435686459179020) (lf 2056315) (lf 2056315))) (node (node (lf 7895918115861830975622) (lf 954870334929666092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023575) (lf 1026915283510263852) (lf 2023575) (lf 2023575)) (node (lf 69825364418591) (lf 999880487445356564) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178761) (lf 6493947549655459119124) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 1035935129564659776) (lf 1335331) (lf 1335331)) (node (lf 139100905971869) (lf 6862999535715749363752) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407143297191) (lf 891820490371940420) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375413) (lf 7305703376888051138596) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597689991) (lf 3391859) (lf 9597689991) (lf 9597689991)) (node (lf 33538124849165) (lf 1143997877900525592) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794253) (lf 1135012667535720512) (lf 1794253) (lf 1794253)) (node (lf 2007267) (lf 8781541966586139164680) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 117658214293590) (lf 11879456909) (lf 11879456909)) (node (lf 106114751733905) (lf 954848893110747160) (lf 106114751733905) (lf 106114751733905)) (node (lf 1761367) (lf 999873892053663752) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 7305577264003856629774) (lf 1024123) (lf 1024123))) (node (node (lf 1269787) (lf 1026927929101942830) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 105563585839168) (lf 12953526441) (lf 12953526441)) (node (lf 1843423) (lf 1071955127940530202) (lf 1843423) (lf 1843423)) (node (lf 3293455) (lf 7305703368091958116372) (lf 3293455) (lf 3293455))) (node (node (lf 88255274414894044227608580) (lf 13087146056) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341855) (lf 1144037461929738280) (lf 8523341855) (lf 8523341855)) (node (lf 7449960547) (lf 1071978769118249054) (lf 7449960547) (lf 7449960547)) (node (lf 3326269) (lf 103365904662576) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 130857722298476) (lf 1106053)) (node (lf 6912548903) (lf 1117010364661170262) (lf 6912548903) (lf 6912548903)) (node (lf 869299194305118384) (lf 123156845625388) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13429788193594314358828) (lf 8190993954647226564616) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 684626317392527492) (lf 107213927612460) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941189316623) (lf 1134999474738790440) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989319) (lf 9372062987713613070400) (lf 6375989319) (lf 6375989319)) (node (lf 8389566517) (lf 7305604284502109274124) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182981059645284720644) (lf 1134993976845107230) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103916265447573) (lf 1143997876692123672) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711852185) (lf 1112511163147206668) (lf 16711852185) (lf 16711852185)) (node (lf 140203773386943) (lf 8781388847497343172622) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2080595983) (lf 1026927929504596020) (lf 2080595983) (lf 2080595983)) (node (lf 35738222026797) (lf 136349911810160) (lf 35738222026797) (lf 35738222026797)) (node (lf 13134604253569890156580) (lf 13288128563) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3277083) (lf 108861986488346) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3162463) (lf 8707755018878469062716) (lf 1089541)) (node (lf 10920724719606218145828) (lf 1117018061242564708) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 11953940565910645915652) (lf 864786790799114286) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826572574767) (lf 8781343808202534502408) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95118293082253) (lf 878297595049787416) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176731410574) (lf 105562780860480) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15101190289) (lf 1135030265627770964) (lf 15101190289) (lf 15101190289)) (node (lf 1040503) (lf 122055186694156) (lf 1040503) (lf 1040503))) (node (node (lf 5838675991) (lf 1116985075893731368) (lf 5838675991) (lf 5838675991)) (node (lf 1564857) (lf 774711505353801768) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 1062947927880466446) (lf 16846151899) (lf 16846151899)) (node (lf 1729451534465302592) (lf 8781496933888400261134) (lf 1729451534465302592) (lf 1729451534465302592))) (node (node (lf 999886538786652302) (lf 1144021520219095098) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 103916399665325) (lf 864777997390446622) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074083391570215076) (lf 999895880608145456) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457321) (lf 8707863086577828479002) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3539303) (lf 11074117765) (lf 11074117765)) (node (lf 101716705222793) (lf 139651063988336) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466157489704943750) (lf 1135030263480287284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1144045712428351662) (lf 8707655911099364409352) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 113811198828687) (lf 92369446854696) (lf 113811198828687) (lf 113811198828687)) (node (lf 11216124835161333678124) (lf 1135032460087623780) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8043744303020015894674) (lf 806222407751811080) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523833403) (lf 8191246158425383026700) (lf 8523833403) (lf 8523833403))) (node (node (lf 1677893641) (lf 107213927350316) (lf 1677893641) (lf 1677893641)) (node (lf 3825639465) (lf 1144008873822109740) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862875) (lf 1062930883906732052) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293449) (lf 7231862348601457147924) (lf 3293449) (lf 3293449))) (node (node (lf 1017911383462019235) (lf 1116999922857476160) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298023808194401697948) (lf 7822284270745919422504) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16711999657) (lf 999906877402497092) (lf 16711999657) (lf 16711999657)) (node (lf 3522869) (lf 7231970443788607258660) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511141) (lf 10470162504) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794255) (lf 9298113881832055013440) (lf 1794255) (lf 1794255)) (node (lf 2023651) (lf 78074720927756) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 125357413072996) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912512144) (lf 9297915701458217795608) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12618104419007622332438) (lf 1112519958971924488) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389500989) (lf 6051225688587089690638) (lf 8389500989) (lf 8389500989))) (node (node (lf 102815008792731) (lf 107214061568046) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622825) (lf 1026926278626541632) (lf 16711622825) (lf 16711622825)) (node (lf 6778806307) (lf 11006828580) (lf 6778806307) (lf 6778806307)) (node (lf 3424531) (lf 7231970434992514236436) (lf 3424531) (lf 3424531))) (node (node (lf 125906229436579) (lf 139646433034251) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114341567) (lf 9298275998224501112872) (lf 17114341567) (lf 17114341567)) (node (lf 16846266603) (lf 5460866824533992112136) (lf 16846266603) (lf 16846266603)) (node (lf 3195205) (lf 129754184122416) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 8191237171017337569328) (lf 1597573)) (node (lf 11342766215) (lf 1144031966183538774) (lf 11342766215) (lf 11342766215)) (node (lf 106115490054320) (lf 1144008871808401452) (lf 106115490054320) (lf 106115490054320)) (node (lf 139104127590573) (lf 81372987424776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 756688309946753156) (lf 116561319952468) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11142328850567662002214) (lf 1026915282704957484) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6375989263) (lf 138553498501192) (lf 6375989263) (lf 6375989263)) (node (lf 16980582645) (lf 90169349013516) (lf 16980582645) (lf 16980582645))) (node (node (lf 117110136316053) (lf 878297596123529256) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460757) (lf 123155503775768) (lf 134702859460757) (lf 134702859460757)) (node (lf 1117015867253227672) (lf 806225706689396750) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1148553160883421374) (lf 108861181181966) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375596055) (lf 1116991672963498036) (lf 6375596055) (lf 6375596055)) (node (lf 68723570860077) (lf 1144050655263965304) (lf 68723570860077) (lf 68723570860077)) (node (lf 15369789605) (lf 14899634270) (lf 15369789605) (lf 15369789605)) (node (lf 3211553) (lf 7231916395095520575514) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 8707755023276515573828) (lf 4630585349)) (node (lf 10920724719606218129416) (lf 1144039662764933220) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8412670172895966150788) (lf 9298023799943902789678) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110621361578709332567834702) (lf 8707601867903835865096) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7527046280383705464964) (lf 107212584845336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365801) (lf 15033565256) (lf 26941189365801) (lf 26941189365801)) (node (lf 13826097296) (lf 1135032465456332900) (lf 13826097296) (lf 13826097296)) (node (lf 2089207) (lf 7305703363693911605260) (lf 2089207) (lf 2089207))) (node (node (lf 10671562903) (lf 1144006673658003496) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 1134999475544096808) (lf 1564851) (lf 1564851)) (node (lf 1126021967331868826) (lf 9933086740) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227907) (lf 8781532962685419290638) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140077751713934) (lf 954870336271843392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557138605) (lf 7084324435803647606824) (lf 106115557138605) (lf 106115557138605)) (node (lf 13208400242012120989734) (lf 882808893070671932) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457327) (lf 103365099356196) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3260781) (lf 13221798021) (lf 13221798021)) (node (lf 6789194545579406164104) (lf 1144050657881211000) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 180324806459400) (lf 864793390553235514) (lf 180324806459400) (lf 180324806459400)) (node (lf 7584194609) (lf 8191201120230085984264) (lf 7584194609) (lf 7584194609))) (node (node (lf 7600842271574514024582) (lf 95667981738030) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 106114751783085) (lf 138548129792112) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704818709) (lf 9127223304) (lf 5704818709) (lf 5704818709)) (node (lf 16980598971) (lf 8781650055176219508748) (lf 16980598971) (lf 16980598971))) (node (node (lf 84122774184073) (lf 1135014320024813612) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543129) (lf 1144009973333737518) (lf 4362543129) (lf 4362543129)) (node (lf 140202699612319) (lf 792718200235491354) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244301) (lf 96766955749396) (lf 3244301) (lf 3244301))) (node (node (lf 55528357437477) (lf 1144021520621748288) (lf 55528357437477) (lf 55528357437477)) (node (lf 1564735) (lf 9150449844055423057960) (lf 1564735) (lf 1564735)) (node (lf 15436906664) (lf 999907975236206643) (lf 15436906664) (lf 15436906664)) (node (lf 3473719) (lf 8707745998485074772004) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13356032135) (lf 3473785) (lf 13356032135) (lf 13356032135)) (node (lf 130304812916909) (lf 10470162544) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925315) (lf 123158188130368) (lf 1925315) (lf 1925315)) (node (lf 2056371) (lf 81373255860236) (lf 2056371) (lf 2056371))) (node (node (lf 82814444134824463330082835) (lf 136349911965816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 417827) (lf 783709902878392344) (lf 417827) (lf 417827)) (node (lf 14967038151) (lf 1112473779751305228) (lf 14967038151) (lf 14967038151)) (node (lf 139104664527037) (lf 7231817309306648477710) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8043618171440365453450) (lf 1135014320159031342) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11585104751533025091634) (lf 1135012669683630144) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15369789603) (lf 891802890870874148) (lf 15369789603) (lf 15369789603)) (node (lf 3195157) (lf 8707745989688981749780) (lf 3195157) (lf 3195157))) (node (node (lf 99517413499013) (lf 123159530987604) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 783720900679024684) (lf 12819226783) (lf 12819226783)) (node (lf 1941613) (lf 7231754255613330292744) (lf 1941613) (lf 1941613)) (node (lf 3342661) (lf 122058407919676) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155655) (lf 3375433) (lf 129755526299716) (lf 155655)) (node (lf 8412526040113757855906) (lf 1117009265149542484) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362575921) (lf 9297996777246626889772) (lf 4362575921) (lf 4362575921)) (node (lf 62129722662957) (lf 5460875831733246869512) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9740061028098481635332) (lf 3416479) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884109) (lf 86871083188254) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679557) (lf 9150611986836148224064) (lf 1679557) (lf 1679557)) (node (lf 2007157) (lf 8191020978444014092300) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 139651064234110) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 7822284261949826400280) (lf 1466515) (lf 1466515)) (node (lf 16711868629) (lf 792710508217499660) (lf 16711868629) (lf 16711868629)) (node (lf 1139548161054703804) (lf 90169483231246) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 103914386137229) (lf 107214463893556) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001528610971) (lf 138548935098440) (lf 138001528610971) (lf 138001528610971)) (node (lf 55531981545509) (lf 1062939679999754276) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375385) (lf 8707863083279293595668) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1204363) (lf 3539287) (lf 8781541988576371720240) (lf 1204363)) (node (lf 15503581351) (lf 138553498624124) (lf 15503581351) (lf 15503581351)) (node (lf 1630403) (lf 9298185928430976794668) (lf 1630403) (lf 1630403)) (node (lf 1135037413930401964) (lf 8707529810309797806088) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1171595) (lf 136352529252472) (lf 1171595) (lf 1171595)) (node (lf 131404458762415) (lf 864786795630952494) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695887) (lf 138546787516488) (lf 1695887) (lf 1695887)) (node (lf 16980549845) (lf 8191093036038052151308) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822122132367603810436) (lf 107213658587176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 1143997876692451352) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778331) (lf 12013649934) (lf 778331) (lf 778331)) (node (lf 8523817073) (lf 7305703364793423233038) (lf 8523817073) (lf 8523817073))) (node (node (lf 122606218076311) (lf 1144021519816441908) (lf 122606218076311) (lf 122606218076311)) (node (lf 11658630518499585720364) (lf 7084324430306089467934) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 15906676901) (lf 15838666860) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 7305793443383040573466) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3391845) (lf 8707863110767084290118) (lf 4630683653)) (node (lf 11342766217) (lf 1144040758518464614) (lf 11342766217) (lf 11342766217)) (node (lf 98531217785703672605851654) (lf 9297996781644673400884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773485231) (lf 108860778528776) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961593097067773902854) (lf 1116999920173121560) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62126769446959) (lf 139647641436232) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 1144050659827368056) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 7305757406889440149516) (lf 2040053) (lf 2040053))) (node (node (lf 10671546503) (lf 864785695783780396) (lf 10671546503) (lf 10671546503)) (node (lf 2023615) (lf 864785696924631084) (lf 2023615) (lf 2023615)) (node (lf 191323345469524) (lf 891794094777851924) (lf 191323345469524) (lf 191323345469524)) (node (lf 3514795) (lf 8781650056275731136526) (lf 3514795) (lf 3514795))) (node (node (lf 19327877150) (lf 1026926277485690944) (lf 19327877150) (lf 19327877150)) (node (lf 139101174472861) (lf 9371720700947792756776) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911015) (lf 1112518862949941308) (lf 16040911015) (lf 16040911015)) (node (lf 3260721) (lf 130852890460196) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1543626759) (lf 3342703) (lf 1543626759) (lf 1543626759)) (node (lf 33538393350157) (lf 83572548304920) (lf 33538393350157) (lf 33538393350157)) (node (lf 12175328519692063621130) (lf 123158187802688) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 111830139851395718072385586) (lf 8781532959386884407304) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456911) (lf 10470121544) (lf 11879456911) (lf 11879456911)) (node (lf 106114751766697) (lf 774704908015599640) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295802005) (lf 1112496869227397128) (lf 14295802005) (lf 14295802005)) (node (lf 16846119099) (lf 6493920524759159963662) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416393365) (lf 878307492130979886) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 864793393506025530) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161129118) (lf 1062934181702950938) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211535) (lf 129752305074196) (lf 3211535) (lf 3211535))) (node (node (lf 88255274378863047984037892) (lf 125357412614216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341791) (lf 123156577517608) (lf 4228341791) (lf 4228341791)) (node (lf 7449976939) (lf 1062971569863491678) (lf 7449976939) (lf 7449976939)) (node (lf 3440955) (lf 8707863092075386617892) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286739) (lf 3539273) (lf 130855172161606) (lf 286739)) (node (lf 8412526040113757855876) (lf 1144030866671910996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691421873) (lf 9150449846254446313516) (lf 106115691421873) (lf 106115691421873)) (node (lf 13429734148749317144620) (lf 6493893499862860808200) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9740205152083657170948) (lf 3309953) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1062952877763625100) (lf 92368640999464) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758931085) (lf 1135012667536048192) (lf 13758931085) (lf 13758931085)) (node (lf 8121131061) (lf 84671790792716) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182981044251920580612) (lf 123155906650142) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93091568025198314593337364) (lf 9298023787849274884120) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711868569) (lf 891811141905858572) (lf 16711868569) (lf 16711868569)) (node (lf 69826438225983) (lf 7305649321597894688782) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 846763051944411276) (lf 123157383045172) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1126004372998078618) (lf 138553498763388) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604257418382426180) (lf 12616958003) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162395) (lf 8191093043734633545754) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3277149) (lf 7305793462074738245692) (lf 1597587)) (node (lf 26940786663433) (lf 139653010710654) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042054213) (lf 9298276000423524368428) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929839) (lf 7231817306008113594376) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1206988890263601156) (lf 85772108652568) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 855780697969049742) (lf 1135006071808557108) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040845519) (lf 1144052852273938504) (lf 16040845519) (lf 16040845519)) (node (lf 16443416757) (lf 103363488743436) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957885309060) (lf 1026927928699289640) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 974887) (lf 123155906789406) (lf 974887) (lf 974887)) (node (lf 8255168603) (lf 891811142040076302) (lf 8255168603) (lf 8255168603)) (node (lf 8389599297) (lf 7231970431693979353102) (lf 8389599297) (lf 8389599297))) (node (node (lf 122606218043535) (lf 107214866874426) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187757) (lf 810734799177547806) (lf 106115557187757) (lf 106115557187757)) (node (lf 134706081079493) (lf 882803945067020336) (lf 134706081079493) (lf 134706081079493)) (node (lf 3375401) (lf 8191246166121964421146) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11074084997) (lf 3359079) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 138547794247792) (lf 101716168319113) (lf 101716168319113)) (node (lf 963883583311200390) (lf 9298023803242437673012) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1144045712696983726) (lf 7231916385199915925512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96216999387271) (lf 1144021517937393688) (lf 96216999387271) (lf 96216999387271)) (node (lf 62126769446953) (lf 138553498665084) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698602707) (lf 1144052852273938544) (lf 14698602707) (lf 14698602707)) (node (lf 8389615723) (lf 8191237151226128269324) (lf 8389615723) (lf 8389615723))) (node (node (lf 1253401) (lf 123156846174252) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 94568469889068) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12913288357382577635406) (lf 999897533499818004) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3211529) (lf 7305604288900155785236) (lf 3211529) (lf 3211529))) (node (node (lf 10699552943005363372067) (lf 105562445316160) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 139100905906333) (lf 9297969753449839362088) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076870067985174806694) (lf 891820486345408580) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391797) (lf 8191147092427720228900) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3473779) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723173) (lf 86871888756766) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925325) (lf 1144019866924679232) (lf 1925325) (lf 1925325)) (node (lf 2007251) (lf 8707863076682223829000) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 15033663627) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544936) (lf 123155772538904) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 52232641372183) (lf 1062947927477813256) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389615725) (lf 8191020979543525720078) (lf 8389615725) (lf 8389615725))) (node (node (lf 10404368998033136959498) (lf 1035923581135798318) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526425) (lf 954868684588482624) (lf 12953526425) (lf 12953526425)) (node (lf 1859683) (lf 1112519960179884058) (lf 1859683) (lf 1859683)) (node (lf 3326223) (lf 8191147083631627206676) (lf 3326223) (lf 3326223))) (node (node (lf 99517145063587) (lf 136348770959432) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575611) (lf 1116985074618597416) (lf 12953575611) (lf 12953575611)) (node (lf 8255299691) (lf 1071978765091717214) (lf 8255299691) (lf 8255299691)) (node (lf 3350935) (lf 107763951239216) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 7231970450385677025328) (lf 1138821)) (node (lf 6912598055) (lf 1135024763170685014) (lf 6912598055) (lf 6912598055)) (node (lf 106115624304824) (lf 94565516771372) (lf 106115624304824) (lf 106115624304824)) (node (lf 139104127639781) (lf 8707502788712033533960) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 756683911430455428) (lf 98965711314996) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 34637904994319) (lf 1144006673993547816) (lf 34637904994319) (lf 34637904994319)) (node (lf 7449731143) (lf 9372081002112122585152) (lf 7449731143) (lf 7449731143)) (node (lf 7852564565) (lf 8191048000041778364428) (lf 7852564565) (lf 7852564565))) (node (node (lf 86321931657363) (lf 1135014319085289502) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859493557) (lf 9150548914451132366872) (lf 134702859493557) (lf 134702859493557)) (node (lf 16711950489) (lf 1062926485121556492) (lf 16711950489) (lf 16711950489)) (node (lf 1148555360443678942) (lf 96766553096206) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 4228112411) (lf 1035926879670681652) (lf 4228112411) (lf 4228112411)) (node (lf 68723839311931) (lf 138548935098480) (lf 68723839311931) (lf 68723839311931)) (node (lf 13134604257418382180388) (lf 13289021510) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3293467) (lf 122056126218266) (lf 3293467) (lf 3293467)))) (node (node (node (lf 872488965) (lf 3211615) (lf 8781541995173441486908) (lf 872488965)) (node (lf 10920688686960707141640) (lf 1117018065000661092) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1026937276964839618) (lf 7822284274044454305838) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826438324327) (lf 90169080578056) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293049477) (lf 810731505138958360) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715618958) (lf 1116998270368809024) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101173905) (lf 1135023662652325972) (lf 15101173905) (lf 15101173905)) (node (lf 974951) (lf 129751768203276) (lf 974951) (lf 974951))) (node (node (lf 5838725143) (lf 1116999921246863400) (lf 5838725143) (lf 5838725143)) (node (lf 1515687) (lf 783718704608559144) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 1112518859862933518) (lf 14967070875) (lf 14967070875)) (node (lf 1729451534465237056) (lf 7305793436785970806798) (lf 1729451534465237056) (lf 1729451534465237056))) (node (node (lf 999903581552459926) (lf 105562444988480) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 103916399599773) (lf 9298023791147809767454) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892455) (lf 1112518862144634928) (lf 1892455) (lf 1892455)) (node (lf 3506473) (lf 8781650062872800903194) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (node (lf 12416589993) (lf 1135043454868357240) (lf 12416589993) (lf 12416589993)) (node (lf 40136939708425) (lf 1135006070466281524) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211053) (lf 8781442887394336833544) (lf 7584211053) (lf 7584211053))) (node (node (lf 7600770206283894702214) (lf 107213659275304) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11216124835161333678120) (lf 1144039659342381156) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1744981) (lf 806225706286743560) (lf 1744981) (lf 1744981)) (node (lf 17114833147) (lf 8707754992490189996044) (lf 17114833147) (lf 17114833147))) (node (node (lf 3825410069) (lf 1116987274916986924) (lf 3825410069) (lf 3825410069)) (node (lf 3825639449) (lf 864786796436258862) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 1112518860265586708) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326217) (lf 7305649324896429572116) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 1135012668542779456) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401632412) (lf 1008911880922071080) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16711983273) (lf 1062957276212330564) (lf 16711983273) (lf 16711983273)) (node (lf 3359031) (lf 8707709969688055742500) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 97318390243469) (lf 116558702706772) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925327) (lf 9371900858127027437632) (lf 1925327) (lf 1925327)) (node (lf 2023603) (lf 7231763265011608305676) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 126454307315814) (lf 1812111379) (lf 1812111379)) (node (lf 864788446778294416) (lf 9371702677753190219800) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12618104422856248573974) (lf 806222408020246540) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1024061) (lf 84671925010446) (lf 1024061) (lf 1024061))) (node (node (lf 6862900449933387776138) (lf 1116988374428614702) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622809) (lf 1035933477881299008) (lf 16711622809) (lf 16711622809)) (node (lf 106993846205060452603936802) (lf 792723697793630244) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3473683) (lf 8781496937186935144468) (lf 3473683) (lf 3473683))) (node (node (lf 99517413531813) (lf 139647305891912) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325103) (lf 9372080988917983051816) (lf 12819325103) (lf 12819325103)) (node (lf 16040943843) (lf 5682227753418909384712) (lf 16040943843) (lf 16040943843)) (node (lf 3227973) (lf 130853695766576) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 8707746005082144538672) (lf 1138823)) (node (lf 15503532199) (lf 125359359549540) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 123156845953068) (lf 565315) (lf 565315)) (node (lf 139104127393965) (lf 6493920521460625080328) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 106507) (lf 15033565323) (lf 106507) (lf 106507)) (node (lf 91277957943850287122137102) (lf 94567664582700) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731087) (lf 139653010145352) (lf 7449731087) (lf 7449731087)) (node (lf 16712114405) (lf 6493992581253686394892) (lf 16712114405) (lf 16712114405))) (node (node (lf 117108525670533) (lf 810740301231980584) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322458773) (lf 1117015863091724312) (lf 134702322458773) (lf 134702322458773)) (node (lf 136353804877976) (lf 1112470481350590478) (lf 136353804877976) (lf 136353804877976)) (node (lf 9408965512754617893054) (lf 122055320911886) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4228112399) (lf 1116999922052169780) (lf 4228112399) (lf 4228112399)) (node (lf 35738221977645) (lf 1144052854287220860) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307497681093) (lf 14899142750) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244321) (lf 7305703371390492999706) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3342687) (lf 8781541999571487998020) (lf 1409392645)) (node (lf 92919941079177) (lf 126453166243942) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 95665028399150) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 8781388844198808289288) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046286980976582794) (lf 1035911486507892760) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416622125) (lf 125353990062152) (lf 35737416622125) (lf 35737416622125)) (node (lf 123159128408208) (lf 136354475212912) (lf 123159128408208) (lf 123159128408208)) (node (lf 2023655) (lf 8191147079233580695564) (lf 2023655) (lf 2023655))) (node (node (lf 10268893319) (lf 1144021519011135528) (lf 10268893319) (lf 10268893319)) (node (lf 1466535) (lf 1144006674798854184) (lf 1466535) (lf 1466535)) (node (lf 8389353557) (lf 792714901700608020) (lf 8389353557) (lf 8389353557)) (node (lf 3252619) (lf 8191246159524894654478) (lf 3252619) (lf 3252619))) (node (node (lf 4362330137) (lf 963875882702389312) (lf 4362330137) (lf 4362330137)) (node (lf 106115557138589) (lf 774711499716657192) (lf 106115557138589) (lf 106115557138589)) (node (lf 16040911075) (lf 891816092325429308) (lf 16040911075) (lf 16040911075)) (node (lf 3522863) (lf 107763145932836) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 1144052853146370172) (lf 1417261) (lf 1417261)) (node (lf 745551) (lf 9298023806540972556346) (lf 745551) (lf 745551)) (node (lf 1657386792662171696) (lf 8707709954294892953608) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 97316511015053) (lf 107214464581684) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524526737) (lf 139647641436272) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544308434414017740820) (lf 12013600776) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114816747) (lf 8781713105571002810380) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893333) (lf 1144021519279570988) (lf 10268893333) (lf 10268893333)) (node (lf 3825541145) (lf 837768497206870068) (lf 3825541145) (lf 3825541145)) (node (lf 140202699579551) (lf 846775146571595802) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260685) (lf 103364025614356) (lf 3260685) (lf 3260685))) (node (node (lf 55528894308389) (lf 116561319460936) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592315) (lf 9298023796645367906344) (lf 4362592315) (lf 4362592315)) (node (lf 136354878750888) (lf 999907980940656710) (lf 136354878750888) (lf 136354878750888)) (node (lf 3506487) (lf 8781532974780047196196) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304007577741) (lf 138548935262332) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925339) (lf 1117015865776078912) (lf 1925339) (lf 1925339)) (node (lf 1859795) (lf 6493920523659648335884) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 136352529350776) (lf 10134659219) (lf 10134659219)) (node (lf 417811) (lf 783709905562746904) (lf 417811) (lf 417811)) (node (lf 14967038103) (lf 806234502648332300) (lf 14967038103) (lf 14967038103)) (node (lf 139105000128748) (lf 7305604285601620901902) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 8043618172539877081226) (lf 1144021519413788718) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124558541550665754) (lf 1144019868938387520) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15504007331) (lf 999889283538378788) (lf 15504007331) (lf 15504007331)) (node (lf 3227925) (lf 8781532965983954173972) (lf 3227925) (lf 3227925))) (node (node (lf 125906229502117) (lf 1035944471856726100) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 6862999537914772619308) (lf 17114325167) (lf 17114325167)) (node (lf 68727060930667) (lf 7305541231908302716936) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162439) (lf 129754989428796) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p34014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf044c788ef078e2352886c6a50e0523be05480a5031a23ba516ca2d0e4e2882194c301065124f605483031279227e175889ea21708ec36291098f6a21ac43e5107814a00a400b82890c3a082a882c30106ca0c92881c74110f21b124e1c9c30e6628824c7c98f22030d8435982f90d1e076c87fc6c5061a43f64278878837310040d941b5836a0d140dc50fb8eb643e6442879ca1ef19e437f50f58e0613a409541bd880206f2879c6a90e0543c61fa841a927b0fbc1c441bd8152029c0a481bc90a721ac4294789910e1e2249ad0d50f0d224e3c4884f910e1f3a3dcc6e30e351ede3a587d706611ece43d87b28e8b2224427465f8e8a197c49a8893127a1b2c23c84710152029c05284b90ada145c288850b116e03c43dc87b6927b02a405380a5127a1cac49589230a2e144445b889301e20b943dbc7b70312235286bc3c7031925de33e834e918b1b5c34248b7803e005c04c48af8b8e0d3a434c6ad064d1ee61ff86bd0e3619f445b478b8dae1bfc13e87028cbf1d1423c8471097a12e42b6878b0bc2178c35f88af118a274c167873114ae1b5c35287170dfe1c6c31586490bfa0f744bb865f04261ee443448c58bc21afc4f7848308e2029c052801f002e0fd4866871d0cfa1b5c2e38a5721ae026446280f1010a0bac4ab86270c12392a86bc0a9014a0dbc1a7815f147f062447e48af8e8a1e2c2f085e30af21afc23c8471097212f424184810056009c00f801714b61cac39189d314ae22bc289850d06de10e426a844f147e106c1a183f10ca6173a51fc6a50af21afc24184790052005c17282eb0ca6173c19f83430d0a105c37d83c111bb08142da48af94b627bc2418479014e029400f801701322314078808505ca25dc32986351c991e2e23c8471097215b425e80a9014e0294013801f002e1aec36586c70a2e1444285809901e21e2c17288af0256049c180818d079a22dc46e87310e46276a46ec9d70e56297a45bc0a9014e009c00f83ff0e3a06e4151814d069d22be05480a50312238c398872b1202241436b83ff0e351e2e05280a7002e007c04c80f1057602a43db8189115e1e2c46e48af8d7602a40538029004e007c00b835506b60d7c45b88b906020c9c19282eb081e08240dc85d1029a08ac1a747b78152029401380170256049c0c683c9077e0bba3c5c0a9014a062447388e9042622bc47680850d7204d4263823b0f5e1edc3a58747103e203427a845d088210bc47b85d111e51d1623c84710152029451f90d7057612e44f58931149625cc28b850b04262304508835f010a04d411d87b50e8a1e2c0ad8109031223e2877c2350f5e1ee63a587b9053943b63a3878c837b157c0de506186064182875c3030d7a1b8c34250e986020c8a193c301064d439e379901ea1cb007c00b90e382ca0262870cfbb1fea09c475650df9d5a43761398fec8da30f94368837d85f60df2830c6e320c128fe51f90d788f211c400f80171496435c86d8098a1af029c05280f1114528fe86b847908e224c45258a3f13d6021446090db8a2e12e251fca3f13d5436642788890f5d28fe49882bb0c5643642e88a3f0d6e085445182e5139e0d6c11d87af0e96213c2de84411422142c51050d9803e005c86c80990a2e288286cca21146211c400b802b08761444501842f1c89435e240847908e2029c015801f002e27ac86b822705720ffc1fe89311496294c48885d1087628c451085170a22142c04c88c1140628442b58085085e153473150d7814e0acc15d8931149628fc10a86b711460b944e7835b1442145c288850b1182280c5088085026a1104263823b09ea1ebc86ac889103d0ad636b871885670acc1a182b4a1a7074411547818ff21c26431878086430c0419047058e1219ac3824b0b86060e2220ecb0d161618145874419883a0cd420c50d19906330c3998cc6a19f32346658725199943361fa871aa197015483550c9814a014c05d50c789fa113a862c0a5050a124402a80bc90b7216c3fbc8750fed430e1a1841489ef1ae427b505d80ae4172860c29f06621eec43d87da88a3109c22850bf814a015c24780bc84ef09dc05e47bd90d61ef285ec0a701b142ee0208263015e42e616990b78eb622143e1506b814a41aa39fc0af0eba1cfc3fb8432a16b1d7c859c863105d42c620f858b086542be20f858b009210ca856c22304421942855c6a50d0942a6244803100521294853c5f109091eb641e87aca14b1b6c38150a38a661a12850c5f10c49427e14c80c8a13b129c25e509b8a6e12123d4c0410f5202be04f80aea1330124118845700ca022a064c0a10191425e011801b212b096404b50938a7e184a848c37504b9423e1b7841aa11b13cc33388212117221c43647ff91061ffa844c6590c1d421e44487d6a10b092c04b50838a4e154a840c155038541fe03480c8a0fb094c04b507b891241e625284bca0ef100436b9066a0eb1d64839c8830ec941c6441878ea0df1e444428766a0db217c41e8760a0d7122c05e47a983ce1d7443a87a88987129c06c44c1898211a42615069898e13ca833c6bd0ab61c6a832c117023200ca831c6bf043e0d3a830c3fb071d417e25980dca0bb123c21d505b8d7a192482cc2270b9d415e31982170539050628181410a4541562b88590a0a70d4c17c81e1073e0c32828c257048a0d3a827c5710b71) (ReplayFast.packedGroup 6 0xac00f8017031e242c83b89db0e4e274c2ea85110a16175c4db844f0872272c32689bb137e271c2208631085e40fa0c7c58f11ee06f4241848108f211c4053802b0052009c00f80170326063c4e985d50a22142c2eb89b7089e10e44e589bb137e197c4e3844113b615ac217854d2075063e2c788f7037a1c9c4ed86bd0dae063c28289bf08f2007c015844f136e144c35386ff0e06120c2388027002e22a4271874111aa18941e581248e83174c2cc89cb0d0a11046cb418f8dae1af4241848108e200ac01389bb031e26fc26a81370e82152c187835913021aa438186ff07961894180874b8b321a123a0c9bb031e26fc263802b004e120426a868d0d6602a4052881f0e96174c35489c7136e260421783590d8a21e43a0881b09be04243ed418f8d1a1b5c35e86b30a1a155c4db88b90e36198c40f8363068a17142e986c50a06271c43c84c5085e1d0440d84df0212063a3a3d0fd1145163e47b81bd0e661d1c2c74939815202943c38a3e91ab120c23880a9014a063437f88cd879e18923a3c6d70d7a120423c80a9014a00ac013801f0e8e1a942eb85d313de290c228881f0aae1bfc50a85990882365c34284d509c628fa40fc6d70d7a120c23c88d48e8f120c240847908e2029c0158029004e007c32f85d513de1d1c86385c50cc51d1e51a86d7103e19bc34386a70d52281c4ce842f0e8e1af42ab871b068a140a3a3ca070152029450a84c7119a1f4c3a3881d09be042451f48cd81520294829895711fa0f3c0c6481f8dae120c23887030dfe18941e788fc8e971b5c35e871b0cc60cf42df86848cbf1b5c2ec869d0a22142c26a865f0dfd163e395873311ee06f4241847908e200ac00f801714b6175428b85110a16175c21d89f708a2193452388cd141a286c51d86b70ae21a5c2638441026a10bc27a903f103e195c3a588450b1d24c610d82e1055d247e17c868f123d24ae27e856292470fcc20d491f8d660d6487f490984ba24061a1841a91ef11e423884b891ab1c6c33188c987fe19423dac3991f79197e35e85d50bae16043128685067a0cfc38c865105b60aba278c6510ba61892187c6b30d1a41a436287b5103d06f6278830f037a197c49588c9145a0dbc1fa841707220f141e0898f129d232632f830f1385225e11a87d58662421c3d744f18cbe2884187c1bd0cbe02a405284f1031202a4053856d036a1434289810902360594187868d0d1e2622187c8c90d661f5448f910305f202a4052830e8fab232423c801f0056113c35980a7014a1f3c4848989130a263409b84c70d8a21dc43c874b0e82207c40d906909ea137c2a68457088210bc4d28997132615e482d896104260b0415d80f1112d1f3e17c86b30152029436288790e820c3e3e7830f072206323a4c7490fa923261b08359123d228e17c830e89e306f428988e90a1a23b432f868d11aa0d8435988e70d8a21dc3a5881f09e2232244fc08102d5198e35e86d70e2d13c626386b309e2110447b86bf0cc6234409b90690a96153448286d7219a238c39988f88cc702a405381b5027a156c0d9890507e61ca447144f18152029c27a84f1026e152c0da88d0837b197c0de8663113e297c3968a52913f197c33187270e42293a331c6630cbe1e340de89050e4e23e23ebc30107820d9435483248f1b02a405290d6831f02a4052878d031e238a3c6c10b1145198e0de889f0cbe1f5c08487870cc61ccc3948a528cc7276c45c866312451e1e05480a5004e005c093812b079a0632331c3630d6602a40538505136e26fc042813502b61e1c3c6874b0e8e207c43f86c50cc613cc2a5854d036a242a3ebc7d7115123be2b681b48faf029405481890e5224120dec65f113e06f42b687d6915302a405287db8312238a3ebc6d70d7a433438d871707ba0fec20083ff0c561f6c45487d711721ccc46048a992461ccc49847d782660d8c35980a90fae1a9438186ff0c3a0bbc4548733135a25cc17d8213058643047c881a31fe522a61c889472202228e47183cd13011f5e35988a30e6626a44b287d7138d228e35989ad12e628c43ebc2fb04261a2c3eb47db92161ccc48847bb8d7a15b438d47b5911221da0dec1bd0cbe1d0e3a1872f0e5a273a3a1ca4f0e66275a160c3610d66442a14ec86b0f6906f632f81bd053a256c3968952853b0fd432f829d114623bc05382e508360cdc157429d87ea240432f88a906c61af444f86b312f61cb416089b11272285c17d83e504260cc43ed87430f760a74315856d0e3925ee44f88a9127a24c44888133057a084c44f893d07ea240432f83630d7a1acc00f8017013215b438e89b1122227ac31582fb07ca021472481a1218124f605480a70ab606d2480c0a906061b8c1c748a99152197a0dec1bd0786197c464c9010e5a23e23ebc3310fae1d2c43b86c4837b197c45481bd12721cb449848a991921cb446041bd8cbe0fd449e81bd06ca105a0dec8ef042622a409a8133142e1cb450881bd122124f605382dd055e0cdc20a48ef92e61cb44bd48a986c224f435980a9014a26c417d83e506621f5c3a58877031a23e41b086b30e5a268434786c4914722a439688a2913f197c4778a21129e28b436b89c3078a1c1438186a9113e441a50bc1350266285c0de891491df197c4e1865f11de2886510872d144d26c64d8872d135923be32f88ef0722)) (q (ReplayFast.packedGroup 6 0x2072406c8411019073e43581ce907b21ac424480b90d6202a41ac88710d91cf6443873c902f221c42347e5910e1f9207ec88901f9205641e888e8fd720f43f5481390c622322bbc8750aed04e643a8138802721d4009480390ea200a3c2c8830f091cee441873a9023220c41a466790e6199a3efc8710ccd1f7643786668aef210c2bb4467902a119a3ecc81308cd1e9640b84668f0b204423343318fbe0cc23bcc7dd06611dc63ec8330839f1e940e741398f0a04e207ec77101f91dd63ba80fc8eef1ddc07e47738ef203f239ec77301f9004e39e80128e771cec009507f8932028483f50cd80a210ea2b4c0a50ad10ad635e82b4a1971af4866417b815205ea0bbc0a902ed05f6054817c82ff02a40bf4455884e1152226c4270899417e053905e81bb029c06e47178d7a1c5a1c7c303071d0e36181838c8e3f1af438f47198d7a1c620bcc0a902f1135621484d4817f029405f40c1814a030205cc0a5017110e621284388e3b1af438e432586020c9282cc6bf20b1173e35f85ce88a7109c229444f884e113a2c0c42b0b0110de2128436887b109421e443b884a10ea0eac30503a9036e05380da81af029c06b44c3814e130a05ec0a5017902ee05280ba8a071b0428140d9896603624cbc4a7132d4176212905c9073218c41c50c18fea1d3a845c4ab090924ae254892aa10f0a841a74865907a2192836c59b0b521a12829c04304e2162c39f4c0980de01c41a74bd18bce190244bc91501120d7c44b4bcfa1b208d23abc7ef0ead297e1388fbc813b096404dc09b002a027252dc6f90a89295e032891494a70cc4333908b0fb1083e128834e840f083c00d820681b3029c03b82ab01b1293e266853c949706941a7478f8f1e220c523c79b038d290e488861284b7096c1a747e186621fc43f04a3f905615123c8c8850f2128ee016812a946b13a43424a318a8a26a60e5882ba1f220aa417c9a9105d28b62f185e10af2173a513c04f04a6083a510c425090e10e24f7c0a70a6e06ac4f74a1b84d63aba50bc74f0eb722143ad4a158e0a284620686f3157128361358ffe940f10343798c8e940715b425c49ff884a017421d49578152255a4fbc82f10c61fe24f7c1790042035a4f5c6e10711276e37c861093af2db405a8c08934b0dbc4d2816a93a7246c4a482c31281226605a8898939f117c37b854493970c2409549c7866e0ac24e1c78f021e220c3bd49bf880a0b524ddc5ad04151f2e3f787ca935b00544d644cb89961a12436c86d0ccd254e4a98b7c936f014c0c08101025926c60118208935b008c10249a990c61d4a3bec05b084a121c21e408f910a1df2046c08f000202324d2c345082526863af87a10395267607584ba9333044c3bfc8750efd0e2e181838a932f029c03680e501ad264e0e0898f8f1e220c3cd47a38fde1e8a4c6c5f90bee1a124c4c405038d26161058319069d206e1468b468f131e2440d49818cda19e4383497b8dba0e2a4b9c42b0d0925be5e88393179d25961b6841491730c64095446388c6117c45c496181c2432a3b1c7ef0ec51e8643187a092b722144154957820214dc0bc4953982202d455c494f806e02ba4a3c46d08d224e636086bd0ac124c62378469123317143284915806e022a40fc8f901ee207a3cac8630f29242e48580ae92271844488c85f1061243e18383050065242e8368610920b08c40f147c9907a1f223edc0430fb523f612d8163013123e604f803f015923b610a904e90bf20f442f4569891e03022b2c56908ea15923dcc47708fe158a38dc6bd07f61ee21c4c6bd0e350c8e18183b5064a0c8c1c4805903e2040401948e98602046c1b483248e871d0c4e98a570e62292a3b2c0890eca220c3a648e78b8e08aa40cc81908cd21661b883f508291d4643a8750831f23b40c788f889031d9c23cc88510b1063e0c788e911fa120423c856711ce243a47ec8fd127a23a6476802b11d2245247ec8ed11f300ac51348d183122342476c8f711d2063c476890b12221c8c3968919122623ce1fa837108350dfe17d837e91df0ce419a81b291db1cc439288ed127a294a476c731122223a62b688e78152029c4738fa1032a3ca2473c0a9014e06640d08ef891ab14c40d1816e917f0d1420d48b981ee05ba454c7cf015d22463b387f5910a1fd240fc16f0fc741c43ac47db815a10c43e7c7630fde1ff23c6c3c102491d061a481b28b1f200c43a876889e3042c451448391121f8a0dec137061d063e05480a711dd00ae47b802b031e273c0de85110a26292c460872914a641dc0df8910837b02a405281bd031206f401588f7031e273c0848a03015202940c68787079a145c4cc8a4b06a61a6c3e741bd805623e20c7c78d11f100ae47b81bd090611e423880a7031e00ac28886a70b1e1af436b83f50e061bfc49882b5078a13c2015c1bd031e0db43c6802b07ea106c17688908057063c0de802b0bae163e3c6858f11f9197e17684bc805706f40c788f70f1a00ac2c7c727120900ae2418479014e1d04326858f0cbe24e42858479090619343c688f311ce241401588ec8e831e342ea88fc8b1f145c2ec402b88f200ac00f84ed08aa11c400b843d0f1a009c2ec8517024e1f5c3a084410c62163a3a0c96f132e27fc45f8635021610bc7bf465f85c20aca2c7d03f085e23a20c7c58f11ee06f4241847908e2) (ReplayFast.packedGroup 6 0x15125e7c75d0eb61fdc8588bcf0865494e020925184e202ba927c0010159441e26a91728b73441c2dc524d8bca1bac313524b89aa45d2924c78510ae184213bc05504ed1ee623b87b90ac2100438c4bcf80ca1d3c40080890116111c1af8bcea48f17c43105245a20e2122921c35503be0c3411a9241853a1f428f7d1ef20a548ee11a923b0b2148fe23f8624a47b0a4c83f523b902e1ec28c6c039231948e629b818120a548de892874ca46b14b42a1523388ce48c68598540a45f1aec2ed51738c52189436c9172a45b004c3ae522b8b4a42823b8c195018d1cf639e8770a45301948aec03722b9489e29687d8a44b41cc3e05223893a068406552218b920d3a90fd073241148760108098a43714dc0dd521989c61a1290bc5f10ca5224601e849908ae25ec448843292af06ac4ab52058d5a48128f8c49f23e1445622b803d222948560a7812a835f06bc06b5115a132162c88a5213800e021a908c5790d09483e42f87a4a41b1f84440520b8092162c21a520980d2126406352078a02113a902c1ff21d1480e2a884ed089d480614c80caa3ff01cc42351fd80e621d284fc49f213d47ee26e914f13ee44da8fcc6f30a9147de40888288eaf1fe43fe87090eae47dc08750c1808e019422b90c0a3ef001c04451f580f2211e2138846a3e703dc8dc43fb8dc60fec38c51f1832625ea860d18d2182453a8f7c3f902f9453e023914ea3db03a48f5c27f0179468e0d091a2a3d314ec29c859f8b3e16bc34251e7a166119a8f2d13723361dbc41951e38c7e4786432876ca3bf018c23151dd832a25ea8edc2230afe07528ecc19320a542262f3908884b7091c12d51d782d205841a751d58a5a46e48389110a3a71d8c47c51d189361e12843c0d7210e42f28e7c36906491e0e3c18832a39b10bc4e451cb85560ab41a751c9835e06c41a7508787fa421a8e3c04f00da038c84251c5820205f28e1c74f23831d6c82751bf887210ec2cd9138a37b0d3c36585e283eb07d401951bb866a06da8dcc1990a6205ba8aed15d231922e60b388b8a36f111c224849509e546d603a8077069d292e0d48a4a979f08545e78848a3671a8c36590e8a363084c3f051af8a5a06540b7898f0385448e2968195224605ba8d6c163181146ae011820aa3531edc3d7823aa34f059c0af834ea117109c84551a58342070a8d1d19b2343070c8cfc7a10ed5438e02690e2a33b01f41a7519b893a466a231c19508c6031a8cdc1a1018d466627c84d4a32f01a424c8195232b031c83a80ac8c1f179c319860ea32717c484dc0a9213546460318088a31f45e4056518d82aa02222c7c4470b1e031a43ac4ab10e9462e2e285dca313124414280550181422e2f8908aa30f1f3c86b51858e121d7a8c1c5c908a5460613180aea2a312348a8517fa2ee41fa8bec1250d5e049a8bdc0af22f31f3c21951778ece1d6c05751758bea45ce2f98684a2e3049409386af21d145be3568328a2db081410485b1064945ae22382930b6e19428b4c425091a12128b3c22d011516ce24685b2a2ab12748aa5165820613528b1c02d041116ce2d989fe825f111c2c7907e825304bc00c8128a2c314e4342515f87ee1fc28aeca170159456e2f882790c4945661319099142e253a8abc4dd0fb545560d180c6a2a7137408751518b4a43328a7c4dd086145363b3875b0161452e2d2905ca29309fc85f51478dd618828a2c759015d1d2e2d1874aa287164441e87dca28311a423b8624a27f214c3bc510b893e442a3cac79508cd44f62c18624a25344a489dc5f50be644e627084e50d0905ce2968172a26f149c2a151358ffa44ce3b180aca2631d64056512f8b4e0822896c5a70c4944ae3538702a25312342d28624a24f03dc0b74143869e050c0a38032a24b41cc06351238f2a1dac06351218d5613aa88fc6f30cba185288ec5c50899426e257909aa23701cc01951198de61974308511789fa113288ad0c10865444e22b8430a22320a42a1510f891e015c05d510b80c6427a2cec1d30b39441e41a8850a20713b422550ff8a4e206287ec03f015d43e62e38650a1b311942a250d789ba10d2863c5bf21d541a6838852d02de00443c25053820205e2827c037015927be82882f4923312ac48c497b80c6031a47ec26b129d23b6255844e8b3b16742df858091cf018c06448d5895a01e406e489791ce0d3a447c253013122362b388898dc60fec1c54887853241fa442c1a310c6220e00380c690f7179c14c864090eb17142284873895a01e406b4871806e225a3edc09f0fb5207e051881e8e7f010c39f41418d820502437c269143521b620f905290d7013447e486381462352424c6b711d9211e25490c684ef029413b48438d6e413a2ddc6b70b7516f635b85bc8b731adc2dc4431883e10c221ac41f086910ce20f843287030bec1c044f38d7213ca420c6b920d11b1635986c489eb1ae427a444b8842112a0b9c0a302e505c6051817088871084221444988421122223c421088d05be051816e81970284065430d85f20c32188c2f90621031605080c4819b028406640c78142031a222c421088902b604f80ac8163027c05847f1860625ea3f7c4b113dd1efe3f887be8eeb21ec3ba47ed8fde1fb23ccc7ef0f311e0e3f787828edf1fbc3b747d9910a1f623d3c8850f4d1dce4208772904b2104412481d9082))) (q (q (ReplayFast.packedGroup 6 0xbe448253b585fa0be402081e2a7670bec17c8405074d265e0728996a763149c94d51d3a3a620ca842c0ef21094ebe2db91030ac542ee14c90baa75b19b434f93ab8b9e17729d4d1d701314e9e0289094a74b128422752c981d64b229d1d20b21261f629d0c489097d4e7e27e911ca73b018c8cd4973885225ca9cdc4a109794e66043800903cd4e5e2d692f8a72b141422753938a0a11329c8c4210a4e12543c2538f8b0610da9c6d12b0c414e2e0769148a71312349c253878a4e151a9c2c5a508754e0e24685a5086d4e0624e9202a50f115c943531b83421274293931aa6ff05ec0bf810103214df627e851aa6f7014c06051d18a4e4742948c48720f1457e03680e324e1265e036899725224c5a32ac3b922bd193e32a84770c9d4de624880c0a6ef04040bb464b89fe158a323c6470c9612129b9c69907324dca9bac2170c66210a9b9c1e106194dc61fe82b88dab1b541be536f89061f329b6c08504754dae1098234a6d30d949b3c6a921d14d961258208a6c70ffc38e536187ee0e3a9afc3cb0e094d761fb8652a54b4a94827535b909e0c32992c49f2649494602192510f9e482a9acc3ff24b14d5e296816f0fc602c28e1c03700c6470c045535586ce1ab40fd8326a6a7160c7e8534da69a05ba9a8c3f3082d4d3e1b58324a2d712648b5534d88be031a882c6af024244129a5c751010d4a461fe9290a6930b5485b80aea62b03ac98a531ba63615429a3c76f107d4d161e18418a6870b4c1ad82d4a68301048c0533f810a319a99ec23104c60b6299dc31304a2081299cc18121914cde8858299244b4894169428180aa0a040605313880e4c4a99ac37304b94cce0c980daa6630d2412e432186d20c8288bc4a9222d4c9699280c8a65f097c058532d85524982995c0670336031a994c165013523a635188e8a4e30aa493853278806071a4d8c01513614c963b688650c814c8e24b8446a643127c064531f89424c760398450a63720fc3b780c6a6330c2c557531780da130a98ac04b20d54c4e37b83a8a62306540e3879d0f361e4483980cb018a117c003816ea61f0d9c190530d84a64c2e18d8204a61301e443a53078306255a2d8d0b5016116862d885a10d094c161168583040d48fe236923ea6070bec1f387e08b7708542b885baa6030f1438252ff83423f2297ec19f12f54bbe24c92eea5f7122425e52f9890e27fa97bc5e70bde450a963c5a709220a14850516b80d241cc3ff916b019109de24580ed04ed49762b692c6933b012c07584a124ba267297ac52714b54bce0218430a5e3121c21b52038a4e2044839919b0342018490152ef8ffe41cc0349287018e13b4950444780ca111a976c26b015d4bae9408430a5d3169c311499d89162672973c54525cb44cc41952e3820e1352970d299015d0926208824905ed4b7e94c80b0908304dc42052c989164b228c1c07d2305467603d919ca5bb123c21c501988124062643c40102fd31ce639842f190d4b6e0e590fb11f125961768964a5b3129425c443d80ae10f20a0c1410a314b5e032845701114b5612682069477016451d820ca5a708d4884d1090d894b4627e8518a59f0c44427887924c94066206901895d305541858ae8a59b01e4256844ea23b12ac88e4b6f96da2dbc2178b74a5970dbc20b52c9809602ea963c4a309754b161758418a5870164095802d04154b0624c9286a57f2bac5b0810b16dd29ee13680ae94ef29d453b842f14f54af625380d6a5771a9c37f52b58ab648de200871ca1bf2d145a18393168d300e1398c029f93018c91b808a980f01e42284c0584ce43747fa4b93980a4ad45c94c05a1be3a847604c0384da3f125ffcbff1822300c1c98c0697ff2ffc602839b18012ffe1cb83a117fd04fe13482651f79047608e8fc8827704fc09d8032a573010c057476580c61d9406452b79a46018c66d52b584d63a82442d07120e61274442518f80c601a46ff4fd18086463a0a2c14500653f2635783269d9309cc1388fc89d433a8480c826d1fa13a8613382631fad2e4e7508ec904c23aa25b4c06301890336034849901992d8e5c98b6307362da2750c26b04ca09a475048a9808622a421852b388fe11d4958c6bf0d7a1932957c06900c63942956c06301154aae03d8450a5530164092473f883e1cfa837c2d5244a41fa431d06f10c54a9e6048098a54b018c8928758a54709ac32c8610a543064c2b1529f910605ba94ec52d02dd4a6e47c9299a16a150a94bc069088d4a561fe82b0a527122c25e5291812a025c10d91d6a51f42cc2a451ed809647b2946c4a709754a2e3868552a5131d8c433528780d21112942c6f90a8d4a0e02b8438a24f14b4893528193ee151a93fc7ed106549f63cc8832a4f700dc03188e7018e245404483eb02660af41098870a4f3058c93bc315024949d60328444a3bf010c056477b82aa03dc087877b20e641c48ef5273845a2452938c4b3217947b624891ec91270264287844e8c530c44449815a8473085411c46238c4611bc31442c1810a0b02937c557219549b629b817a844300cc4878221069d49ae36c86db090949a600a80230419499e36b86fea4cb1a3c3625263877e105a930c079095a42f292fc69306ba0e84278525d80e6113c2868094a19b121c866525b8be2189a92cc6d70711495e07680bea4ab122425c50b18a4e) (ReplayFast.packedGroup 6 0x185648886148acb1c2c2b254478a5a511626e8542a88709a43f6c0a30a5a1fb2a20c6cb069d4bde2f692f6a87f0fc420a543d8d76148242dc43310b6184aa1dc5e723a150e61b7816a932706644c991f2a86f179c24b8784a86b179c24b87d890832094420508d89b613648464757807a05548a784dd0ead1e068a7878122a51fb637c87eca8672ad456f943187ea1c72a17c0890116053c11692c2a84b138ca12527fa4fe0eaaa0dc65d28354a3e8a784dd251e1fe2a16c4f90d0950ae372838ca8531c34a13c1990a62154aa12c1032331506e20686f30e7140e6a0d9038a8470f2c0945421908e404a0e9c1d30b01507e43a8ffaa83b135c961541b90ea40d2a0cc40d0e1a1cda308c5e70c21505e38886e8a82b082c016812ca38b06048e24c07895a301aa09c69720ab41544218745108948560e180f32429502e0b1940a911f013c447541186020c1410544ef8bce3fda11fc003253905460c380b88273093c11f834e80d703d4035815109de04e2a07c18302f9503609e834ea8170c6495449bf84d226fa0aec15d01fe0532910d22108a14fe6027824f27f150260168204a80f0ab446a4455895a11528a9c03d02aa03dc8a949db84d2276a17ec4b103560bf40bf53f58cba10349fa911ea733072c4158548a49320c442f911e8fdb179c32c92488f2f1fb4430479382aa47cc3cb87930f5a1d449cc5405881a071aa01c1010306049aa00c82925e94ffe12385c70bc14ff69c891118a4e1374888420f8482083a082c10502fd4fee0a7851ea1a7171c86953f9863208124e1c15523e603dc4e153f790be184a2a8c1990a6215423cac0a30a621e548f953f5a7ea0b62489d2f50df2244a9fac4790f854fce3868c90a7e304040c192a8a7df137489b4999814626629efc53727bd4a56439929524c14dde0c09376a7db103416c53eba5ea20ac4c453e98812071a101c2a501b60fcc17941f5840607d29edc2070fae0bda8b1c01922c5459e030916713614f660c893df03194f3e021908724eb42d405741af80ea06ba843c52d0a8937760d58d9ba0be00840bf4d8f88da11fc3134d8980ee421a22ac6bf0d8201e422a4d5d9aba3f1a6bbc52d0a4e38c26aec26d200134ee2ad855f0a39349635f845499c711a49e74cdd892e49d24ccc5310f09255e18d8a3b040e053c116808c920b05548c6800702191f8e183830302f907be2608517013505ce0f78d250106097c02180af0ec21eb46c4817304be0a0c8b08d71120a3372041c1ef0106349217ec02101ad020e6c4808302e7010c05687610fd61f8c6c740d58ada159a041c1730b06035404185a702e6160c6ee8d7081070bf417c8043083e027c6ae93d923be04040c1922d1fa21d843ae87ad0fee10d426b808303d24f6c6bb408380c208b404190e319c505ce0b991df0ebe42cc4cc862312ae060c69d49578dd634ec85889571b3547660c191d8a7cf04040c193db80b20c6c096516181ca4f6a6adc53b22c105ce0b98d5a9b1303546c453d9933234fa6aec1731ab9035606a93d8a7cb13ec34253e3803a00c410253e18626081a9efc10102fd4f7635690e8a57b1b040a4834ea4ef05ac291522f8d7e48ba06ac0e7083e027c06a922d00c24af206ac0e7083e027c06a92770985035607380d525f54f6e25392faa7b307bc69253b98b061bac31153b78636081a99fc1bf267d18a61ab8628a0d3028c83452ff893a4bfa43dc65910f54b4602393b8a50f00e49db49058076241293cc499250d498e2b692d08ef700e43bd4c0587223012764c26b1d91437613590dca2af013493c4a5f84e6297a896c36524c51dd613c912c8aef107c8ab42ff85fe1dd207ec2ff01f9108e21185768ee70bfc3b9477785fe1dda0e7c2fd039d435e02390d6a7af121c9cd53d581de4a429e9c3f325954a5e24c9296a4af122c92b526586b249928ccc53323314f4625881b107fe037298bc0e5262d44161df9104a6d30f049b452dd80ae4b7221ec48f087904761b4811c8b3b17dc2ce53cf88ee189a6eec0431bb94f365718abb0e5e2b929e5c07321094f262509180912717742f188930b9d4f1e12c80ef01364f0e17882f707e24b2a9dec13d03754ed625193a0a767128497d518181de4bea84bc6590c7d37768c082630ec21eb49de4db58ec6477a6bec2530135358e29385509a9b03bc84b41efa76636ac24f841f01424f240b993c31ac635349e38165009a107c05091df0ec21d643af922d0f5a42cc030806921c602546ee822d01de12840f78db51afa098c9da53c3a78e107c05091ff245a01a46ca4d4d93324f1c20f80a1279635348ff93c31a8d4f2e9d98dab093e107c05093c98a4e477c0d0875920e620443c28639819618e42a953c7883e028466e806324594f160b2809ca12b03bc84a53b3883e02849d993c380d248b29e0c46d25b14ece6ca80a110ea107c93bc061245935fe0b392769afb35f48ff93811afd421602790848fc7099c9d941ef820202a40b2804f084e47fc01981ef0256135c89b8d9a82e7477c3f182ff05f605ca916c2ff05fa010c91691de919323243265365809e4d929dfc7f30865266602182ff05f223e426e8998a617016498551878086461c47c53bd85fa0be402081ea933326643ae53bb883e1f6a9dcc2ff05f21374089456980ae15a29dbc2ff05f20554086490585fa)) (q (ReplayFast.packedGroup 6 0x160c3ac81dd245e428431190731aea36b437e919b22e650947f454cb8912097c0218fd1015a160c3af922f0c4642cc37586fd1a4e42c48b994251e3d4edea659353276d532e0468e4b05760234a588043083e027c031922d1fa202b48e185830eb607746c28d87292e12647f594c9a3163f8aa63c2f105ee0fc439f5107a47e441aa62c1952539530e0b293f0a983169c9db54bf9fa202b48e1875b03ba52426c2cd871b0a524471e54bd83ba470aa58c08d1e4135d60218d75292d51ee6c38d8528f638f2a46c49f0a62068c94553c38e1a153a6a6c24b1a9946b60d092088e7f013404b91ad0135023639f808d04b203bc260809b2786097ca29c51728a6178aa45d095170e026c03894558a2e28b2a17c34f05460bd49b7c3f50ca546f603990e29a9b03bc99442a3854646f22f7c3070bdd1cfe046873f04ea3532829c18320a51cfe04680ef28aa17f421682590982026ca17873e86ff4dbc1bf5485881e30225c3c6bf0d76178239fc73f170e2b02a34c301060a0812a2ac25f011a51546a6c24b009e03bc6a6909505ee0924260809b040a01c4037840f06020d3c28b86bf0bc1515604680ef0bfa10b412c809b09824df4a17c5172901507e07793c4a6fb2b043048ac4a37b0a9c1a74d7180ea0fcc6b85033a33a306e2008560811b46f4819808d00861cfc057875f21664df42c1824d18354f6ea4793d914e94df62fe8e430df24bd4724856d0e0a32728ded033011a09342bb8e1d1fa2160ca465167a0a20bc2819c08d290935c69179166930b0164a08802300ea26125e7c41105e9241682891bc8c7b15b4260408d9ae2023439f824d0c7a039c482903304ea2f3a8b3c957041540ce2c18a9f27b6181455149058c7a039c0468d710e7e160c02180af0eba1d4445484d7120a2f3e2fe8ac10e0a2e1e3028ac48c7b35c41268043011a02bc3ac87ff20e61cfc2c185fd0bba16dc31e9033170e018c94b919b22ba3e042b686f329612e1e126873f0b0617742db8043015e1d7c85987590ffe17f405591670e0a06445e786f9170d459e2c18c1b84ea081c60b860518360f345a45033894218f46b8824d011a1cfc2c185e3008602bc3ae87510bfa02ac81982750e0a06445c18605170d40ce8b3844f0a16305231ecd71049a023439f85830bba16dc02180af0eba1d443ac87ff20e61d843f588a909ae241431e941f00c64a5c8cd942f06121bd42fe870520661bcc9be541f8c7a1cfc2c1824d008602bc3ae87511152135c48285dd0b6e1d7c85987590ffe17f43829455179f2f3c798463d808602bc3ae87511152135c39f8583120a09342ee87610fd60aec2e2941f00c650bc184863d0dea400231ec06310da010c04f841f0bce48b432b863ca83f093439f85830bba171402180af0eba1d4445484d7120a1d8442f85fd0e0a507c79a94558df2102460d8ac5258a31b2a0fd4b51e314df62b68c9c9ae3023439f85fd015635c40738a9b15820a3c3028ac5079e29d2877c56d26f92f3e223845f28e1255e1809454811b43bc12f824d011a039c253820305ee3f442c18607040e44b453e408d849a097c15d8043015a3f443ac875d0b0641cc3a8877f13620234a0f8ee500c6255c8cd8bcf1eca211c7b1541f84be3f442c189b1008602b413982bb29164edc4ab9001179e507a877cd7101ce3f443038ac09ae321b415d80431ae235d478391c3015a3f44a4b822d179e160c7e3918b1f8105c68ee819508be05c45b4821307ca43ba4abc5e700c621b4021809f083e48b40568fd10c0e18f63b0886528f6127c31e490584ea255a046c155011a51a448254bba1f602b2869c07721a552e61fa8371082d1bd637a840907555236139948ca96f528472454b58dea1842969c36125a552ce1388fc6a963327460a82750e091f3e87e87cf21ad35be6b68d6f069d52be38d817ea95b12743c254a189365282a55c6f30c2152a63b1894ea94b171443a84ab223a462c2f084fb0b561b2c4c694a4a94f09d417754a591924672a51c5b50bbd528637985e7013e107c293949fa3a248cc42b949d885e5252a4dc67b0dfd526635286fea92f51ec05654958bce195c30654938d7a193aa48c74f0ece49eaa47c47508da12f272ec5271cb92f3e0218bce8c23195c308548da76e390aa45d3b71e312f3e24c8bcea913253c50b9190a76f09d49db517b8b0645eaa3dc49f00c61d643ae90730ea2031c064947b0111521e8ce8846a90b21b471b54839ab605faa40d47d0d4a178aa3fc5ab0d52081aa3ec5e30bc215e42da547b82660fac14d8870a8f3162c309547782ce13a4291547580f2113aa39c199280951c63798544a42b46e40cc92148c7b1ad435b863ca8df1374714541d8806072a9f8c31b27e10c7e363831f09d21ac2979c04308664bcc2c1941c8aa3126c2a8546d89aa2632a35c46f0ca5377629b8ddca8d308b4a33c309040d51960b2888ea50b13742939284a8c70fbc1d987f0a8c3148c2718502a8bf1b2c1bc545d8de6242aa2dc45714ad22e602c88b8a8b310340e545ef860204aa297c5ef0a5e1e12189c31306f142e685c92eca8af16fc2f0545586ca0d3a7ddc2711f75514e2c1873ea0fb013c83e54518d961482a27c2631f894a5603c84ad08a2498411392949333126c4cc544d8d961782a25c4e9063e04aaa24c6490bb549f6a23927d224d) (q (ReplayFast.packedGroup 6 0x114086c30b02190a863cb86f481c7038c03693a70541361e13982711fa936167fc8d7584da3efa6abc30b03d5054613d81509aa71c2c2b04d3d9aae354c1a741af896206ba67eccfd19f60d3a628cd031a020d3a624c791106e154a60cc7f708690c86190809a980704f48b84b8f9be237cc1a7451d8d8214725c0d3dd26ce188a150d3170542038c25392fb238e457c12c809b155a130428b8a2d0a1a51d2556c6bb0d7e19a433a94a2951f2dcc5c78725172125de339897694bf19b42fd44c594be131253eca7d14e61cac5404883a70239ba438c0632319210629b832f108e06b48ce473da43605f22c8c3c9025513166018ffe87030654441929c844b0ec40bf421180e64e92041c0430422020c12c848901de4e6c8c0907b0982026c112825f0989089617891410b32145c82c85e084430884112834e810715dc2c8821101060e0470e8043015e1d64839806323360cb47b24381810638742c893530422020c244825f214205cc69e8f69093e0e02332cf5f04da3d4a2c8c0830aee3b921c0c043297d0846041821104b203bc1c084c128a6026a262c0af0eba1fdc219858307d7145c2f1438184b203bc12f82f105ee0fc404d836f0806053c5c3808d151e4b6c0778d53181242147ad81dd03b62afc4348aac8423020c04683eb01060844031915d070108460468ef10eae385a0ecc1d904210fae2bb8e26870302347b34131894212e2041c3810262020c262438182620e04041804307d645ec19686650912010c05787590ebe1ffc859859104fa1cf417492fb08ee392431087db8a4e1dde37585448e7b17742db92971cb60bfc7344591865a1642332c043094202bc3ac832d270239222c8c043015e1d7c85986230dd65332264c75920e639248d68e4687d704c41c081730106010ca44894f0eb21d7445490730ffe1d441f584c9065a15d6031919b2015132602180830702253c3ae87f70866160c0988751255a08b491788a909ae52240a78489094212e42f1850b0d8e113c01080150bde04ac081827904fa46ca1f5c043255a0d7c031849924f2111c904907f0d7204d410a83eb0662466c4204103a2e6040c88344c5808602bc454875d09ae1fdc2198583098a0964026816521c6178c0108023025646cc13c9364898b22a426b8043015e1d743fb84330b06096413e8623009a0594871802102560f3409343a784fa188c37e9172870304c40418043015e1d743fb84330b061d7c85987a10ec21fac19680ab074e131413c8f1902e23c4420486f727d20ea41c0819306f64f6a262c4890c4a42843118c170bea198c3818c1d0d3a1c9c60c43a780861d743fb84330b061d7c859827d0c461bac8438b490a8a060c2938f008703160c17582e917a6178c0ef91b318910cb6251856d24a90bfe021927502e31bdc858416d85461942098d41f02e2020ca588131011a392a098c24d00b2075c084808d0086107c055809f057652244a78063029e1d843ac875d11521fac83987510fee135c956843325e60d7c34b83090636084439d80f3099204c4093818d02da1ddc17f883d053a1f9c2c882350cca0cb41098b69037e3ffc1c083a6842308442ba923a82e3020ca588171011a010c05788a90eb2135c83984c51cde12748cd80691cd6128490144c599de33c4251856d097211b49778e6b24c6211c27e832f0d9640ca0e6c8851c6505c6084808d0086107c04f82bb2912253c031814f0eb21d743af88a920e61ffc3a887f72166135c9568433045a0d7c2c18153233648b42ee85b7252e13640b8845f093e07347f1904703be273c2b68545206a2e0462883bf01f907368c590ef209905c6839806323364ab404f91dd0192031c97e8213032607340ec873b02e235ac6f485371bc60cbe2b6892a839b361c4384171a3ba4bf439e40fd99321cc463340839b820e4412f93c71b0a097c0418dc104da0424021841f0576368c6ba8059049a169c9749469136248bc91f820922c651fc0e68489215245cc26287db015a135c3ac91070ffe13b496080fd09f6391a07ec043015a1d743a8875920e241cc20f809f00c6470c8c8919b0e7605640a9817101fa1ebc11a832f292e50848074171a3ba127c0b84d7584be37041368d851b46020c15d84891fa2160c8508e371aea3f1a6d1c043083e12247838059049a169c97494690eea456c917916328fe45d47918e0d0fb602b426b8759220e1ffc2768cdd09f63c726c2cdc10722097c9e38dc104da023402182bb29623f4405685830eb21d7483987511b0a09347258da31b4e525c93d90150932462c8064d85815a1d6c71e947b1b0a470c7f58499045a53226e1c6f70a9137069db825f278e097c6e0808309124edc15d8f191fa2160c85086230c4a17d46e1824d28fe1c0a6e1cd5d1c8652f46ba4dc1a76e097c04682bb1b8e3ccc6e18dc11cbe03bc12c94c69b8337046e2825f00863f4405691c30b061d6c11681dd1fae5244a4b89b1093240e2a17d2b1285d4edea0f825f00864edc11694c12996470ca6754cb845a383412f80431fa202b42c1875d0ebe188c3a890b30dd6022c52b80611e3a42c44238f1ea983023472593b7045a470ca5853c38a4e4f0a9dbc25f00864edca6594c1299f3f4405685830ebe450431190b30dd649542b694cda1623922a60d4c104be020c24480430576018c7e880ad2386) (ReplayFast.packedGroup 6 0x37e06f848b213907b61e3870483cb00ec043400583da00140f2415182a21bdc14f4acd9f6a0684781415181da0544029829f1e662abe3798ffe955331541c98c80951319ac33c85b490ab06840cc8ef6848b12942f185d9048a173a14fc0ed00a60544799870500a6122c07680bb20d6054415d829f15c22b74393873315ca2ae41fa82dd05ce44b49658aa929462abc53582130d1e0b04562429fa3de03b4562827702a246cc557805309164ce48358109273612f426084a3094e06d4544829f15aa175c2e894a315b2215455482dd1572145c0df8a6a90ab2b7431993290a2e142c5358acd010a1efe2208e6c853f03b425384a3036a2a2456e82f9057654b4a5182db05ce17545548ab915b20f841a986b7042e18cc9ba88550f7e1f840cd829eaa5b1a641aa81df06221f4414e823d010a145c535537b830e4deaa95c343066a0972a94c48b01d64972a93c1932a4b14dca91d3df20a62232901c49d240554869c0951f8eb2413aa8ec8852a371d648ef54018a4e50dca0043e989060fa2a8cc5371255545e243925caa2b128c25c544b8912512aa89c4dd2761475e04d809700e2475aa88c2ad20bd543e29d853920d94dee248828726f50aae1558a4aaa1b0d9c9b3550b83ee46caa7dc72b19910e96a7d8399074a2daaa7dcb5f073a2d92621c3a5073a310aa6cc4a709712d765ae82c51731311e394872b17dd0e7e1ca83a3073e311a867cc93219e536464844c5898a3abaa7ac3370692139c0b554d780a252f60398098980b3014a7d5491891653d2649c70b1925522639494d6a8ef098ca44544b894a12fa869c24121a51b263649476863f16ac18f4fbb80b2512a0cec26b1f7501ae0ce806a938700e44e1424984ea092243dc49f10f547be24594bc9b8304048f746d58d3652421f4c3e90da9265e6e0899682bb01bc0ae55098dbe1212a83d2b526c6036a9e1c49b278503f607e8c9caa0b03bc31e4a038946280aa81c4db20a94d2e118803726821ea43ae80092695493e87d91dea407480c98d8759249d540626b9132825f194c32682930b6e04baa7fc49d014241cc3c2800b233550de2109436a9fb127c0ca90690eb202b40008003224553ee86e8ffea9f300ec118808aa2cf10cc4fb8544840749c403a82a90406459aa7bc2850c4953d607584bca9e7232415754f18c9a23244f54a078cba281aa77c0e125f553b628292cca547179c95154eb88ee1882a74c45722d5513643a85c5123201ec171944d0545539e13886570bce5172273c05b09cd480624f9200a9cb10345b74cbb81ce130a65bcf830cba3db263accb718ea31dc3988cba98eb1c8c3958c74996f32dc63887251971513e135944ea9c74bbc3ac54e187fe1c62a6fd059044e1a041a74ec98d4a43dc2da4ea19d923a82a6ec54d1fc1006e011801b012d536ea6c90cf19a353646684c939926433ca6c94da99271c9c3958723192533463988cd0a9b31ccc39494d8a9b71c9c3908c8ea9b31cbc66754d78e423202a6ac7270e56303aa69cc0d18561c9461654d1901a21fa73bcecd00d239da60cc043183202ba89ac043226a10d2912d2250191139e2738a20a26744dc8f28833000244ca1c2c53b0709533e14c82d4a99b4f6493654cb80e611442e98096a993010c20f809f0a5a1e1489847ef830a1fba864c1872191531e2f3865913b553060d58566a97f09ac05887610ebe217c859911908ca51c2a5ec0ed20f152d622b88a8a96315cc30086cf2285528e59e80b51529525e0c28280a92b065490450d981621d843af885f21664364309549186ae042c18852458d6e15c49224fcb9f96099c1318fd49f97405c1368fcaa1bf437ca488b5f072a2d82a48c39f07322d9aa3fd47f18fe1cac663548984da3fb2a3fc7330e4e320aa3dc05906360832a3ac721157116062f98580a8a742f41fe80d6a357013c8d580988ab315642aa8484a81f0fd49edc3ef0dd126ee02e824d137543162d390c4a76f09e412685a7040d43161828301218a0a148c480b304194e962e285e0a6cb0c14180805904154c5e01e804719ad4bce236892aa45712349154dc1814e3702914ccf7032a48a296dd05b0bc14b0624685a50c41289e14185a7144d4a760c2921aa4f702942128057121d49d683a91dea47737648fe8dcc9aaf01146ab522f84f6062a914c19306060c1c67b8cfb034205fc29b8d12a4370cf41a08303060e05dc90d87e2a3d71cc40e351c7a43e1d628e1d3df19d546e62e8851e9ac30c0c1838193032a06846b091b91ba526ee18283011375446e2138305060e013488d42fd8a6e0bf26e0c06d1b8146e629b817ea35b2df41cd8b66a33301340b285eea3230a1c9bc518d866e0d0c20b4999a0e2266400891b8870b04041c2940ea2f7135c9f3517184e652d28afc80b0fb9456e356868495db10bc5765129a16a15220a8c05302a143be26b92dca15306ac06e4c1998321d7281cc6f323a61522083c107233140d63758548989344a49c14531833247cc2988c48a0670dec0bf4fe3891a16949c184e1074d3f5e22b92289e6712448f54e5f8202503a72dc52d28e1385e37994949be718f475a4de384f6061492b4dc786c208d26e2c6f90a9137062128051121d29ee0208a7a907f1e6441f4da780a2369a4cbc051132d369e8eb80949b473efc1388eb08f2f250c0ef89508deb))))) (q (q (q (ReplayFast.packedGroup 6 0x37c16dcd8b070207bc16d8cdf153b115c6cb496f99a6115c68742db85b634023fec4ed2a690b6e250867d067a0b6c9cf84fd140615b423687190ac10b6e0f782db0ff21ff485987632a7a413c67542db85b617f46c5867d0ce20cf41a0830112de2afc96a8d810b1609c486b8a9d169a353c07381bb1a662ea40ca8d6503061c1c7fe86f9184d2afe2498d8b0d0219c418283010b0616d486b824d1a9e0164102496f80861c06293841d8de64b9a16dc2db0b06340412f95928703023468042db84be07bc6c5833306820b6c126827526ca05ac20e80e705d611c41c08341066607bc0b593170bfa124c6c5808d015e1d743bf867d0ce21a0c38384eb0322486c5b787011a86454c6af470186060c044b78b63010a2bb2238c1ef19bd10762f184c10a22064453b43818bfa19f4338833d0666342c67c8155082e1c04204841c85b7097c0f78d8b067e0d0416d80e705d211c403f8abf00860234057875920e641c4564845719b6162c3e78cd719aa0c0c24c92090702064c0d091c319b12b2619f86810bba560c2e74abf99a633fc6878cf70b1648a4448447183de362c8c58471011a2f3402180af0ebe42cc55f842f23f12afe02180af0ec2217c37986129033179c24f881888e3107c6698cff19ee346c2c592290142179c24f897b0ece11e43fa93a285b7097c2fe81ef1b1619f4338833d05b62afc02180af0eba1d7c3fb90b308e2336c2c5920b15a6135c31e83890dfe2b2c3918ad488e311c40464abf99a633fc687858b157d11c622b863d2a7a377a16dcd8b273611bc23882db123236b4564858b1ae52b2632b8ad288e317f4249867128fa13042fe867d0ce2144437f86f3159107be0f78d8b01de11c4315833f0cee09646b684c12302026c250945483df362c07784710c560cfc33b93cb049607bc5164d6d892619c46c580ef04b207bca3e447188e254146c54471a13a11c46ef91fd1bd911c623883411b16038c19e81bb256d11c684e8d8b092648ec077834101c60cf40dd8303060e523c0bf84711a7254746b64471860e0c0c1a080e3067a06ec077948f02fe02ac83c84711b2e215488d818914dd42766ce83411b16038c19e81bb213a4ade181830701de523c0bf92b71a364c549648151245d4ade8f78d00a13b362c0718d2700d2466c3b3875b213a54048cc509d8926477c47c8d44937703bc83c44939b1626ec27384929a4734bc8998dde8927014407187e30156121c07793d5097a523c51084930946135cac28d231a3a44cc6a74d23867a486c1a081bb1a4634e469995891a41348e6918d650a5a4a6a691c1a114dd26ee6c587e3090e563c4dd909d19fa4adc3f1848719fa348c056875920e6466c5018d80ab1f362c3f180412b0e563cac855978ebe42cc8fc559199aa121c3f18a0319d6149c89992e709ae1bcc9c18ceeab1f362c3f1958706820cf4ac681bb090e413c3ac875f20e642ccac784d7086e160c2d295911bce565613895938de64362ac8d39d2a7a34d2ac7c303060e44dc2a185250a5a05fc6b2558d890e280aac5c7310e5e2c8aac3c48719f9560e43a8d96a13b00dc0208cda99fb039c84e47e3ab06121c3f180ef01ce334c67b806319fa128425c84e719f205542b691a31a2533f69148cf719a6343c904876b0f4242042738cf88fc7560c243833f067a0ccc1a09079097a523c68d84930946344cac387e319fa139c67c95898e1a14c2ac3d583090e12f425184a7291e561619e834106060c1c27381bb02fe0622ac1c33d06820c0c1838057091e03b40a890bf017609ec92e818b097a523c25381bb02fd43be877877aab0303b405e4c979926536c64b557fa7221d62abec037121555ee2068bd6aaf300dcabc80aea44b0a6424f9224aaf3285ca2d4bcd8bce36b24b7c303060225bc1818301072e0e845e655778abe10040a483890cf6140aabacfef04d63ac2ab9c5371cbd2a5e3908a96aae3109423586270b6955be3918b9caadb0fc4172841a87cb0d84362437d87ca0df2ab5d06301e155a6a5f901caacf1b84851537da6fa2a6aab2c6f31d81308e3798c22996b10bc65a50e1a1c2099474e555d807e5572ab1c45701192afe22b8abeaac311cc23584b8a0c7122c0604ad7a0c6178a565cad7159610bc5634ac995922b542178ac4a89f513c8705063a0c61762aafc1a324f936261a58d88aabb23e48c28114aab7554ca8a4a1b9fda286c7ff52d3857a4b4aaacc1a12a81555ea9585e2aaab124431044bb88ea11b425d555388d211b42b3555187e606daaa7cb970e5a1c845cc554d83a20822aa5c5e71d714b4e10992d2a213084c6e383610d1a44225cfd0510bc5091625082449737169c2f14aaf8dee2aba5cbcb9717361c9c5cf554984e6401aaa3c5a722824952925c6271b1e492a39ec73d0365046e08d8190aa8b09cc7fc4bed8e422fb239ec73d02ed550e13986f921b1429e3199054843b08748535541a7de20cc3d181c2aa7f096c953553d8de642c2a9dc6f3193954e629a906caa6f1c3464f553580c64c6a950c0a120e61e140638525254154ce3b7939caa6341d48cd5177808645dc8cd462d8c5a111aa97c8c924b145e601e9179129d04be0348499025d26864d0904eaa5b068490054a383ee5432853c219006515f62be803298ab1b7c38b4ae584a64ca256cc4dd25350a7e05384b3214d) (ReplayFast.packedGroup 6 0x2892455c8a70e5a22aa6bac47d08d6109421486250c4e1d2c36e86d71b0a25542128ff9084a10246ba847b12be236c4a4872727b24d441b88958a6e706848ca534d863a04aa98bc36d0fc94b3e129828aa4831d2c310517780d245da3b2c0370ec94896239846b0979475e07388a4a3a7087c2e751cdaa560aba44cc89911c924261b68908a35b03b425e4943a39a26f21cac39512920e644c14395872a0e4c4a150b987320e6c4ae50a788d6007405e83c3017542961658948a0af11f423585a729ed369e23e846b04fa4c5a629c00f001241c48398c52917f0ce445f4b6ba35a0e4c1d08b6a994717c4650c4a50ca5318624a80690342031c8cf898898a706549a64c418a5a4b9a2a3d1d30a8d309694090d69843307c612872718413076810943d1e792ebe12c85e08afb10ac2be4255825616448d942438cb209ac9128299000242e2074c0e9175e09541218c091b4d2f96a9888f8975f01448eb4b8986e62eba56ac6d7078e44aa127c97d0e5e25e200dc24f009e026c00d836904091ef629b84b129811e261f983f101b51a4634686c489bf131c56a878909bd0e761ce905707862e221cec39d259e2c541b88c1d0f7a2f942eb85d51952328465187e518824dd43488851195e213c1e083b318a631841ab93728fcb0fc4170841a8d231a44303821726ea429c42881e10fca314c36890a497cb2b1c9678b1517ca0d7c1b8839d0f7a3074ab68c412b2232bc1868c53077e2e22186c69503b649041865591878e2e22920d24126d542961d68c608f7b10643de8416873b566456382eb183a0e441b886c726a2105c1f78c6117120e741cc8caf18a61f5c8529590ab330e4420c5591872210640c687050e06124413f86d90eea30749b4839918a542960c090a527b14f1e34c8217214d4b3e28b8c9ea0af4b1456347e982aa4b3a3dec7bd17ca0bb456347bd87e20fbc1f983dd188208b460e8c61057632a417893c70dd61b44304872d0fd23ffc65687bd0c46174482b8ca2a78f327c5c484b5278e0b6c72193d91d5e1494ac7c03725cd4dae15e936aab131ae4198882509ed56160138017024946d68da80dcab07235c46f81df11e95566427887924c91d1e3a39264a9970d941de8414a96319341138652a95b09ec98a5455a68e154a8d4c3e104260d6c8d4544f8be21932a16c5230a361b1ca1651e3890e4a32330c1831f61165e8858299093e478a2c9c5930cc2165aa1ec2992011505612f931521c34384a278eb6a81b0d5c89f4a1b943630141348eac96870e6c5a150e1a89e43829bec051144130be617937ca7fb1b04a1e4baf84362eba976c04325d9333e3868ccea63b32fc660872f18f9172e2e5931ca76f1b0435f844ca76b128492a534ba5da41d484f4cc984c64d2a663ccc719921cbc64153a3891218929c7c339066a06ea30dc6170c361212617cc2f18221c846074c2f8e521c94617537d9866304c3978c308b2316440935365830e0a029a7c4a129954c5e31392b78df61bf44b952718a4e1bcc2a0524d8c4e1894375858322cd371e10982c51b8d48ee10b863b108548be34886cf0ae6199a89ec4dd083e150c414882d0f0a1fdc2f2913d21ad48564ad87d9249a151266bc52719ad47c62b693b4a38714dc0bc46158de61854a9e51af89ae4e3a844c26b2112215c43090730ec6427c00092eca237149c97350d38aa60a4c38586529a8709941188d42a13b13b42264dad894614cc2424cdb8912168c66d86269b2f1a44a584d81893a0a6438686429ae7514c0db4d71891242822e6c07d0b9a11426b6d2d90b8a4e4a6b2c527223e1bcc918885c9a87196499b4d3d81d6122c83c42038966080a67fd0bf245e443a67bc48919f9289e18d8a2699d3121c21d4cdb8df61a1266cc2a921a612cc126927101b60bd400a80231ae1335e05094ac984f0fd44f54bcd86360164a0a414387fa050a5d7c3fd28192ea6263810b09bd2e3e29a856096c70f348794b4d816a0642576c6a3269d052e351836b064d05160a581448fa320f43e84ad5826a056a49ac135098e042c27a893502b52b4e093812b06360632565c6eb25cd2b2605b84931b212afe22b8082953b115c223496f82aa03dc8d7447184fe450216dc0ed252502de238803d016e362c19f833d06660d04181830105b6039c2538cfd25f618f4a47848b1bce3464827852725ce1d643af86f720e21e848598fff27de44dc69e84d71cbe06dc6b480d7002a485216dc4711b160b6c183830308ea0d0419e84a3037605fc2508a9d067a0cfc1a081bb0666365c22b8c511b3a21540768a8285b711c405b81ef1b160cf41a0830105b62afc9db832d25f606ec076896f153b2a74041496f807a0c0467b896f1a1e48a467f8499175e3f240ef8890957f0cfc19e83330682378422b80830eae34640a88d3c85b70cfc19e833306820b6c69a8a771a3254848278de70eb24e7c27e8a030ada41cc5c7846d23e2158a53bc0ed0703122c9cd42db865a4bec0768d9d1a4e4e743b3875b23be3402122d3810eb102de16d848b1b16054407681ef273602dc8f784bd19fa128c12284571a92377c69781552ab109166748cd719e6335467585e701424ff205bcd8b05b603b4245939b09261a0433885fd04ee16d40f780a50cfa0cfc1a0838100fe12f42608473048a243c28886ff26fa02dc53b43819b16)) (q (ReplayFast.packedGroup 6 0x18744b394491bb11f9635d823d101a0a0c49688d3049e0b744e882c512ce211495b87e5067a0cfc48e484591a608f44068283125a093c116847d08d6109400e8025084e18844dc89c513f6145c7ec809904623982406c92d11a6093c4a482cb13a111762128fbe847b24b4469824f045a109411e894906563fe41308fbe865700c400e912e847b0b741958289113207fc4568899125a234c12785fd0856109c30e89c913a20b1432d823d12ce075c2c9884510961d144068849139a416c3f889b9138a117428b808511752266127822d0f160cac16e82888657234c44c423da366503c7ef4237847a0cac11b47978f2e076c0ee899493f73f7c2e889cd13572714220850b138124b621282dd1fdd234e21282dd081a3fba459d53113e51f9621287e5256e36c467382311af51f966d78ce5046235e23c5c031003a169c105465588e64952127c2dd08e6093c46986550f161f9428892548fcb24b435d88b30fca24a42ea89df140211044fe850b13f524b634e86bb06024adc4b986d7125a24fc3958932925b542cad447e58d7622cc365869d084a11cc3f285d52b5224b44d589730dae513c2049031202e196c4f68a410882288c2858a12935736bc2038dbc925b086c95b8283067a097448ed161055d22ce21284271b9a4adc48e47e58d76109400e802f124224b428b88b30256042c3f284071ed51f962128f751a8a4ada3c5c6550fca26ac3c546558fca24942128473084e27444d5865513ba17544dc944f139a2714318850b207e11044e049ab91a6093c49bc3ff065a4962469c7e5183a234a48ec425084e406c203902e91a71f9448e8924849f1f94127892511a6247649d87311265234e16e87e5049e249446986bb123a109434e89330e560b1c49f8daf2b3d234e49289370e6624ca3f8c65513a1093e3f287f111a6259c7e589ab049d3f2e7e5897f0d7a11f423992b7067a0ad44ba86510e6617544bc4fcb8e5625d2469c7f10fca10944698fcb2b061aecad74fcb884a1af4ad74a2588020ad2469c7e505ba1094012847311a626ac4a280dd1f96289452c872914524ad45304a25944a1cbc39292b514b93f2e4ec89d50e42277495a89c48fe31f943f88c1d9fbe26ae23e846b0bae18824a2cf1b287a3fba3f8c7e5128a0c0c44487f10dba0d1c4b9869d0caa4dd420489d0928b3074a8682dd0fca25142128fcb1ff20e561ca840913553f2e2128ff9081222624a2c42505123f2cad495a712922564a86872912be22244a283951ff130763f282dd20ae30741298473278e03c497d53c788fa169c2358625294609040eb85fd084a009423980dd2b5a4f1c204840d202d4f1e4e8898312ce27249e389ccab5b10ac23984270b9e485c83b9254983b169c456c47d08d618823f2c2dd08fa11ec2358429183a0db445687e5082a0d1c19e83f507de1ba492047e5805e307445695a7075e11ec1e1817d05ba10943f28f9291a711f423584730ca2174c31047e586da1094012847308361f941f988d301ba065478d55a788fa11ac31348ad983a0db416e95a7082a109445695aeab5311f423585d70c49569e16e8347067a56a260ed5a7127e56b416e8425004a11cc49995b107e20fcc90b891d01ba18d460e55b185ba106aad3d5ad2b4e0b7421286bd07ea1054ad7cd91256d56b6ad382dd2b570cec19995a9a56e1062ad3c2dd127624cc3968723126e23cc49f55a3ab4a568c49d55a592660db44e84a258e5e2892ad1c72d126d430e19b90c2ab431af4acfc6d712e556760858f549f973f2c7628ebb04c23a8a127c24f12cd566e2eb82048c7718ec804559992ea25e4396897cab230bac45542dd85760b744568ac91b4d560e32a8a55149a1ca44e854c185d62292a07d0f323664e8636b8654a6eb10947fc51d788fa11ec1b8940f082d3f7e9ba8a51149a1cbc4e84fd5944a28a43968a229b27240c47d872d11fd35d636b878b8caa29543948a4c85bb0aec00e878b115a2b2416e48ad884a364a3c5c0ed1e650b7621282dd1d6119567ef872b0e66297216ec47d08d61dd421584271aea0b74444878b0c3a195436e87f1194625cc1a1869d0b9e17623c5c47305ce22b43c589d0915b0b9c23988ad0e461e2c4ee48ad85ce11cc3c589d885cf0b9c395873114c10b9e52a872514a10b7623e846b0eea009400e90951aea109416e89af05ce188452888ad13a20e5c3978e59144629342eb851713da24cc04288c2915b11cc3c5c2eb25f50b9e16e847d08d61dd4012801d212a35d423986eb11f60b9c4e892c509790b9e23d8425084e10249ec8fd51cb240bc0c9804100ca4b9c8eb845f232a3cba16ec47d08d61dd46ba847b298222b416e872b0e6623fc5128a5d20ee4f6216ec61d08fa11ac3ba847305ba1e2c35482e720ee4e8417589c485cf11ec21293d911ca3efc173958285bb10ac2138fdf05ba0b9c65185db231a173a7efc9dd0e4e2752456c61d08fa11ac3ba847323661a743c588ad097a109416f82eb05d2328c4e489dd12ce260c492863503be3f7a456c4250e5610244d38a3d1faa077c49f82e911595306012801d212a11f4235842508e6188497d925505be0bac17493750ba2145c32894c108121cc472c89f3127654c604288caa98310944dc8925139a259c45d8633010a399a9bad37513b21cb44ea53758e661cc452c4d858e66) (q (ReplayFast.packedGroup 6 0x260c2128ec90f9a2722090c425047a11741f48121155e030412a8393139218a449281df03ba181a314c5d5139a26ac4dc42558dd60952303c9490792260a22ec6eb01823f7c11e8121084a2abc37580c113a2271428589c108ba0f2444a894888bb03044dc8031003a27ec220820b0baa273205ec63b01790fa63798fdc8243109421386f3207902f61a980c1047a00c400e812107d21c141e683cf017a08343528d750dfd02f611e8705079e109405e88d30c0d02f611e8705079e11ac00e80bd0c0e109422e900704ca03b47f7460792b21ccc4aa43e9824209560608fde846b10ac21281db03ba268c51c86ad0b6904861a983e9046a048412a83c9236509560908425003a00bc21389a30c0e175452289f31452145c288850b119609545058a19021611047bc4607934608f41c98a390d3224ec0ef86070a2e28a2303c4250852232c30385070d4213ac50c8109026a22cc31446079196109400e802f14160954ace43938856109442641218856109400e8429004a04840ff85d70d3e268c49d82e714a243ac16789b314520e4c28b88b30132396413a8e4e8243075c51c812113461a6451485111416145c46586d50fa620742858ba9143104861e481f715da23a449d810902420d6c50586971452232c28588b309be286211ac3e9047a1094018801d12ba1f9411a8a390412093452882cd0c0e407a11ac1d712ba10ac21485d70ba21a7c49d8a4505ce0d6c16482150d6e43ac11a89b314521ebc17d83df0a2e142c3db88cb026a28623f2c3e912ba0d4c11e842b084a20343f2884d8d3e16d2406c4252366052c0c388d28fcb0fa451c895d0f9a268a1f4c353047a1c1434e83cd079e10541f4872b14661cac1e6899b0e560f341e78031003a1a7420a820d12aa1f3621281e11f7d0fa61a9823d0e0a0f341e78031003a1a7420a820d0dfe1b5c212895f134e0fa451e86071099105621584250b6a175c9f143e98d3a08f437f86d714a90ec634e926686a70304472835312061cc447d435386a6237c1d888ff0d460304472823d24ce241c39588fa86a723c41d888ff0182239411e8425003a10a4017830906a6105445881250c76240c382869d072213ac37f926711d61b74483869b09e223841f487cc8c7708f421286f3200d10561d8851711fd0ec606088e50e6623ea16eca4d14aa1c84528417d8ba219420a6c511024d030611e880d01820534a608955084a231c1df88fa829b0304406823d08d610ac212801d084e05344aa817d12ea105405e82ed12660b741b2841706860fd44568a550b9e18ec52042dd92aa109445a899b03b63efa0bec0c1101a0b94452414d8182530440640c18182203411e84250e0a4c041e383c1116a3b2447a87e50c0e0b72060c0c106ca0c04406847d08f611ac018802508e600bc1d886bb0d4625cc9128a0323ae12e467e956d05da103c1d683bf0a2e142c0be86e9036a22640a6889687630304406823d11560bac40b892d077e364a060c80d047a03041d8891d2b22205c496c46b084a007412f95810829247621283c3102e231e46388b511a7368c80348c781da429a45ac24d27c522b623e847310970fc49b743b1847a0b741d88371101a11f42128031003a11cc91282db05d655b41768651040a17446d1884b12b90ec606086bb047a11ac212889907621b1c4b98dd70cae37621d8c47d08f6475c1d886e89133280ca1848958c12401a42cc46b08e6436a426c1e11fb9212e3028950818303046c9851711e1030611e8425003a00bc0928d931206237c45888f10a2223ac08586f31ef902ee235801d01760bac060480d883220349a283c51096106c1b88d92909711f4212802508e60fc41fa83f30ca603744a2897512fe1c8c4be480d847a11f42158425004a11cc213880d08360d0c1f883f507e6194c06e89450b9e25d44bf89710c62408432e9044901b106411e8031003a4cec406846b003a0f1c06090e10fc9205e424895c901b100c1b8836d2b460d9420c8391047a203421290e710920b2c40b899a909325643968954902f44041658a4c901b25743f8c9a3220229623f2c3c711b51e2e2ad871a8bb7007401781250a2604b220aceb12a923fe216ec425200d093eaba9006847b08f416e85db06e21f9423e846b049e18842d185db047a0dc435d862705ba11ec4b98415075e1e2a20ac37108fa11ec42c93db0829176e12785da8fcb0cf420d478ba1e21ba22edc47d08d6189c11e82dd08320cae1e18d92849f08f4127822d05ba176c19595ab047a4da4496824f05ba10943f2895513360af40ed89751af235ec3c547e585960b144a0956d11291e2e95b943e8bb708f4127822d05ba11f42158473084e18741e290c30bb60dc442c943f0ca64eaa2edc2dd047a0f14861824f045a18742fe842b08e6109c2ed878b0b9e485c1f8943f29960d441b7880d0fca28f45198727146d1f96212842903be1a642c9884d102e1d2443c831102121f943f888458d4e13aa406c99b133e1c9c4d347f1941228143938a0e8fcb042c36288c68f17093c116861d047a0f1449682dd0856109400e802f084e0fd436b905b299610543c5836f225604ac3f882c51466266c46187e514091fc600e802f025610944b68963116a25ac3f2c1df2b3908f649688d3049e08b4212823d101a1f943f886bd13a23f7c162865b256e) (ReplayFast.packedGroup 6 0x42c20d813682b706f410b86d7067a11ac23987bb097104de19e86d7084a10a4351838920ee155c2a5890d138204dc362830f10ee21fc4de90d521da13dc275851308ae04240ad88ba837b0df47ea81bd05b9024e0499334837b48941fa80bb14b20d640de89b304a24b144b2895d21721e4a128c0bb07ea0c2423e846b0722105c31382512196117431d891684a3109454493e304a2093420d463b86b211f4215854b0aae286409b891f061e075c50586ab2ae106f605d842b08521b8c875871b0f1649bc355854b122e28640de8a0a882f02ec91282eb268a240a1bec0bb13460b743568a5114b210ac213836506fa0e44874920503ae07ec4ae893b0bc20b2c82d890312fa44148848a0a86fb0d941fa86bd0c761b8c4d986cd0d5a2964528922508fa10ac213879720b6566420b841b077a0bb4ab8893b06fa075c3f387b31b8d1e5e1b2922508360bb42f04793a20224ea198c8eb085e23d217cc13d0a41085e35295a0821755844f6821713e2042c39389f8821727b4085821713e2489439989b905da0db48784217842e27e405d879713e5085e08585d513d21adc1ba89ed244a02ec4f98517117a175c285872b13ce27844dc813505da4c5c0a6841b12d2261c1ee821724760be4a06410b821602ec4f9410b8f2627c44f6922508fa0074239802f0a2e22f428883310f2e27e439589b906e20534ab689870256194c4b4810b0c6a3da23cbc69d08d6568419e8a0324b11e4e36185e313da02ec399872713e626e44fc86a507ea568439ec3330dd302dc15d841a8da328244f8842f146d176e46685da8a3b0c04354868487c71aec28e43df87c60f7c4da46a381822712350c12509d51a4635395a0829b11f423583c10fae4da40a684190eea07b2344cd5d1d71197e1f9813d0e7918ee21584290602456a303c33926610a0605d828114c108d60eb82348c0b11fc3dc44158d3e10522e6c03d25ad13c62148dac86af0d5c27845cb8d7a559a1d1c3a318850b9e20182e68b7b1cac66845ad808610ca297c4ab0b950d8e1b1869089eb16b44ff44c7894211421f2c68d07c9120e252925488f712ac2e640bb8dd602ea1d6c0390f250e765c394a486c300fca2e435b80ee2612195c41f24590c365c38a2c85cf324ca6d42c18d7e537a11dc49b0a5d05f62109434817702ec16e82810856109c0be83f505820b9c20d836d04764b6c4bc423b81760b74140817d07ea106c1b2899f04760db4ad1835108320e441868817268a23fa173c0bb058229344f882dd017a11f4235801d004a109c17382eb1092189c304900d08ae425472542e78176229a160c2dd050202ec0be83f5047610ac21386890e5a27b417382bb0582105c1c8832b12660d84362887709060d6c96d959886b722941758849061a1b444cd83ad135d0cae16e82e708d611cc32f42c18856109c1b795a511860b0410982152b32416c52042e78e5a0b7414080bb02fa0fd411d841908360e441b295a513364404195881682fb29743968a54829704dc98188808177558428882dd06e21aec14080bd0176475c20b833d07ea25cc34f862882431e5c497892103c2246a05dd5610a220b7414080bd01760b9c1ce8629141e269c2eb85d10a16145c49f8a49143a233c1aa860681770e44ab0851105ba0dc435d80bd07ea43c415d80b71b4e11ec0a580bb214e02d4896956d02420e4c1ad414b85ba55841b890f108f61aec05e82bb016e369c1fa839108fa11ac23984bd01ce55b4175889902fa144405e8031003a00bc10484c7225a052c28b8126898f007401882090b790d6e26384f5085e252c4b4892706b6261a2dec4c709ea10bc4f6894b0106249c30281dd1d5113d64b6892f12a20d6c4ca44c7925225ac4a6835b131511ee28880bd0bae0bb4450889b085e22721f4c3e913f90d6e1aa830c85bb3f7c11d80bd13a22714288850b0a2e26f44e088bb137210bc26381351392175c2e889fb124a273427a835f042a208c429829d0b7a196c9b642818e160a041ad82dc875b0d941f783ad082d0d6e393872314b10a06385828106b6144423d82e70c76268c05e850b0a2e28644f988cb085e0d5c51c85d70ba224ec3038a4485cf144418082e68c771c8c1ad851108f602f44cd850b0a2e284c4f688c306a60d5c2eb85d112662904303c085088224d223dca0b0e4628121adca290e46288a198c9e50a22277a173c6bb08fa11ec00e802f0a2e1a8c4b986e907de0eb4896812715d90a0611d89d90e46274211dc23b0e160b9a11dc4031fbe0cc4530842b0852181c2eb869f0ba224ec8758a45050229441ad82cf042a26cc35b850b0a2e0bec1ef8a19119604d43db87af116608ea303c331017a28e414089f3085e144450543318502181c28883310e6218ec05e43318e6210ac21485d70d3e174428b82e7140a24cc4618a410a1643ac1ad86b7042a284c4d784c7026a0bec1ef8331104a13d422089ec8c770d4c4f6462993f228f42178a0e8c0f100c7ef445d8802419a1f4c42f143d0d4e519842f1409083610689c4829b0074017851702990a065148731144509560a5828115d908f62ed84ea841b288c3958a2e824300c400e959b041903066c28a22817b0d4c060823d0062007405e812113b21c141e683cf04aa081410686a50bae1bfc9d089d084ab030409089d9047a1c141e78949079a)))) (q (q (ReplayFast.packedGroup 6 0x188a44bc2631fe1225614193e08a3b5554375851c91031ca45cc487f911e438c8e74863a772152242cc49521050df61be888500064512426c6c70a3d0fa619e83e8909311d46138652837306e42b046ed8dda151239ed24508911a46082873d02fd155e3488556904b171ca204823881a31f240fc283063628ea40ec67b0cd613aa40bc6a722564dec275480d899e105211ec23d0c411fc6054810100651f9ea7986508503109414087028fcb03ac83d47d7815247a420a47d5884a1c0a3e9c28321411f361358e408f7f1b1c2f147bb817a173a3dcc2671ff11ede13390008f6b1c4409747b3880254423d8c6b908951ebe9d786508f2f1bac894479386160442316c4210c591e2e859878a8c5b1e143ff862c8f1b0404095478ba06a18823a0c5e508291cf612d855c8dd344e49c146d58e9a17321bec06906f91b463f9914e8d9b149420a4691895e1a42355c4190c522ac2351c4b121511a8660493a88d2314d42fc84148d1b37041a7465587f649b2323c405132518ee20c8c670c5310342048fec8c4b1c9456f461b8a4e05f22edc00f1aad123e37c8057091e4b7421d84d70b06290c6e244438d6e1ae422145ad895e4acc49c4597876e0bba2aec019243915661628bf88aaf12bc95890a30829147693f90b08997028c9134485854e0bc417a840f051d11f6212853c88e7194c0689552803b007430d4143803a050a110c01d0441051600e8144843b007410e413b803a04ea14fc01d053d11ae00e9192885700742ac41f5803a07d2214c01d0c8d109e00e890e884b00749354417803a426a20ac01d09090f7e00e90648067007401942258a6e08948e1439585064ba21c9c7f50b590c869878320871b036c03a8401036d0df6431915486d710c4a098432866348543b342b787fa1d0415b43278dce0e3212bc257179d0c8e416877f02210beea97944e85d71afca4942dd87ea496215cd1c923690ac6a548832850319bc29e42298a4608a429042518d5e0d9c193423d87964d9a11cc23917462eac1628bb4847308e45d082c7174908e616182cf175908d65b981bf15dd08a635584ca8447084498f90cd26fa174c28494d6842f14b440f420d894e53ba0fdc03d086904f600e810100a647140bc8dc103764e3c09e814722fa0c8c09241ed8e4a1ca457041158bce19642cb4111822a000c08841db80d212648918003232d05369c78c03037504de1b381fb27b9042e217808c817b00741118229006502ee00e89eb2a120e2204cc1b7236900c68a69494805f15744f540258a4a51c200ec0bd003a0b74ab080250a2200c2012c403003a00941fa810b005e105c20d8419017625741b2836d2b460e443f8402f8216007491282ed05ca0bac04c80bb005e2962085c01d004a02ec47994b910b24894175895d01320bb449d823505ca25f450588cb06be4dac3d8884f0daa268c1df89028133489423e846b05d6189a017c93b141625f44ae82350d1a4b4a012c281003b00c4017801d08d611cc25c930103da053420a8216803b1a740179267066200bc23e801d004a11cc213820d0a2e1444285810b04a217442eb83930c9a02640eb81db026e249445d89d11382273404286310f7d04de35a872b07be26bc4618a13148224cc17d813683b727744da8a1d119e24fc52483df05f61ae409bc08506ba04d410a87d5047100be912847d08e6195401886bb0d3a0cc428882b12b424adc0178337066a0dac1b8837504a2174430e864d026e0e547f682ef01ce0ae2017d2250caa00c435d82b1256e144428b801d005e08f40a6841903b604ac0768190847b195491280310d760ac495b869d2b4214441988517003a00bc12885d70c3a169c5c0812b072a04dc7f680ed032208f209bc13713a224cc1648954826f04dc49f872b12490ac632a80310a2211f42398333067a0cfc05b82bb065a106c92c82510bae174430e864d0562274c1be8933059a2492198c3030dba0cc21f4c333016e0aec209437d85920af44b34353879e2d32198c6bb0d3a25ca10bc0310d3a042c10b833084a3042c4a183530e5618a211ec8fb11ca1cac48341db8d761a7421584290d0a1b7423e846b256e489420c82ed258a1dd446d88df11ae23840ed87b4842f109400e8429005e14543504137859e4292060c24d0b6900c609b80c1244a10ac212801d004a11cc14086a52b0606f401882ed262e0db420d8419068e0fcc1e383c5256e0374ab582530b6900c60609583037a04dc9129583050211f42398427170e00c420c82e50ca6463418640318d4a10ac2128031003a0f141e092b711b906f6199833d0dd1056e14c804322fd04de09b80c108d611cc25c8425003a10a401782812b061a9c0de84eb0a260f1c3c641378da2042c06086290e4e0d4a060c15b0182178c91282dd026e0fd4176841a826f0b741b685e28243096c2f140c182b61af423e846b084a10a436b82170182048435392bb0e06176c27541218242056c08583530e661b42060c0c102431af436b821702b6042c09b8121132a260c217898b13221a9c35e86d7042e10942148ad50479085e21584290a3904de0ad86d113aa1a441fa873c82431b5c0ad810b026e1a444a183f507d249bc09041bda44a11f423592c50c4a1c12090d2250612147c965908f07220f141768121123d04de1ac868f016e0aec338833d0666) (ReplayFast.packedGroup 6 0xc9614183249417477c0ca8a0a9413101c50446d382523a0235ac21b2369190e32192f70fb2190431f86d30ae2450a321c6b50d6e190a52ac19300c244924efc9df1c62065470a40b980a602940c09339017211b409e439d95920e7241fc1932a31068e02c87f082df03dc0d1816f107e5232528c19523424772360cb1515fa18d458944538d82114a1c5c3f7071529368368436949302145f34a398cda43da11fc75b0f2208fc05649df8342277a373c195042d1b9637286e691e3437c30c83968b5f12342d78a3887170e2c37288f0948b1e849934a41832229fa51ecfc30b66404251cd1750fad2716875948284e709cc4e24a2da73e28b251bc4ad00f2140427e88bc946709fc2488f33017e014c0c5456b895215aa517c52729fd28b625593b71453171425588751196008415389491192193c23f8c868ad7211c27e8537004215ac1fd817e94471434966439d849a0e72373c6e7082926fe29688a090c32fe45ab80b5154d1f2e32c94c7053221843e589be943f1be42c5920b143e1fec23293f6943f4a0490548ad80e622b250ec5372999286e296929923bd28662a48a139b6a20ca506c2671419283e97787f293cb09ac4f280ae941741d4900486f90de301475b49e58ec227943ac4a0984ce00fc9a44a058df6189a500c299201d27fe48f8c5693fb1bcc87e83610ebe119491849fb86360a2a4fcc705070a1bfa422c8450d4e526a4f9d1ff204922ce9ab8003116527c612991aa93a710844e9490d863a24324f6c52d0a4e3eba4f5d0b705a127a68e380b0931f263c84048ed80e623b24f3c829226d114e35f845293cb1f24432907300cd27860da8941150d277e0cc8e0893bb013c12994bc93b30d0419f807f084d26ae20f89ab2215275626b859093a726ac44349d1806e39124e6c49d118d272e3009386918f00dc46349c99f0a04047d949c782aa264a4e2c5b114b527060d093ea937b149c96f49b98bb2474c2f149b582aa3322457c65107fa22ba4d9c46f0fcd26260ca8988935f0a4c48c43eda3fa40aa033c26b0cb2179c14c849f2112090c84f887b110e48049a1863f042a16ec03383ed227d26ae3b788188dd317cc2fa86e8934f0aec24985a51fc6268e35f86bb0bb1249649294fb1901267e9db8de49337127c8ee4783a88a1e0c8a949958a5a3e5a4c8d1df216a218a4c5d24f28e5261e0d0939d233e4fa24c2c04325cd260eab683f1138d25fe62a87170dc210524bec6f725cd25e653d90b502e125d6588808517c125ce5ed8c4717e50a061408414926730a43948c0c87430e84499444d89f611324b8cc9918ce1cac64f496d98d232943948ca891032e544408b7892d732946548721194d23c64788b0b015210524acc46929d521263998c9a88eb11d4a7846ed8a561bb23f4c47f10911a6634c92428d1f1a3c3f444d180321342492c7311249231635e88c48fa7169c3e94917867e2562195c09f06551a6e2fc891686af1a6c1ab43e387c650b24b4c59919b5259e2fe8a1a92cb016456949638d7242324afc2c323511fa60ac87e892bb196c6c04819814220624acc3491b111b0e361954e90ff0d2c4ac402984a6013c00f802910fe082a4acc347055e0baa4aac5d50fcd0bee2f882fa92a3138c8b246798cda19e4381494d9936319c3948c9e92971244a7b49498e360fdc32749438d7a1b8434284cf099a147a268c4d10289243e4878ac4828b051428148fb909623ea358c6fd0d6125064a08f39032a3ea24a0c1a103323bf2164cc7d183e0b245f3492d925a2504398873315c1250655b872d157122561b68894927f4edc499493b971a2e2c3998b7292732b6c56f872115b924d66618cc10e4a31f2499d19d240e0d3a312cab50c4a2b72497c019281123fe47f892f0e661cac571492f95b61ca456f492d95ba2b6c3978ab4925324a45bc8b3b05862d62494c929058e0b1459c4929966e0b3c5ab4927a63a249c66287331901249e398872d18fd24963918c82872f2dac5af8b65072e2d820f6d3cd03da51d455b4921952a2a5c549491d97d62fb45f4491b880202ea48bc535282d243e5618721158d24362748128920f06a4a884903998e5224662872518fd0e863608d2487370e6c5548c628737240c1d0839b18b5240e6228397189523fe55a8ab70e4e2aea1c3d483070e238247dd4b111eb0abc32943fd88020ff432948c58d4e23122decd5b02f10e961d28b5316862d121d1cb6d0e662e121cfd47f21a232fc3948c7c87330e7c5ff83a3189e0e6462f43ef9926325c86785bd0e5a32521edcc9d0e5a326a1ecc2a707b10e7e201839f17fd0f6690b83f505dd0d961b2833507de21a41ed436587b20f5c1b2886891e31b9c1c548eb82aa018c8d148e9814a124484588e5895617c42e294f091c322249ae838a91bf01f43f348dd9fda0c2c77348db80a606049bc48d7880249621d4c6f727d210240c990330751234e7e782671ff9233e0d093e8919b4e7c71d4245848a02b2465c87500f6467482886cb2749231e03193729187454480d48bd9ae6035a45dc98f280922d63ce879b0f2241cc94f48b3800e4652458c04d0fe122b602691db0fe122ae05a8b2a914f54747cf48a5832a49f2431c4dd10c6461a0f5c041183207ac26b89ca912f225c75948a1a1ae27dca22489d89ba309244dd4771e16099c78448998512)) (q (ReplayFast.packedGroup 6 0x137404080c31d7e122c0aa90c10ef6408c7d08cd1292e1bcc31493989ae70aec05b84dd23de43043bd8ed5145a3a5a36ad4e90da935960318be49abb23ac1ce48ab931a16ac2ec439d915639144558e4b1aba22ac1ce8d651aae388a6b2cd651ae635726b2cd5d11560e746ba8e231aca39a26bac0690932010c6ab93731c4935766ba8cdb1ab935d6455839d1c8e22ac70e88ab0f9f01a43e78e489abb22ac6fc48cd81e218f2455c8cd200e22ac1ce88cd1aba35d46bed4bf203535d66be94bf1aea3daa6bec0691afa09ac4f481a1200936065f290049afb3dac5f2901c9af310643828b7c9abb34f475848cd873a23346ae88ab1af23e0ca5f8f6c9af712740d0852721a6488a6bccf671af235ce6b991de9af3010c6bc806909324dcc7b74d7984d645dc7b24d7591f235ce3d787589abb0e744668d5d1adb355c8064d6589ba44ca6aec8cd1aae23e43ac87af00d22f9480847af8ada1294501846d08de1eba6abc8f90ebe42cc6924d4581360bd40a7941c9a4b13748fc48cd873a34f473e8eb7115623325d3c4dd13ee435a4e5c76712b647e24ddc19108322de23d7c069093241cc3ff920920fe064c14987ae919b233431e89ba919b233450189bb89ba3ad48f280691d65233675980c310fe01a426e91e51a023ad462289f721ae482c2c18e9d0d43094c02785dd0bc6171c36586a0915703bc25289bb098211bc15d81ef04b202740b481610a2e4ffca1747cf89ba47923b2c8ab174d0e768fe8e4523fa392c1ce89cb23fa12ac3e78e1b0eca49443ac84d72702389427e856d108e498c28d807b06ee05aa3e7d1fd13960e7446682710b161f3a466c4ab11f6233254bc8fb152d339e7e7951d1f19335e0d094049397272c1ce91fd018633468f7847b0916029425585c5223a4e7c96c850b274a54ac15780bb0c9d272e8fe8df8873b0e7466891fd1c8a392c9cf8e1d19ce3924976875f21661d6420f84dd230e272c66b4ce7a73e387c25588fb1ca533969018f6e99a30e748fe8e4519a2336c70e84ab11f6392266dc48b140533466fa84ab018603c447d863d1c0127de4fb91f891f74e04888439d85760e7216ec2dd11f5331e3938c6a85f7129417d4cc59ab60c0c0bb4327a8560c9c20a4cbf8932108405087850bca45aa64fc66f29351146252848709721714228441d93da107264bd2ef08fe53a264ac47b0b8a462c84885d899274b6423784a511bf171446f8874990f47f44d9c0f1094a171443a939b00fa26ca641c0cb0eb130760ca823f183931fe07784c098c7316c0c64c5f81e229ba62dc4890be235c41e78620965f09fc92b4235846a2cba23ec47d0829315e24e88c71cd93156899904891c3064ca02414d8be2122405484a5082a14ec2358101030223840a64c4f8f36032e24e90731022032c2a982930e16328a0a6d37707fa05321d3c5f1094a4ac4244827d074e11d45b286a52421312e1359014988f135c9be4c3797aa30dc1628c7091c706540d08fb6903702a40c688e289a30aec268881a988b1c5423784a5096e0ff4aa94c439c9227047214c299d6a27047574c25832a197a60ec79d2809300e7da81db208d20ae0ed8faa8cbf396c4159404875f060408083bd075e049432f937697ff10343799398955b3e848778f6e952709d454947b5894a35b239fc91123f117e642e8597a166396a112d1a12411058e0b18224890b17e43da4163849603bc252907d1afa41e4038806f02c611bca17422581de096455684850e7d05e60bc817f044a165a5cdc253276a277428b8b9a97f354b44438f8097db3d34a8e8f6e979f064c9048ff094bb128c52e4bc9816e33923b2d1df11f23882360c49f0eca0a4c3604bad9cd2465c7184a0584fa28125a6c5390a76168491f46afa2de0ca4357843c8fe302a45a687f0911b14dc44693de975746844bd4ba98322195c5784aef81de4f2c125804f15dd2e962c58e16974327dc21a4b0b89961d9c3b84aefa12a2bbc6be438187022c2a306c5e70cae1bcc8fc8831105a217c3bf94ab0c1a07840884b999c72386caaf8e2a971b37546e889e520392e162f39096915f0bac4574473896611ca514d39f145104f60c0813c93070104a7348d385ca260a3c1c52d0f0521bea3b88d28ad74e7c2b544d1857621ba23ac47f08e90f6625283d8870303bc1c04027804e13423e9c4890fa52dae252944e922f0cdc48b4b658912496a5afc53925c50a7e244829e88d712242354229a7fa08a209ec0a9027925a64b493a28faf12343eb44b18cb6506215cc4b105712d6621286fe969b04ec03f4a7b8e964e8a4fec2651ac91e4e4888e168bb7195c7c3426d9cde09c432b89fc821b09b453d87610eba1eb43bf8793235e176c020810c968b06547d04451894211449c9801514412d0e05b8d0c966f30fc5e482cf18692c560d081951d2d2306460897f164d2c4ea9691e112b92c46a0a906e961703b4260804b04b2522a57ec25901de4e9c04d8aef898201c4576c51706192b8e14c8eac944b158c512856095c31c3475a4ab7956e3c7a56dc58328cd2b562c188a11d152b4e365830c82bb13fc0d3815c958b06547cb4ac3a2ae54fa55bd3ef1dc90fb61f6902295531bdc7f64a9395260bda50fc26f09ba287a553d1ff1f0d2a5e8ff8fe695271044a424a6184e23f0a52ec5370829296660b808515f5) (q (ReplayFast.packedGroup 6 0x32c52344838a76040490d917d1ab61c0c16ec5790c4108f675a80c3047a2c5429380cb05b908f60b2804d094a17c49588489015204040c193f1082a35fc8be8125243611d46ad8579047a35c20c7c489094a17c407d80c31d7e063c0d08527082a032c23a879b10524fa47f68483036a15140e386eb0e5e1cc431085d11771120e05b804d094a17c49588101030645f41cec5bf1ab502e61ce8d3d01f6054405c84831c6639bc72a8d77032a1b42241c0b91a7a03ec2418e490342197c716448382a2390205ccd3d1c9603ec06181511a7a060402980b92ad604f423f825f1c82120c621477b8e0a106431486f30cba323a241c0fb09164d947248e370b16129488f885720e620446bd439d86d637e41ce8b1509063b0474c8edb0a4e1b4624e852f916a5012241c39d162a3ab432f8e8e873b3adc75a80fb073a30a40d0849d1fda4bd441490731022358c27688ed24123af21cec10102ca013406193f103060e1490d917d024e135c2718eb50342340c74e8685241614bc3f9921f1d650dae6fc82bb016e058c07dc7cf06d603ec241839d139a3dea241c36b01f60e747bd8e83273a06848f7876b1ed61e84a02439d86d603ec3bd436b873a0cb407d839d094a0dac7108f7b2302524424186d11ed50dae1b580fb073a1e2c73181a10a4e320c47c478b901e0dac1ce848301f602ac47c87590f1647f481d480f86d601a424c80fb007e1b569b990048da31e2c16e44cb80d212649b98e6286d7132c07d839d094a41ec1b580eb23de39847318e4f27020b72265c06901f60e7483d836b01d647bc7318e4f0817466c8cf8cd686d70e7424180fb094a37f476791810f163aec16ec79b19ad03ee1ce832d081603ec0558081073a030c431840b01f60b741ce85f1094a4ac424482bb016e0dac8ef875929d2203c7c0436b8816273407dc2dd1eca0b74205839d0be2129406186d511be127401e8063083e1b449ce81a10ece1da43b5895b0f221fd43a887a110e20dac6a38f6d1a963d3ca7c94c5099610cc07d88d19b2e42c21b5c49d007a06847e4939d0ed620e43b488030ea21d9c3fa84a50be217f4315812f252e1c2c10a88d121320daa468d4271e9921c622b94051ed91b4601e85f1094a4ac424480a9082a368c4388e851eda352497f82310da23d5a438c5f10912129420a8525197d1b5624e82dd0816018c1ce85f1094a47bc9ce81a10a4e4c6c3b4876b09da200c41c85530e1619342db8a9d223a3a1216ec40b05ba0e74055808101861b54431c0f120f5203ea26939a8dab018c47c8be50ebe42cc26e8dc310c609f47fe42dd873a030c83d86d501da0b7236ac39d0816055436a880f081623ac6b9840a8dab12942f886d48817102c3e7c32d0739102e205839d0f9e21c471281a10a4e320c8ef4871873a1294241918110e2477c3af87a10eb202ac5f6878b1ea20654a024871873a120c25285f1091202a420a853b0a72149402180ab0be21294958848923be4b9c3ac86eb0f1618846a7874a8f9f102c3e78df5073a102c71281a10a4e032c3cd91ef280a387a3e7c39d094a4604a488e7f0ffa3a1a205c39d0912280c205478ba0e6122425285f10342488c06582930a4a328c20a80a9127a2342205c40b073a12242f884dd230e23e42c1878b0ebd102e1ce840b01861f3c40782dd8be2122425280a5082a149483d88a10b0635c43108287016a0b74212912b0c522dba407c0c3073a41ec07891fd1d7a3b543feccd70a4e068462747cf894a47bc8c08e0111f637fa368c2851699102e1ce907b081603ac3e7440b89ba01a48f28eb4873b1b44803839d08161b444078e83006e1ff49cf8f790f5e44c2407ccdb0ff9102e1ce86d10ffa26bc01c8063273e02b43ac875d0ebe41cc3d787512166373c6e5887102aa51c422c808708be203c4d088e725fa4cac20591b0935f1ff466d86d11d611ff63688f61073a1b443bdc8eb20091b463bd86d1073a020406187fd273e280c7c1848b08ae3a240418d5c841f167410787bf8f7e1a123fec77b0da20e744d787fd007a018c04080c31aba0aec0aa88f909ba461caae87590eba2b644d090730ea2117c20488e7010e084c34c49af99b61dea3fec1550ada4e7c64b8ed68ef71b447b3839d0da22c1c3fe8b070102030c3bd80f111f215dc83c875908ae11bc8398ad908be149c47389af208d1dee061808308ae0aec05b84dd11d6411c6f58a290ef63ed2583d0c123de122c67c84dd25b20204061815511d61e0c8238fb50f6a4474668840d0a1a525c20c8b0699f323ac81447fd8da20e744758eda8da31b443fe839d018633e4040939f1aba020c6d1c4571ec533e63fe86d1073a15b4257803d273e280c2458cf91d0a115c3d78485192e1fcc0a790af086239ec26b859d07c527de4fb84308da3355c36848258bc620942ee41a7834e192a368c6d10ffa0e7404080c31abb18f4501848b01e11b463fe839d19b613749cf86d102aa1bcc8fc9399105a10243bf87f71d8e044486b920b0612160c752827525a91b4622b87af0da1325e25784570b9a325c3a647fd9aba3d946ae839d0a4e129465f8f630ffa447265fc49d007a115c65f874d0fe64ab4219822d0b0617742db84472a6620126c9c457025d361622b8ac09aeb16dc54e4d5d9aae0e746ae8d7309ba36146ba4d8989ba36160aa8bfe9aeb) (ReplayFast.packedGroup 6 0x51c2107c10105ba0e140c1820f07121934a5885bf234e24342de8685271e4af42718b5e841f0e0c1fe8176840b09d418d8059040a074449788b912ca057c8d382a3081e529a0e4c4d7226902e69fe834f0d965184290402b83920cb401581c9017203ec061820f014a4dec0a68941036a4b1c11e907b203a3ff47ed822184c20fa2107c02b039202e475d87fd1d9d00ae0e480b901f60544767802b1d8a149c20486d0805702e40e480fb02a23b3c24e8d0d094a17c49588489140a09f46b88b650d4a0bec0158579082a1a146ad84e3099e3a4c8dc814f02ca29446fe41c981860724189820f04410c4e0e480b90442401c18983e31fdd0fa620c86290ec90f8e80289c11ff10c4e06183131282401c7f7865f1f250c4e7f7900501f6122c029818720c64b249b280c31c8a3efc031939d04621da43a881e5029e1fc2110c0b91d61072605c80fb02a23ac205cc0b9065a07220f7c5a11295072605c81c9044207ba115c705083218a464042218186083ea948d5c82734ac409c834f1812088405e90ad045507be0e480b9041e4e7c0f78e991d823b5c2968195093214ba0f7c0fb018635740b2804d0c7a280c622856d0b5a07bc1b5825306261574953818d281507be0f78cfb2452197a1b5c165009a18f45018c4508de15b42d684af090a0ce41a484ff254e2554290431381f6030c6ae8165009a18f45018c4508de15b42d684af04a651941b5831b0aba008c038806f255208143f383c30ba20c4c628420f818603ec05c8537039212bc2b68d5d140618f42d681a708de311410783e30522121418083030ce219f468583e90e0e0e62242c165009a096c95386cb0d9251f21f1c04d0a6e040405484af2ae6060c829915706060884457420f940618f4622846f01f6030c6ae84af0a6e15b40d394c328ca008c038820e86d7094ca0886a0841f094c02684af055e0a34446946927f222ba0e4c0fb02a202e41b582bb016e07249cf820f1dae3a640ca880e841f280c31e8c4508de11b42b685ad01f6509425783e308ae121440787af032606542c1858b0c96083c74643e3a73e16b4a1284af1d2a065472d8829106641cc3d18b6903860a4c0a786530ca21c442df8a3507c5072605c8a030c7a3114236939f0ada16b41b582bb016e12bc0d39051104a160c3d781c91dad1ebe01e84570f5e4efa0e4c0fb0ada16b415d80b70c7a12bc501846d034e31148288825019654ec9cf813d88ae3aca097c4e927ce1c1418f40cb8d4a27e205cc0fb017204f43df91ef0be2122425280a5082a030c0a681b526f602049638cd1083211d42e385f109121294052841508ea14949bd803d00c618a40658ffd0392115ca74812f18d22ecc3a68649032a022c61a82c51f4107268118faf13121bdc51f40cba6f618a42f88489094a029420a85250102030c24e81a1273a032c5d9876b0f3620e40e48553010a1c2c5d191cd19451efe09e80b9094a17c49588081018641ec07882bb016e51340c78b150f7e203c76a47bf962a030c0da808120f603c4050849d273a1d9c3b4876b10061e843df818d165a115c9f48ec68f7f122420f827d16ca0bec2db8a9d13da48520c7d07b091212942f892b10152105429c853b08ea29ec3a585bf05d21efa09ec18f0172020407d80c30f9e054420c86290e0a218c7fe813d036a21c47da8195155e2eda438c6f912a62edc1348b44827b122c96c80530302486c83187f1027a059c28b85130a724acc23a853b136e171c2df8685240a469c18f955690c718a40d0939d0ed61e840e347f180a6040490d813d22fa4acc1ce84748f9f03ec02980810186061c3f881510916418c9b2887f19a21f3c8088ac5101e408c32f8fae8fe303ec0c380530102030c0d0939d0ed61e840a8848b20c64d9443f8cd10f9e1fc4407940520491fc60d0880f1fe2197c7ca47cf814a014c4ec818702020e1409e853908ea171c2df91db0d0a1fc48be46ab906e256c0b8418f8f9e02e404080c3031e03c43558edb1d7e106450a46ab81724e743b7849d0102030c3e7818f01e2028438286ab083218a4a9a881b08ae2ae455a84ed0bfe447476b418f831e3ad2407c457093200f44bd88911f921da42c1822d100635d42ee418f8186063c0da939d0ed620e43b3895b034212740c68b310a4e42c43918552831f12949ce876b10721da4401876f0342127415d80b7014228b4293881b0aa61794385818f0c991f3e07d80b90f9e2c544078edb1d2e344c68a88630ece2da4a4a82931daa2464498911d25b21ed443a850d09f6008400a934d1319218e4ad8e5a901f1f3c58a80b9273a1dbc24e80a1101e179440dc41f21fd203e9ce876b1072127425295350a4e13b42a9911d0e16364c75947cf9d6a03ec05c80c305ba4e743b588390ed2200c0d0849d094a149c2a9870b0c9a16dc54e85c51d650b760c1921b08fe414c6e081bb277a0d340a4890d12a226320c7c5b7153a3aca05cc0b9031e1294a488e49014a03ec9bd8151047b17c424484a5082a149431486d0829b4dec02988db050a05320c7c0b91bf212948c080fb02ca030c0c7823d083218a416e81b5162a063459542dd894a17c424491810c52106440d841508ea14940b2804d2562040429d86d11a263ff437b854510621fac3c5825f07560c2409584e922560b746ad478b9ae244345b246d18342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f6a09cc1db1f3904be03784a509120cb42f880c301f600ac05580b92562083c097841508ea149483c80f102ca010c09c875f015904e68598777009a12242f88b650c42160c2e991350aba2752097c48920f203c40b284a50be2439412387e70ba635c4631862107965612091c0690932030c07d84a5065a12242f892b1041e059402690730ffe41fc1498ca30ca216dc2df844b09da047c45b855d082a1b8429e8a4f0cde16448dc9106823f17542e9851f0c42138c46240b980de1224252832d0be200ac07d80c3283e1dd40c780b9023e2504242840f09324a9208fc04323be1d648398811023e27b46bd897d1ff9047e839804300d253a48cd8bac817312242f884a525620cb4502827d1ae22d9453d82fb09c6174c2e883d90272147c3c3880c812309ac1388fcc80df01bc31e8a03188a11b42b688f7094a00ac05580fb018602e41838301068219c408f81b30ac6048c6ae804d02ca466421381250a0e02440c6947d02c61322091c2bb1591047e18180c307da4f7c0c9811f1b1628344f494bf1bc1047e15d9505179202dc95284991b9902e6037863d140631142b685ad01f65094061812f01723574026816506d6167412986a10b564a9c34288ef0e22556a05cc0c301f601bc097863d14063114237846d0ada23dc2d69425094a00ac0558139017203fc27f864b0ac2148428d8193028e1c4436384d70d0a1bfc2ce85bf0ca20e3c17182df05ca17742c1857d0246047c86f83d3098a27a489a902e8273057c0b391a7054643e205cc63d14063114237856d0b5a12940d990512ab6209438880b928ae08a2097c63d14063114237846d0ada23dc2d684a50202069c0978d5d009a05941b594c304b604e418c841928bd04be252856d140611b40d381010c7a311423788f70b5a54148288825019602e42f085c70b7e469c03f822915121c4434d805903ea556c0ba812481731b2c2e8816c80df09d4097802b015603ec037830106060ccc19e86710cfa362c2098707141a0e2405c818d072e3ff46af837d1b7d02e60618341067a06ec1818307094a02ac0bf847f291e02c432980f10eb20a4c8cc907320fe135c691406f84ea04bc252802b0156030c03781b5031a02e4078907914de29d42378941047a073205cc02b015609d4037818d018606d409784190172300c0d081458c522caa05cc275005601bc09790dd01621d6483980c3017225049048d7c817318ac102406f84ea04bc252802b015603ec061810100de02e40788485291e41e424c846f095e4374058875920e641fc9048293032652bc32940b981f600ac097827500de02e480f90411ffe318481e40b984ea04bc01590dd01f6059403780a9094a030c6be80b901621d641c385f7028a21fc16e40b9805604bc07d827500de35f40b28101094a16741298fbb170e0b743ac841c80df129405580c300de3ffc8ef87590ebe1e8485980b901e241e41f1846f29d205c473740b98172059483980a9094a0f8c83f8387052617dc0a282eb05b902e60b28101094a16741298fbb170e0b741f1406f815601bc148804321ba02bc3af87a10ec21fac08083fd04e64b6423694bf01710ff602190dd015e1d7c3d087610fd6217c08085e508fe446405c41458bee0594026866f09d21b1c9ff851f03aa0512139d0dd020202a425283fd082a1494139877b1fd90ff623684b70172197454f4387894a4ac43ff9073093201a483f82930ca216dc2df844b05ba13b4274884c80df010c86e80af0ebe1e843b087eb020202ac061806f01e2523c3828419142202e61d48fec80df167408084a502ca094ca328fbb170e01c4037852f25b202e423783fd070d14be2ce8253170e04040b28fbb1ab62b9486e80a9094a02ac25b8705083210544c6828d09c62d7c28585e10c8a30ba265c263116509d6097802b01f6030c13a83ed099613266b084c88997030c1f684a5015618ac6d2820501e241e4237823c87db060c90d427581f600ac09783ed094a030c13a894109931324415903c899335f490487670eb61076055824f01610fb625280ab01860fb4078907904ea11bc0da823d039a300c0d08a82847b010c8ef87590ebe42cc20e94e904790fb6252862b018609d410291df0eb241cc60181a1110a48247d84205840a52fc45383ec840b01a424c8043232e4dcc0e4d4bf1f41058e055831b04a627c42ae858303922592097c4a5005603ec15d8163283e121424c8383040a00ac24c84af0156030c382812f036a06344a08b31166618244f444afa082231c732412f81f604040158499025e361c207894f0ebe42cc3d087610fd6231c7fe80250751103e71c8041099504be01582bb09320e0c07d859d049a04bcaa28b8705ba1d6405843839792231c6e94205894a03ec06182750056058c07d941f090a20ac0618941005603eca0f84850156103c1c184d70409121681d89cd1cc1103e24c92090ece1d6c92992a51c7108161268b8704090e0e1c1913320750e0e061894100d248243b3875b209e47947314163857600ac05580fb016e058c1c143e3919e411a1c1c0c30106477c3ac90730706115c2ba43838992477a189c5e51af50b763ff907302021264034920920fe064c14994830e36194c327898d0b6e138c8818b5e839b477c3ac907305ba073473742dda73a115c823427585ba4ac4107423d9aee) (ReplayFast.packedGroup 6 0x405214acfb9065a238a009c313052e0a54216802b05c636ac47c875d0eb21ffc839841f007e028413582e5093201a48bb932b09ba44d492885850b120dac00980f906ba112c2798821106a17ac295878486bb0a546d580a110860d7442887850a5620d21b5c6b70f610d762f485eb0b710c6622d8430862723e43ac907320fe0b96216802b201e0b8e47c875920e654b4443803f039e36646ca89e52019073e24481579406402a089c42f08b6043c089880902ae4d6a009c77f0026043c0e781570ef10b7e217869902210b7629381a10c7228ba083c4e1020d0b560978ff6855f54f47fe42a7825e404a151c65b141109d60978e4c84e704bc7394247a3be1d743bf803f09ba461c56d8112847b49d444342178cb64132107c52702cd0816a63891114b507d62928acb1b1d073632c82d50e4a2f420e4c3b705fa06220c7c23104c64cf431782d082cf12740d09455273904be097958d0055057e29686f328e24b9c414800320e25312097c02b025e057c2738167031e072410288f903ea1d643af84d720e641c43d0937d25e2083c0e642059ede30747a841f5932a4a6a0e4c1c9297e065410b8f6e831f059c097815f015600ac061818f03e906ce0aa840d1341063e054802b09ce121c25290cd26fa169426b84e109ca063c7c38deb1bce2634366929a831f00ac273818f11f202c41358f6e831f00ac9be84d72b2d059e097815f0056129424e913309ae4df4510803526e602b43ac875f27021e8466b92ae82bf00ac9ea812f0156139c06181b3036a06240af8167031e081482787590ebe41cc83887a1216608f41078f50847b065484391eb1661083e03180c32102118c2d28acc840b38943738e30831f121c21d80170409059e0b3904f0ebe42cc0c785830de6396c86c8271272e3e3a0c7c18f25e106ce01584a50576124c054815f0366081410790108453562c2a4420f8be24ac43eb4205890e129415d849308764bc401a84d709c21394056875f2166150c29284150be237ac4c641b38056057c0b3904f0ebe42cc0c78a2125e201742c18a612b25063e26b91f882cf4f54724415f80561294899816709ae1d6451080350159051697885110bc504be097802b09ce121c252815f028a4b7482e8d3d09ae13842c181b3039a2ab4102818b031e083c7c390ef1f69083e5ff8155184a3d42102c56904be443c5568057018606d42068205041e3d447c3819523220fa2107c05721de05547da939923221bdc7fe4205a49247e20e6ce251ca638c420681950f1e449a0d9c02b1a7a1294102418f814a17c4143847d16c9051601584e7025e057c06181b5162a06240c781451d2e3afc74388bb224d063e0618c5e828b00ac252937d09ae05120afc0c3036a00ac25293d523de2c540c48b3102be3a5c743896f1c01057e24e8527031e06cc368815f273a23ac3b58e7910721caca13415f9bea37dc3958530825f00ac273815f039a083c114802b09ce08f496e84e509c241748a580a9090e12946f38deb025d08f6015905d0b064b7426b85fd00561bcc8fc88311066217c3d18e49047a3ff420c86290e0a072c4a9815504d23dba11ec1850ad2097c88f8ff2845300ac06181f4841f00ac0af84e7039a47bc75a41cd805612940e691ef040b4b7426b81a1226e4794414883327021e8ca0292ae839b00ac06181cd03eb03c494841cd815200ac24384a50fc6063c0d985f122d24ac429c853b0b5e0e9c9c692f08367380c4758e88831f059c0bac8292a79059e8398811062628ba0afc15f1a7a3ad20afc02b26fa135c9ea84a51a7a051629381a123ca150c034882910664e043d194051d7904be4c6950f082903ee0c292c880df028424e9533103500ae037939f005604bc0a280ab018603ec078907b02be410424e84ae82bf00ac0a280fb2ad200ac0a280fb00de04bc06180ab01e2057c255952082bf393c83d94bf1cc903ee0a2806f01f6057c6e9813882bf00ac0378145025e0aec07d849d070604e20a3d0b106ba1a4c26f414580de04bc0158145018602ac4d9414580de03ec15d80b7027312ac9db88750b8a44744658021002a113415388c91262263496c87b50d8e14342ec86ad025504de8ef875f216647e4a38842f08be1494aa192a523b23ff2097d1fd00dd048e7d1951d2051047e72889cd204502e624c80690b1d01be01580fb018601bc19680b9067a0cfc33e838919460abc15d941f016e374c24e8382817301bc2449079065a17c401580ab01f6030c05c80f1009a05940918419023e04bc0da818d026e250481788c3080a2caa09bc0ab031a01348ef875f216627b42a1854509ae1bac09381290c4204dc2ae412f8be2129495884890152040420a853b0a7211d43a584830c422d8c87a411f8912106407d9079018600ac05580f102ca0cb408f812f036a06344a08144825f12242f884a5065a00ac07d80a9070e10543ac853b265e1e2a08fc0690932059402684890be2129495880ab025e06348ef875920e61ffc83f8293194619442db85bf089613b408f88b70aba10548be81270dc24862097c5f1065a0e1ca8d412380de122483c80c3005602ac05c80f10be21294958832d01f61f4c107812f1282048c461903b1fb23e9c24e84ca824700ac24480c301f6129419685f12562083c3e99079015603c409181390eb21e6c058826319ae)) (q (ReplayFast.packedGroup 6 0x3e407a80132b1a399a009c12f01ea23e43ac90730026211c030907108c615b407c802500ce00fc24f826d232a20fc71740f581f200940978067007e03d41368e63042702b4086875881eb0094009812f00ce03d207cc0f9004a004c0978067094223e43ac8213110609149c08e70848b084c47c8763083e206447c875d0fee1dfc3ac80250026019c250843f27024b4467682a2842704bc47c875f21661d648389073083e03e4012801300ce128401f84fd0ada211c03084630426127c8ca92a10326179ca8c8e3284270424739946f23f103e600980670156030c07c81c181e24eca07cc0f911f21d7c8598067065a0094a2284dd1322370c13e8e5c81f304bc07c826d00ce004c1968025094200fc1228e6281f3019c009832d004a04bc07ac4a1007e09147384025804a12245018013004a030c05580671aca04bc0aa84a127664ed4078825911f21d7c07c87a12086072c07a899081f3127c0128013018602ac03393b301e235940aa8063007e1d643ae875f20e61d443d088e7010e072c149822d08060bbc07ac27d08123ff2012cd65004a40440aa88f90ebe1e840098a0308da0cbc0c981c2804b0b74097815500c600fc47c875d0ea2021c116877f250e1d64839875f21661e843b0885f0026128416f84fd0ada211c03d807d05ca00940c992a5018a070422f846105260f84109840305ce11b4243856108020bbc12f80f50d9625dc38c40f5a22e16dc116877f007e498c2f184d70b06043c89a8613001e03d46ed86ef084603e2173c56d02610096012832e85cb004c24f92a50326280c236832e85bf0b74097815500c600fc6b288f90eba1d44043877f250e1d64839915d002610fc172849f04da239c99592fd0536401415d822d021202ac26e91872aba160c16f83550bc60e4437c958917521c14287851519610b960978d6511f21d7c859876110be1bcca3891f908ca135c26e904314424bc402e85832966184a16ec8f90ebe42cc16e82e5297e3594097803f205609b46928b8c85cb030c055806711990b76097815500c600fc6b288f90eba1d44043875f0f421d64839801305ba11b4172832f03264a9406281c1093e0b0c81642e5a052442c82642dd818602ac03380f11aca23e43af87a102aa4974a2c9028854700fc26e82e5230d04169db817f020a0084183922080cf04bc033420b99ce54b45058f8e80cf004c8ff820b042213b404084a1087e027416e88f90eba1d7c3bf87f72166480c96884dd0aee461c22d880b05e20a8c033920b0b0e16346f482e680cf23e43ac90730ec221943e4820b0026128454b8fcf1b06019a151d1870b06004c250821109da480c04e91ff04164ed428585e3045a0a8c7e1865b21750bc67f48def0b0e1634173c24728890276077809d18fd0b7600991ff0446084427684a124064012123c5290a561f72105c01323fa27740a78247279601cc8ff820a858310942fd420b802623e43af87a104164694815420b99ae5082104c209064a082a123c62b0026084427684a104da47fc901824720090a8e009821109da12849018ff2848f004c47c875920e61d843e482c10532427c00382dd081a0a8c32d8ffd05ae0a0c116824685bb23e4009849f0ec22194160931f0b6e0a645c2901085834f2c7f9426d890e004c25093b70156030c27a93d7058203bc15d84932b1a04c412c826d09da13ec282850b149a2884335801716b225fc16e92031cde260c71d42dd82aa0b9c4d0426d8026030c05593d70582563424381310942096415d849301de13d421693b7093e10fc2278015003e018451091bf12fe109426b85130a2209b40aa91a317561b040cd8459100e435427b8b1716361c8458c426d97ca09b471d42c1844603c204ec2110a1a027212cd389270600549ca41cf918205a60428bf282c3096404e82f105ee05840b4851707e20b045d7411fa942020a07cc03f2aba043c2a3835501f21a545294013839e0dac01f8013015a1d64805810d902241cc24f82dc802700fc034836b093e004c243811f021202ac9b983830bfa16cc4d381911ffa28f4086830b02aa0df4724438380264e5c1b5803f00d2127c9b9901113063f0a1bec0ef064229c21b5c1cf06d604bc01f806909324dcc809436b839e004c097836a839f5634009c013039e0d760159008839f00fc0e780690932004c36a811f2a0a004c72281cf002601a46c0815500d2126401f84a30ada280c23688f9254a1d643ae819320e61ffc3a8856320fe021c276822d089616dc31985e10a1e2c7208fc013023e400c08f835d002601a401f80ad0eb241cc84f8fee823f563408f806906ba127c01f80ad26e61d64839909f1fe5047e1ae803f2b1a02b41be8759023e41cc885952d1cd10df69be84d72b1a44cc805435d825e004c1ae903f090e280c1b5d04918aa311c62b435d807e02b43ac907320fe04bc00980c3128a00fc24c806926e6563480943138af644e20e7d0030027073c1898fd700260d7447c875f216613748fc8e4a86bb23e43ac907320fe0a4c3af87a1063303bc12c8d44802723e40e780130ebe42cc26e91f91fe90c4e0e78d6c85cb0c642c285890a5214ac8af41cfaa26004c0e7832d230e160c7eb8ff305c639220e7d513039d0b8e0778259013a0fac63f429781de4972009c8f90ebe1e8466b801305c610b40159013065a) (ReplayFast.packedGroup 6 0x4c714802b066a21040af8e34805713f48c1802a80e700040098e2909ce399c8ef875920e6010c033856d0946465c90495271c6900aea4391a728a10006000812f002601cc7b440258a6e414c048400180560094a828025002600040398f7b23be1d643af90730f42027418c923d1f0101cea0f80248003084c000849f00e306848cd8031a68e03e2015c02501de04bc02890cd269e2bf2014d1f701f10096012842d0056004c0148073006209147b4801302b6098c7a9403180e6004c03880311eb901c60398025085a00ac0098f8523fe12841088f8909da480a018c0730052004c7a9807300e2004c9a0875920e600c41968bf8806301cc8ff931f0b6e00c2039c02900e20094039832d01ea048c8ef875920e648240d08ff2824f06848154123885a00ac93a9209110e068480940f5885a00ac0558fc1112e4ae43ac907301ea04dc82440f58156225c95c875920e63fc490081a1201501ce038848902ca00a4055807308a646f498f819f0422476c27d88b1276a170443585d50a0a46640628289031a2e0409440c5818a45d434286fb0c41031618e86b0805300a45cd80708063004c5898f64805300c40278071004a10b401582530b4e178c2ee80830d961b1c1418209005200b42bf87ba8107169c129804f136255349d191410be6224a018c0710912020c01280c5006203d413392b902b61d64839952d02ad03d611e8ffa806310b401587b725721d64839842d0056403c8bb80312412404c07a8f9a818b020c012842d005603147fb40f583260242062c0250086127c7f8919700d23e448ca819303423fcc048c4a30ada2232041ca2700e3020c0b280f5024e01c4062809113ba3e440ed8ff08123020c07a8071018a09c4093802500863e348cb8ce723fe0242062d0dd02ca4fc40ce4071824e03d40388083004a010c091821323be40a43ac91ff0a6e41cc8129209018a064c0e68ea08247049c01280431f46048c8cb89f2824f03d4038808302ca0094055826b141a282c7cc93f121c103d60388083004a03d414c92b90ec21d643e49073213e0184871822d0cb60b4a07acff500e2179c24f808302ca009420f80a125721d843ac885f20e61e1407a91ff13ba049c105858b21264942093c8ad263d03d6038802525721d8442f80f5010601c401292b90eb241cc24f85e70142107c3c28525018a1d8442f87ff02ca010c0938069232e45dc83f8fa102c6128c2b692a11f1a13b42c5860f0895049ea648f9e818b2f3c8294071804a01c4062842d0056312a062c025085a00ac7fb4071804a10b40158127028e01c482694bf205501c6012842d0056020c038812725721d6483981eb204e3f94a32806103ea3ecc0ca80c483eb020c0938071004a10b401581eb1fca5194030902725721d6483981cd0326031650080c483d70094216802b00e23f1c01292b90eb241cc90481930086465c041842d00563e6c0e6c1650ada128c9f8888c828f4ae43ac9073085a00ac8bb8137a44628048134127804a01c4216802b0106059410884ed094247fc4ee92031fd101c601280710b1610b4015901480e3020c0b2804d004a10b40158071257230643d487610eb2135c62987ad000a0c2409581011f7252fc7d24071845a020c0eb8165009a0094216802b257230643b0875909ae1eb42ae8127025607ac62980712366060c7cd4071a1c601c48de830c81070094216802b00263da40128083263e16dc10884ed23fe12840098ce5093e010c0098299026e084c5534137a5da4a245c24083804a004c7ae8043002604dc0418043002601a49a58f66826f10b4015803e81073e0c6a38d4b13c90096009808309ce3d7404190cd0b06139c012801321123d9c8a8808380263d847f7813721c60184012909f0ece1db423c87c910ca020c0a3832d200d051e14c849f04d6073495140838106401209bc137200e12240418a03200904de116802504863fba012c12f004a4022041c12f0102004c04181a1026e139c810913304260434000879b10524c6c8d18147038d020e0fa808305bd07d60fa952d0ece1d6c058875b2682139c3dc84e702ca06847df93f1047e3e4a0fac4e706b9067e8de85d3263d04de0098f6b010754049be406780ce020a07ad1711fd9019e07a89cd01ea067c27382e504da3e5c033808d01ea04dc0cf41bf8306414c6e0938f03760d2449f406780ce0bbc808419f81ea2734151419b80263d9a033c2dd0026019c2738f5d00ce139c2d98013134e4e0c33284d7137a3d92033c06701070bbc16e8ff280cf0bbc041827d05e203d401b8067093e004c7b292a5032607d4829408385ce05cc07a803700c6019c24f8ffd23be4a943b087590eba1d7c0cf819b102a41cc3a890b311ce0a6c041808702b206fc6cf920d1b861bdc1b187350c6a1ce2041c0f505ce3ff48ef875f0f42030c0418409010a072a178c26d1f2e0bbe07a8067093e231a173c0f505cb273480242dd81ea273416e42df80263d8216ec0f500ce442c3b3875b23be0a8c27390048547004c7b2426d81ea019c136875920e6266a136d04f01e909160098f5c81f3149c94540f59c9203d4021821300cd03d607a806700263894710801301f2386c02e9501144103e6020821281eb139c722406784ea27341534025825e009201fc0131ed1009600984e71ed1004e012812f00ce))) (q (q (ReplayFast.packedGroup 6 0x6e410584a30ada280c236802b128e41445cf830d0b060cdc10781930ac613e4a92912124ed083e24f823d041208444bd420b894615b4501846d0056251c27e892b007e498c2b081ad0e322e7c33d91208373128c2b68a0308da00ac10480c30246082c0fa84fd037224aa105c1230ada08f4104810d0002082c749865708ae3262105c00b041107d6000800b1d29048e2b680131406251c11e8001021a0aec5a1812f1da63a6c45281951d16203c01f8ed8805713fc17c864a8027004c2508209025e0004061802b1c0a37ec2f382990cb2048c700856d108e13f407880610976354c9924123800204346fe841f041204bc70285e7093e028429384670f4a20e443281f4805704340008eb100c6082400080a1024607ac24f85e7022a082c104812303d604546c585e7093e107c031801309420004061856d09fa00ac73f92a109ba20a48fc407b86720d1403d83a080fb01f42e484c68247004c104812f00023ae42db911700c60004050849f0bce048c105cebf10361dbc57193208247179c2db84c700fa005425092ab222e1adc9db843f0002442c32c89ab0ece149429685270a5214ac4ad84790fea344c74b8d1113b63ff40918e8709ba435c2c485850fba214c2dd93370c161522009c209025e000410580130b6e083c7028dff1bf6127c2f38659053218fc433876f110d083e10580130b6e0824097820f00023b6408a8ebc841f082c00985b70932115c54e8801100a1dbc107821320fd083e104812f00020284761820f0c363afa109c29903d5082e000918f041204340978ed31d76179c84f876708f255d488c4013847a00048c78209007a082c3a687f30426160c2ee822d0026115c0454013825e000476c8ebd0cae004a105c12f20e6082c22b841f025e000411f8eb8842700f4000814704263af211fd0730412000405085e7221647441078ebe8417000476c910b1d79004e2f387c10532082c009872905ad08f60008df8842704bc000803d028e3b6488582118902385a107c0c30ada03c455e420ba2161db440a941a841301c40008eb683eb149c250849f0e1a25742db909d0a9d043603880011d6e04340f5c001025e3ae2086d58d0219076e41488571c2e46bc938410d833a04340ba41cd8e1a059a0d3c52d23ce396a038c12f065a01c40cec0011d69066e0008ebd1d2a103414c931082f3196c9f9407182f201c40cd80011d59066e293854b093e0004a9681a10ed620e4570855282f3000475c4163941e051a038c001025e01c40bc8e0502c63b4c20f848901420cb476e849d0a4e06849ce87670ed61e849f48ecb04fa48520bcc071000204bc0b18ed309120a5c0778edd0a4e0b8c9e28ad482c701c4000812f09ce56347458edd11d638149e48afc80e3000403893c9065a2b846fc820f1d6901c60008eb300e203bc6fc8163065a3ad20b1c001093e149c475939d02ce39f43b484e710063ac40378637153901c60008eb300d2127c8f880711d69057e293841f0bce058a07ac41f241e03d2005c1790016127c0af81798a5a179c24f8b0b1032001c3cc94c482c7479c942415f8022448a0adc9810581055e2cc9140828f115c21941379742370a091c101030635fc34640f584de51e2033c4a9276e521a009c06305324c92000c01300020cb40334013818602ac000806700262332015c56d09464edc01580f1097500fe015846d1405009695e86cb173d004e07a803f0246179c000801329fa38b2009c00100ce00fc24f958d004a004c05681370eb2211c52a856a804b010c722401380d200fc0008067093e004c8ca8193004a387209bc0011c8d048e01f849f0002019c0098cf119de389c2738e650086048c0c981470a6e46540348136828f00040098e2709ce399402180670ada128c6778cf11c6612e48cb846d026f00ac73541238002048c71980010026389c2738e650086019c2b684a30972465c236832f1cd5048e00080131c4e009403340f58002019c09b80f5006e00fc24f80c3028e2afc09180ad254a1d640c99073133615b47d892f31405051e09b84e701ea401a09bc19b01eb00fc2f380370002019c251856d01ea139c09180ad0eb204dca7e8f92826f00fc2f38063093e000403380c3083e532455f92a109fa3e52091c00100ce15b4251803f093e54940c992a481eb0004033856d007e179c24f8013018653f49528f4b032654647b18abf2b1a3d8201fc12f007d02468278073a1f6501201fc0c30156000401f80f10c7a019a01fc1230122004c00080672b1a00fc15d80f50946267c501846d005640fc8ef875f21661d64839832d209602342b6807302be51c48fc8fb31392117c21781a7254a239caa1905103260a4c0bc9036824702440008067094600fcac682bb01ea267c501846d00560cb4825856d02be3ecc0d69522805715b425184fd065e306c01540f5816e3762048c00100ce563400080670ada01cc01b91970932018c25180130186024455f8f7f1f5a14dc8ca81932a45024607a94bf0002019c2b68073006e465c2518fa5204214dc22b809081eb0004033801301ea139c1968f8a81eb000403380f5065a411207ac00100ce15b40398037232e115c24c80630002019c25191df0eb246549778537052901ce000806700e60cb41394091a9c6477a039c001012201cc73640918002019c2b68cf519e6) (ReplayFast.packedGroup 6 0xf541fd8a8e824b023c2b6812700d60004097848b014a030c029818720c605747c8807124720404ab983af0abe0ee41da89030a1e04920aec127001e002c7fa4127865a023a086c155021d03d63c991f8811f3fcc018c0310002023c0758527001e1c340b38e408063003c24f81a10061023e0d0800f093e00c40d0800f093e000424580f51eba43240478fec81eb00040d08527001e127c07c883712b651c49f78ff522963fba047c6ab01f101a62f386f901e9003e09780691fee0004097800f07023932007c19b001d01ae554822a801f0004007816301da049a007c069025e0004475902b001e09dc7f4400f91d601a4097902b000201ac01c806302aa021c3a787910e9a41cc2318fb71bc63ff43d3808f02121bd4185800f022207a426b84dd0b0610f4086412780d204bc000815d024e058c0a889871f11058e0b18069025e3dcc0dc84e7204105760b18069025e000424590c91ee6076c13d90bf0219049e7bb81511fd901ae097800102ba05447b4815d000203b4093815100d6122c097827724ba04349c58cff1bc61c1496e84e5065223ac7f4904d1ffa1bcc98c415d824e01ac034812f0002122c05290211b76362c2738f7311d60554877902b1f4a128c2b68a5d0a6e05740338b8f0ace13f40c98225204d05f60769516824f04bc0ce8e4d019b0004097838080d708b4034812f1b5600040be81dd1b72395c075899d2a52026c9949027024e40ac0a78f7327de20a4416883320e601ac3d180cd12be07120eec17d025e00040a881dd070238a20eec00101da122c92e800104ee03b40be812f09160e0425e8e3f1ce2149c45085830b1611c4139417d825e00040be819b0372076c47590c114ee41220edc00102a204bc53b880f1f0906e6034812f000240ac475939d00de3dcc3b587a103724fa47f641b9a6f613bc816419b8336067603482d48337128c16d800082fb06540d0819300d204bc000817d2182066c8248a77024d066e245925d01da3e942b5902682fb06540c98069025e00042458163094605f48d68f7282fb054491c8fa482c70684034812f00023e240a8812682bb015c21d831325b901a6034809d054d01a60348063081504360978f7f11d6410a04eccdb000101c62518a5d0a6e1814033856080d304bc0008275133a54a480780690816404a033c5350dbe1052009cde319fd000e32d840718710006001801300e204bc00080a100ce04347698ed11d9e127c38685270342154c41b883b02fa2194766887b013a3aea091c1db102203e2033c01323fe000c038812f000254140338edf1da23b0476b93970532103432d8b1080cf04bc0008eb9002654148ff856d0946000c00080c30bce563473b8ecd1d76195c14c888713a64c943b585250e161e844708566800707ac09180670002058c75a8013033a0134038812f0002030c001815d03360acc5718b41261a50520cdc003002605940ce804d00e24b3c2ae89fb02490576009816500e2008c447815c8007066c001415d851615b40098071025e0004061815c8337004c129856d00e204bc00080c3051605761598ae302b9000e0618013094615b40ce80b923fe066c8718061004605942ae804d093e01c4097800105662b8c83f87670fea06e414583c90b2227c426b8583086a000c8918e8e83734c2c0aed41517f502e60b293fd009a04040ae80b907da060c561419d8ada004c0b28071025e00043828419033a05740dc830106060e6c68541b9894615b405c816527fa47fc026825b254e0cdc569419d883218a4038812f0002030c0c68d79046a559415b829916ad058e033819d093e048c20f801300e2000405091ff02c6345c7608ed71d120a6444384dd0ece1db44ad87f50f92219486b865b081a41bc16b85490a86077437885290c85058e0008e7d02c606b686b87fb10be385a0b1c4dd002647fc09180010b1606b474f81631d4906b62c2858b0b12179c2b681ad0026094c26e849f0246107c0408071025e000405080c31a0e3414ab29233048e0acc571829d046e2f2a0d6c01323fe13740008eb302c7272c443412380ce004c038800101de0b8ca0f85830c7a3b6c5d38e86817306b4a924067802601c409780010a4e019c05c85270a9610b4171941f0b062bbc4508ec915123a2438b86570de6333a05cc2e3283e2b52033c12f00023ae40d0849d00e200040338ec1006300c4a9640678342149c24e841f0142179c015c7d9106e03e2009c02b00260672015c1eb047a149c0e64013802608f4000810d05762d0c1048071094615b4501846d00561b2c3638163024606e405c81f509fa24ac60d806683730824086800100163a4a0b1c02b0d8e1b2c009856d1406251c23684a3047a000408682bb16860824038812f1082058c0dc80b90cae1bcc6608c9f13f213ac74284dd196506e632b86f3198228944fc850f1d06055458e40b9893e128c050803d08ae4bbc3a687f3255a051c218822d0b0617742db8a9d017220040c9817d2ab614fc9338c9c82c73b4c76c845721821bcc74589f9193900ae009856d1406251c23684a3047a000408682bb168601c4097802b0372082c1088b9f041e160c7698ed9007a115c0b14211894615b4501846d005618f41a18335035a0c34aad82ed05d209341fd93df143a05ac291884504a20f4a107c12f021a004c00082bb1686)) (q (ReplayFast.packedGroup 6 0x1bcc32e882317160f1c6604325a7de03ea18ec26b00d105b6237846902d90c66243824283c72bc45c18085167504469729136810f1cfca55400786160114130823102aa001c08881e30e1200243a98086800f05543d587ad0e121d5437a800703c90c4e8f98199131d00060008ab68613000446e42f98002226a17bc0011a690bce0008d3685e3000469642ef800234ca176c0011c310b9e0008f4085cb000479d42df80023caa16ec0011c1d0b560008d2a85a7000477842c18002347215bc0011ddd0ace0008ee0854f000477342a380023ba214ec0011a3d0a6e0008f428533000479a429780023bea14ac0011df909ee0008ef684f30004782427580023be2139c0011c1109b60008efe84ab0004690424b80023bd2123c0011e0109160008f188487000478d423f80023bb211ec0011a5d08de0008d308457000478442258002384210bc0011e19084e0008f0684230004785420f8002382a105c0011dc508260008f0283eb000473a41eb80023baa0f4c0011de507760008f4683b7000479641cd80023c8a0e2c0011e6106e60008f2e835b000479e41a18002384a0cec0011e49066e0008f1c832b0004772416f80023cfa0b3c0011e51058e0008f1e82c3000470a415f80023ce20aec0011e89055e0008f26826b000479b412f80023d22093c0011c0d04960008e0c8247000478a411580023c4a086c0011e1d03ee0008f1081d3000469440cd80023352064c0011a71031e0008d2681873224637842f18ed0286386849b0a61027601c810c811f2c943908b2280e300042f394370f0a107c79b406f80023c82034c0011e2d018e13e8160803703bc6a690850496013c13c80231526006c8b6405581ce1302007c40d001d00c624384bc8057129c070848b097d003e32e8c7c80174beca4784710062338a001c4a1276d000605080010916003c24f800301da054413b800b005601547ad91ed271647c413f8e1b1eaa3d649ce841f0a4e0cc202ac02b00160004001827702a203b4007849f00aa4e2c67f951725ba378c7f384d71f7a068437b80f923ee152202ac02b00160004001827701da003c24f848b01420154475925d1fb643049cd8fe080ab09dc02a80631c7247b47ee406384ee018c8f68fc480c709dc2458e3b1c7a149c13f913c80ab09dc076952923e238f2015c001000603b4245925d001e179c0058001000609dc0a8849f091602840158f590342048c7aa841f00de474402a882925ea3ef2015c00f0bce002c000800304ee0544076802b00c633fc85f8de304be123c7de406391d6002c000800304ee003c24f80a100aa3ef4a00815f1c7226747ec405580160004001827702a252b46f18b988057000400182771f86002e000800f0916015402b92dd0876135c2c180f50002000c07680552a2e00ac005901080ab0154015800b0002000c0a880ed025e122c1c08a7724ba39bc8238f872182410202ac00b0002000c076800f025e122c061838114ee497402a86570de6278456e8de30e090156000800301da122c92e802b00160544007858b035a176c7128d851f0100ae0078527039a0684000800f093e122c015812300aa002c001800101da00ac0a88cff1bc61c1413b86af0576124c0d0800f1ffe0c2c7258da90e1a1bdc0748c5908022ec202ac00300020544015800b00aa018c713405580020684007849f0916048a015c1a10a4e002c000800302a2003c24f80a100aa00ac7b08001000652b40058151001e127c0508f6700d23d7a015c5271c4e38842f3841f0055018e066800280ab0684293800b001e127c07c883712b64fbca3890068017000400180ed09164e6c7998019165e09fc8f8800f025e030c25e948f08e2055c671800b0a4e068401881b514660f1c179905900aa059c5438631150901562938003000247b40a8800f1c5a05bc70e403181da378c88686dd02fe4e3c9a882f305ee086c9b8400b8006000407691f123da39240018001091603b425e84710b4609fc67181571e6600648f8800f093e018c00587670ee20324063829303260bcc6d08d9d1f2e518ca41400b8006000424580ed097a11c42c1939b1e6600d48f8938b02a21fd4802814721ae3e02001c071001e030c000812f0532002c02a808f22161db43e4832d00620acc001937b0cb630fc206809d117e0b5c042943915fd027632d8c3880073ff420c800280ab4c54964825f268a103402a408f8062002c1968e4880ab0acc430400b80e200c40078001013a01543e5800b1ffa023c7cb80fb1c91023e038800f22161da440187510eda20543e4876708f204546a18659053200c42068e1728360b5c2b8868b04661b1443b887d0e8a435441e85bb0b2a274c93c85cd0a5204d42794055813a003c0388299006204bc0008217081a4c447da808f1cde442c3b6876b0f921e84a6782d704be08c47f3805520c60604a2c81551f0d023e0078071053200c40009315133a097c837904680e304940938001011e54a4007849f00e214b40ca800b116a39548408f7080e33e44047856d024e01ac00095290946003c24f812f0916029452e853700e2061427e92af02c6159c0c980c70ed61e840cd932702b9066e5ac842514bd0576097808f00020294245856d00e2049c035818502c6057448141638abe19520aec001011e122c097856d024e01ac0c2812504aa) (q (ReplayFast.packedGroup 6 0x41416089c704a903ee22882d5016e0aec64940ed88ae055a074c4950936409a05ac3ff017502969b0838f07f2037202bc3ff01b5011e0478b2680172fcc5f7872117e1001e1068001892202940058001008e17c425292b1082a149402b80fb082e14ec29c80b5000e08940748ffd037207bc8fd88a108ae160c16d8c95038902d602384a5092202942f8841501f614e429d80572562049c8958b650c42167c83d80b52435001e02391ef0016011c2528491014a17c420a80fb0a7214ec20b805700020424076800704560b741848167033a05549f784dd0645001e202800b008e17c424880fb082e0004003820f042e0c940aa89a8800f090c130800b0616101402384a5092202942f8841501f614e429d84172562000426e8007019a05843a5851c81f70cb402b8001001604240a6813523122cbc2c1916f02b6083c12580fb045608440aa864682b706d4084815b06162ca40c58ae913bd062e4d2862916c1056e0da8fed044a0a5c7fe823102aa06641d68993059a2cc20a6c057001604240c54135814a124402380570be2555425285f10501049e248928280af049c02b800b008e0a1c6b885830be2129424880a5082a14944504127808e0a1c5b286fd1ae2129424880a50be210549588417253a356c2bc82fa80af015cac680470be20294248805709e20a1c5b286fb1ae2129495882d50e95015e093800b00ae011c143922a824f011c1438d710b062d9437585f1094a124405284150a4a0004005889d0b4a068202bc2950626057a022c4dd27de20b43a8877f0089000600087e50399002e02b800b024e0adc9bd81511ffa059c20287e502c204d40af88e920f64b1c0b780fb0832115c13089d6826b049c00584e7056d049e2488a0281ef07ac0a8819c81db12942f892b1218a07ba02bc00b00020cb40ee400b8002002c02b81ad09ce07a202bc00b0a96015c9bd8151029a06d4273819d0372250483d92c70442085a02bc00b229607aa005c001039a002c3f28124801700f42f88491014a129420a85270a96002c143937b249a115c472823e8017065400580ed0a96124405280470be212940a68415258e239412280690a9606d402b81990442084a02bc24b04da05c44179098808f00040e6400b800241ec0e6400180ae011c0008151165e062c0768f33003209fc315800a80af000407691f0808f00040768f33006a45248f6815104fe12446f18047024e07ac159852d273608fc22b924d08ee12f2023c00101da47b48a48de30922011c0d080f704e5011e00080ed2292378c0238295014247c40af4047808e1e048fd91f1048d011e22b92fb09421e0c136400182b601a402b8047032a0554196800110661e8ca2c405780ae01a446d937b034e09ec202832d02c606d40cc8134834f4dec122417d814a029c0fa415b80ae4c5409240f789ba03dc8ea8a0302c1028e273824280af015c075848b01464ce4a4884a302c6128c0da8069050e091442a8405026b106432d8bb481470a14109805701d60a14143832100ae03ac14384190c522aac122830b0329015e0348047050e122c31580a5024a0914202805708ae066c19684a102c610644bf8178810f196c6484057850e091420284190093196c6344047a296090a009c0470026099409a823127ea160c2c5905d04850116022823102aa484c04e401380d205440ca80490916015c0098de3010e280c0af408781420a5202bc0870bce012407681b902fa3ff42938056810f011c137830b054252aa024c151008e021c2c58049024e287c4df82251bc609ca024c0470146056c6f180470b1601240a885e705461be4137885b08ae29dc11f415b82b6011c2fc8ba482b7054402382b30147055426e860c808f021c1028047065e028c0ad82170456092c0a887830415056e13b804700d1028e02380a304ee01a2051c087008e0cbc1028217045605446f18fbd04161be453b810d08ae4a3a023c0470146091432c82bb0916179c2fe862b014a1be420282691226058c2518a5d02b610644a940a3808e0914a63885d0b2e09ea023c2050916021c1c8838104264d9402380a303d60a540aa852d0de6044e2068a30814719642f3841f1b120acc05186f31cb610340d3865f1062126c24b8193102a0adc11f87370ada13f42b240478bce06841398127083e011c05189bf01ee137472d81a70b1227dc41684970efe044a1c0c48b292e084a009c0ed02a2004a197c2dd04ee083a102d3970425015e37990bf04be015c67492dd0b06135c1974135824a021e1cd848b01d6021c09a90c9032904d604383812a524c5412f92c90bce04d40c082b7054e0a8c32c8912826b04d420f83812a524c5412f899d040a059c0b78ffd048e125c3f642058702267424d8527070e08140ab8275014650021c3c135083e179c14b81878146069a09ac08707024b244ce81eb030e06041d74087870254a4964931504be26742f380870936149c1c38135033a10843ca8205074d0e1e26e8386810f057c26e8086870318ac1c043af826a06e414a819d0842125ca2143a7852a06140dc439ba5ba135c1c3d31504be021a1c1d4f501250df60c392c886d7126c29386f30e1a153c41b895b08f25274938435d8d4e2d620fcc5f116ca07e43104355995218b43f94331830604a2008c26527e90036008800d28750cbe52185408653) (ReplayFast.packedGroup 6 0x4e0c2d2848924aa12f428880f10bc6176417486bf189108f60378125865a058a064c1cd00260004037408d8a4e25f201ac12501920964058875f2166095411e80351c924bd47214035847a0324046827704fe09640588759013e098401a81ef27ce060c14588d904de0a04a1d8e4c85030324046827704fe09640588759013e09849f3826f010e08f40f780350516060c5a785ff27224c24723427f9c5a00d4725808d1c82095472482770192096413086f30cba18549e785830efa391213dc2c705862f0a13bc0351c963874064825904aa43f43af90b32a7a392202dc48700b610e2139c42f13e909be12a8e4884db0cec1a5825d170d098606484d704c109a632e93ec84c3096412a89bd1c91096604680350f9a392a12ac1ef1bf2023411e87cd047a023412a94bf05b9095611e808d1406121c72281bb04aa1bcc05793cf0ec21d7c716885f216651c48fc846509ba184c70f842f0ada4c1c31d4255a97e08f2125c17f00424f4211ec0351c95080e19b836d0619023609280e7094e338466f81ef1bf20234154932d01b6391c0c982032b0e097c0dd80af0eb2204483c84c108de15b43298e490e162162046c1ef1bf2023471b8041006a392c1388e4d024a02bc3b0958710be2e94722408d9c9a049407381ef1bf200d47259397098239142b694b7011908ae2fa820e82d71bdc133816a844b06ac3de8889143900d60928cf70069088624d80f8815302a452e4211883206345b9416b8b6215120b0c425215500d601a93b5041a4ecc250843f091239040f7802b065a096407880a7180e4b3498485c10a16143427d850512fe05847008e050cb61c346548ccd19722c9c22d94d106c50586722841f0912027c0b08043015a17942fa87590ebe39243a591d121664fbc0b88f69018a390a01ac035019307bc6fc4035841a0cb472081ef019205ac97d80f1014e027c196802b006a391420f91df0eb205842f285f11c924e448e88e6c82c312240b084150dd618842d185990422356c716416b894a129c25a82ed02d6196c20694328423262c7244161a3be1d7c85990b1130a0584292820f814e129c20a403580564e249c186e9006a135c9608797015908361a6833b068e0d2c33b86bb170e2b5c2d3825c83df056c09241dd863254520dec01300dd06ee02189d0834f1ad41a741a1807a115c66e844914ae10c421982152a05062e34e86fe82d7058438682ec826b121c20a84f12a71049e25380a7229612349c185a509ca1f5444c41058be2129c053848d0b4a188497884e108f90176246843b091a17c43108d71120e33dc8a5801900ba0a246b88c5b077249640bb80d11945033624484f12481032624494d90982000407840c78916129c0d582fd0fde0e2c06d40b788d61bf41ce82fa80af1c640d880568167129c0539507096e25fa043c0b1216a42c203fca1723bd00ae0078a03001e563431e807f0ce2122433e86ff005603246c5407f89123692015c2bb01ce02dc16a400f810e0aec01584a50ce20cfc19e83330d060d04180800f019a031c0be81f50916524483c807f13b2106c93d80530166103416084eb02d64afa063c00f018e0b5401584a5013e0bbc066823d092a10842938087057619f419f833d23be1d643c285e5071223d2063c0ab0056003c1778527010e0aec2739291058203c4623929a801f041407280e10d060d0401593090a06029c252808705761a0433e8671067a0ccc33b83070712106c00780c7024e344c68c8d0f19a6328c14f840d01a214f466281351a1a115c6328bb30a9a31ba09ac5f109ce48ac1a992c0824f1294053800f018e0ccc15d833d083619f419e8389026a379c14f8525024d04d62938da5024f029c18283070be2328c5b580cf006600d497386eb0c4217441f740c78ce217f45ac80c8801f0ccc15d833d083619f41c480e106061294183846d08de122425b84870ca6031c068817f001e379c68c898b1ad1041601580870cfa19c483d86ff1b4a032619982bb067a106c50340c79bae52fc68640878056129433e833d0926362c05b82d501ce0aa483c838928d500ae043802b0926362c05b805505a900ae043833d0cfa1c7c06384a7005649540648da50cb252fc689870d1985032668d94bf1be1021e19e867d0e3e0ccc08282ef01921c3404382d509260aec206841b02f10416082833d0cfa1c7c09a8126829b027c8ef8763103504d609a80b71b2104d619f833d06660d0418082bb081a106c0bc8dd90a4e04d40a684dd1ab24664679803d02b6346c4c589a112fa35bc0a783311b91056e25380e1252505366ec840d0cfa19c463b8c7118ea1c8c37f8985000e346a09acdd90cfa1a0c28883ef0dd64aec4c288171a35049e082833d0cfa1c7c340833f1ba637b405b81bd0cb610340938c710a0a14449668c7912da173c6ef84411915049e0828dd3037a02dc6f6865b081a049c19e867d0e3e135c8cc8ceb156a31a40708457085e344c6ef8c8513424b3460380850a16174c4b941279ba619c434184eb1a9e13746384105894e0cf433e871f066619dc243899709ce124c25e8cfd01c2106c0828d4f19d606cc6894105892610340bc8d1b19e6356407dc1551341021e05b81bd081a021a066c2ef067a0ccc1a083030942114443a911d0b8a47f416a8015019a02dc07d85050a1a06ec23a85ef081a))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc0dc87d30105001600081f5001e139c01a8005006e004c196907b01e202b43af90b30072006c8588abf02bd00e6002801320f600040fa8035006e00ac07880ad0eba1fdc25285f1256200e4244800f09ce1bac37b8b650c4209f42c181c5028e06e2009c00103ea00d401b80130de600fc6ae80712236059a038c00100260106a5f81f4807f1bcc00284a5000207d401a8037001e139c01f810d0ada4b9c293815e807f1bcc002800103ea00d4015800f157e006c2b685ad007e066a00dc00103ea00d401b80050056003c09c911b02dd004e0028035000207d400784e700560b940098abf02720b9a009c035000207d4827875f0f42003c27382e501e2357416f801f291e0574a0294730326414c1044001800201bc00780130056006c0028151008200d4245936500e201a40cd9115042501c6051800e8027336c00784e7021201c403d801301ed01c6007815108320004382815d1ffe406437b8d79030201c41044013801e054420c80010e0a00ac379801300f6076c69e8629006a01040768c6c80f71974379800f02a210640008705081a323a038c1b503322eda031c00f09ce042a00fc2df0e0a28347ff82ff0dee101c0ae856d0832320200dc37d001d005e0d6898b04f1003e00d8017001e007c031950505bd018e196800e803f0654007856d065a280c0ee846f0151006e0ca801b03ea005c00f937d09ae40e200fc01b03ea005c00794bf003e54140ce401f803607d46ab81948037005ca94800e802f003c0028035032a15b41968cdb273e35740ee81f5157e137447c959705cd003e00b8243001e07d411b8162801f003c00d801f056e05bc69e90c10069007e0ca819b1a7a00d422b91fa801f018c00d91ef03ea11ec25293b7002e003c8fe88750b8a01ec01c88cb145a06ec00f844d066a23244a4818902da17dc4c690790d8e4e942ec80ad049a0ba49aa81610ebe0d941d290b3055e3ffa031c01b190e006c007899d0083122c23d84a5276e171488e8cd125b211343f3850b115500e68fe84a5000217c497d944d0381006e0b18017001e01040648039035a006c0fa800100260b9200dc005035a126c293809f00360b942f394710cae0d84414827100e24f2c10b401b800a0bc407793c90036130410b897900c606e201cc0050a4e00e445040c98082058c00b800f03d607a406481f50002004c16940c9800a07a414e80ef0192006c9e4820b098225e403182a28193047c169404182c6005c02080c903d607a4169849b0026179c0a681f4819303240d6819d05ca004c08581f48193544c0fa81bd039901060b18017032a090c000951303e900e62c182e2802f058c00b8039000a088c14d804103ea000400982e6808308fc002937d09ae4ec201cc017007200d49be84d7008208fc9d8811480834df426b899d03ea0484091403988a2005c11f8155007207d400092dd23de0b9c26b8bff02ad00e601c8527090e4ec497384d70de610dc2d282e6802f010400b84d7001e032409181f523de01a2091c12327aa4ec41534123806a044601b81108193135c06481218a4e52fc94d82d3137a16cc131820a8193138427284d702fa07d482e8115006a03240ca41159a7a07d2064c58300020324252848705e626344e184152a1e0822064c9fd0409010600b8041019207d2020c4d702424e5c21081150082044208ac09f02460454a1d89e68243121c9c280510009005e007937d000a06549be8487086e4b74510801703ea00d42d2809f092a108425284870a4e413c18987590ebe1e1485985e5082a4ac4a879471041103ae4cc91308153103415d80a910661d8c3d191df28b207d40aa81ef09164b2498a80eb268a41e455a865b0cba04ba054c4dd081a5114a2393ef23f21494104815d05ee0bcc25180a9091607d447c91870ebe160c3d09459038e053c0aa8193006a15b406a864b0ac613e4090812f07f6196c34883f51045048638a825b02421a442ee86c7218d08dea898194831f0fbc3a180ba821752fc17240f985862f8a002c18f039a001401a80c903ea00dc11b80ad0ec21d7c42f90b31c2e47e418e84d70b06042c07c92f1042d08de0e680050cae1bcc2f38035019255f40fa418f839a0014064898303e9043618c84b881f34e5c1214005847a149c2a5806f006a03240fa8037039a12240078255000a12f407880f9159600dca8f841f0936149c04f87850bca25f4313827d048903e624d85270a960bc4056870d12fa1d643af92e70372204485986eb04fa03e42a791370c46189c4a084ed09ae168c5af9174800b0324037823d0a4e152c007825503ea00d4250800504862afc0cd4005806a073406481f500de08f4293854b001e095425084770912126c01b809f000a450431385830b4e043417c86fb0e2e05cc386818f02ae051c22b8354831f196c56f84b5198505ce0ce8263042d043600291410b06128401b894f0eba1fdc0868242800b149c12c84a104be253c3af90b3000a1ddc4ac40058ebe42cc3ae87f70ec21eb43e487630eb2149c2c185a7000a1512086c1470335001612f849b006e027c3498243083e05cc0a3881b09b208ec11b810d02ae17b43338231031e33243a4925f0009096623b8489006e096431386eb0a8220cc3b1904e84b3097c970425583ea00d42d2938309ae09544ac91410dd6097c158854084ab) (ReplayFast.packedGroup 6 0x12e202ac00125e2121c25384b90a22178c00280010036121c25392f109ca12e45ac8a030166144497c90cd12120fba028cb3516920214573403180360a2a012c00125e2121c0128b7b0a225362012cb7525e24be482e90cd0002006c3458b6d09ce121c01a842d004a2d84932887d107a202c22c843f00622baca7a85090a262dc48f192d908820e0c5bb8b390b9e077c2b785948063006c000926510f2213c1ac868b02aa1a3c45181e107222d1c0938290804b2db40188251004900c608e836900b621a4978402780020144036848701ca4df494685130129009657580851671007e391808e80370004ac38001003e009c06f801b01ce03b425380e3006a009401b80cb097a13042378517015a03043ac95071022015401890110172412c22b9044817300040718035003602e422b900c8173126ca148faa806300040718035004a00dc056875f0f421d8442f80e7017200c432b8a6715be0214548824d0192298455a87250c2100c601290430062412205cc00101c600d401280370e01015600080e3006a009401b80e7094e12f4056875f0f421d743a884c101be11bc0609507122e006c07682bb15922b0456380b9054a015403a80d703261cac0e340b98002039c253802501c600d485e80b900c249ca065c0010036039c07680df094e245c25e846f01820c34260950701c600d40128037015a1d7c3d088ff0193000407384a708060b8499981c68183000425382a90192032a013c001094e039c97d834d068e19d43348b870182009a06fc00101ce18f2063c6c3172e55bc5ca40258002037c01280c709123ada063ccfd0001009600080e7018e00946f940ed800228dc96640cb81de000205cc00101ce129c00d80b8818f000407384a70036152c063807910e622f40a492cc818f000401280e7094e006c06580ed097a031c23780ef8552194a076c0012b0e0094071803501da115c75840ed8002561c0128eb1004a1254076800101c600d401e842101de051c85785830002039c74e818719b2552a077c5970ff103b6012801b1d1d032e000854b01920aa49b140c98002039c253801b071a32ea063ce951db206642f3849b20d205d205cccbb05ea036c03a95508133026400040b194460002054c3392375029e293958e814753b40004083800214dc0d583fb04960ad203dc6f32b1d01c64b58071195e1c9c65540718e461cb4656406f9b360002031c9251269010692781c28063000407195630069009e000802b094e039c48b89a31209006e00084a701ce4a4c00d402581be000200dc00100c600c401584a701ce00fc00f8027122e010400d8455259a21cc930932d069e1414286850b26c6561c828802500de01c4208824906f20c5ca3e40718de61c14520406f820201a406588b90de60a3c55186890cae24e2034c3150661006e0008069067600c401584a701ce00fc013891701c600d4ac384bd20a21b2c23780550bc60aa4329801b0b06036c1b795770de6147c26b8549105a20cc3fb876303f6413c7584069800200ac25380e7007e007c0138917069e1afc33486750d76561c5c380c10bb1018e00080e7094e06ac17e856d0f7a036c37182a929c100c600080e7094e4a4c000802b094e039c00f8027122e00c48fa92cd098224fc4399261265a142c0c993630002038c01a80631d6e149c00080e3006a00dc47f897d08223ffa031cedb209e1d7c52288fe8063000407380310056129c01f801f004e245c0718035008215b403182a905d6036c1a79051097a20944f781930d96095c23785830ca64f4c7ff870b2aee147c26b80691db6410401b813680d3149c2a18829105a20443fb855303f6125481e40638002039c018802b094e245c02a833b0cd219d435d8b8701822b5a02ac34f20a22b4a020c055000100c600084a7006100fe0008075034a035a01cc00508de11fc2bd817f0dca17ea016c001091214ec1154029893600a485840278002039c25382a50352036a00fccf70001006e00082a905e9005e00080e1018d004e60289671d6d003e8fa8000800b029c000c0130de601bc00784e70002107c1214001824a00040fa80130dd6006c311825f12b202c43ac84890c4217c423f85e5065a1bdc0078005283e027c273802b23a2009c0ed8017037e0a6200dc32d0912004c375800f000a00040fa85a700362d94313819f0bca007c20f91df0eb2058c013c00103ea027c9c891d10535007e0078005283e00040fa809f09ce057c0b980b12afe400a00dc583065a004c37b800103ea003c273825f003e057c7fe8c1909ae006a00fc25f0b4e0cb40078005283e0004293801f09ae006c144401f80024b7c0fa401b801e00140b2804d0b2200b42ae85d30bae4c7c013851e8027006c009800f000a507c00081f5007200fc251856d00c602e400f804100d5018e00d8013000207d403182090a5a2612031c005000207d40098043001e507c0208c4104e901060008040807f003c002941f000207d40ae94bf02cd00e600081f50026010c88d401b802600040fa8a1300360cb48589087048d006e009832d000207d40078101003600e48ef87610ebe1fac3d090b3216215147fe852504ce0ea201cc00f000a507c034401b802600040fa800f000a0594026940309ae2862009c00f000a507c00081f509ce0674031832d02be149c043816b04be)) (q (ReplayFast.packedGroup 6 0x4343af90b30eb22044244803d01020274564832d023e023485882050dd60e540fd805b042e02ec0c786cb0baa069c5b5819304420482081c47f22ca45d2074d04f0ebe42cc37687590ffe019422b8171139e2a74222857112c5007607080b3007a03a4102801d041214944be401d816600f4070832d013a4954102808d08ae0204106801c811b023408f40e9822a027492a80e10166115c074810f029e145c2e685e30e9e160c1c940e98166115c040820d013a495419680e1003b000400e80e926a61772074c6c7013a495428585110166115c040820d065a12240708ac90b6e1744081825f25721d643ff8447264603a40b3401d813a2b242f0830d0bc601c41a483370686089c2e185a3003a04be6ad8098821f027492a832d091202cc1048475021e4d4c2f1410f8a22174462d9247284635c2070c0df01dd005e91b936301b500360598017001a115c097400d802e02cc26e803d013a04440aa913701c220a441680df09164bec3bf907902e6043c0068120802f02cc26e81cb023e0cb40b981e5002e0384acb904e83cb072c08f80b319b606040709153230a477a0e5d0c1016504be8fd80b3801204ba013c09d25f500961eb83d5063600c200dc191031a01643c64019823a003c0ae4009804e00d400c801b04620024131803b004a160c4da84e70b4a3d9a01dc8fd216e09a2004c019004e00d400d82310076139c06580250b4a4e5c2c1840d00223a240aa81cb0f3a1e7c3d3875103ca002411d81e68037139c00c80cb272e009c01a801b04ee10340598e7b02aa149c3798a3084ef032c9cb84870166280c75340b3803252fc00dc4e70032032c01285a5272e009c01a8ea903663d6a009c01b00250016002891a800302cc0004275800a1b9202bc0570001083600d820c84e3006c94a8000816b001405a41a7834e0002108c01b0421083e1078000814b02940004225844a0002066c00501990586002816081d3006c0744067800a019a137c00516b101ae00d806a83930724000426d8036248a130c005064d097600d89ba84b71a8c0004259800a25fa12bc01b11310956239800084a3501c000424f8f660002126c01b10dd092e45e8000849325840004247803618a2122c0050aad02ee00280ba817b001405e42438572000211fc01b049d024e00d8092847b006c45f401d800a007211dc01b21c108de8da800084571e2400042238036423a0a1c0050285087600d88f2842f006c484421380365592105c005043904ee002813a84130a7c000420580363fb20fdc01b2a5507d6155800083df006c65b41eba9b200020f4d51100010786002842a83bf301c00041dda8a600020d7c1af0001076e9838000839b0d6c00041c7a59a00020e2d1cb0001070e00d84ee8383292c00041bf9bba00020dec8d5000106ee9e880008373001421441b5a51a00020d8d309000106b600d93448357001421240d981b200020d4d0bd000106960d48000833f006c816419da0be000206ec0dd0001066e00d8d40819f033c000407780ee000203ac0750001065625980008303006c7cf417d80363b020bac01b1ee105ce00d902482df006c814416d803636320b3c01b2055058e002841482bf00141ef415d80363dba0adc01b1a7d055e00d8f7282a3006c7d1414d80363e420a4c2ad0001051600d84188273006c20d413780360a3209ac01b051104be00d8fee824f006c7f9412580363fda091c01b1eb9048600d9026823f006c811411d80363db208ac01b1fe1043600d8db28217006c12e40e581ca0002036c06d0001041e00d8fce820b006c7e94033800a00ca06dc0db0001035e06b800081ef130c00040f583560002079c1b100010346068800081a7034c00040f180363afa077c01b1d59039e00d8ec281c7006c73f40e180363af206fc0e1000102862568000813b129c000407980f2000202dc01b0c0d006600d80011b16032c01285a5004e00d4243801900b63b046db902d013e00dc05693090eb240942738a031ee240a418993911f461794a87820e80b7006c06580250b4a4e5c870801b0b061bcc86c8eac8073006c7e995951d850066000801b000a18ac6c580250b4a009c01a8583090e129c00c8037015a1d843af885f10ca1e848598e171b6e00e426b805b08723dc400a80fb2102064c06e82932b1a40a4386849b014242c47d187312a1e1d043204039800a000400d80250b4a36dc0138035006e02b43af90b30eba1dfc6c584a70222152491a902915523e8c09a930703563dc404e80f30071006600d80cb004a16942c18ec11c2e21743d090b31cb63a4400c84d701e9006600d8001019600942d295651a12362c2d4859b004e00d4243805b087239fc00c90b121023afc08381930ada27143de40cb82b60002064ca651562021454640c180362e4a05cc00100ee086c261408f80360cdc480405d800a000448d80b501b50156002835c804b006c24392f109ca009402a84e125f2417427390cd21c20a2c0008005094e2d6401584b90a22017400d800104da17642df898d1ab6083a02ec189169e2d443968b5280ab000401284870876005483d8a0300ba0412012c0010036129c02a92f109c2139424392f90056433425c8a030166023c484826d024e44ec8b992c1079e000497884a7090e12e4288802511021cac3998b9c811f00042538487028a) (q (ReplayFast.packedGroup 6 0x534c391872b182101aea6a8932803b0074552806b15321cac54f406b813a014c027806a803b02740a6801d00b9053654f8489029a2a64399873115420ec4551414d813a03ec029806b86de298c5458a9b010a026a00ec09d00d600740da413f813a1224035801d2895049e19d83470271049622b8ed482472dbc76941059816081c1df814481db002480340eb8b82077a073c5cf02e616d42ee40bfa97651ca04fc05306e20f14534872114d5025e3968b1e811b08f4469955101b902061028179257e3dda029c22b0271013e11580e680971bcc293841f093654dc38685e71456527a022c333067a04e2021c1ab0315004e009825f0012122c06f8105049202fc02580530112010c132813f030a3efc7a980ed21823f02021c01301be097c082804b0112014c12480091f8a401c7b38cdb008a4042009c23b0026002411f841f0102010c01580971b52013c0468f671fae544c806800f20210236040823b0026002411f841f0086025c04f9015005636a402791df0eba1fdc3a887591022097c18d8123201a003c0e3901109da02342a88f98813f020411d8013001208fc20f8043012e00ac6d4804f23be1d743fb875104be03ac7b3831b013e048e021845714ae4c140a340eb9fae027e0d8900c812f00ac04f826b02da013c006800f038e049c0d881c3024a03ac0a6808d024623e4a1d875881033adc04b808103623aca040c009047e03bc11d8d011a06013c22b865d030e32642b68eb4809f027403680e5034e013c04080d6830f1bcc2938097001208fc01e81b11d66115c0c3860322cd061e004823f007a1bcc293841f002608ec24a84572182061c9758e7d22f63a3a04bc0ef001208fc20f954b1d72025c75a85270936076c0008ae10de612c4445895b08f21f6493882731c2d076e75a8eb90936149c077954b083e1bcc258888b12b611e43ec92711c2e10bc4f140979d72552c004823f083e004c11d800f1d66125c04b90c11cfa076c0c38e8e814b09d405241e7877e0fc493480dc83cb313448f8c8c83b312dc64c81e50912076425b83b112e107964248c6683b312dc07e41d186ce07dc04a40f9966e074407c8c6883a30b141638bd283972c3c0428bde8393292458e41a983521cc465a8cbc83532c240428bd6821b00fc06c834e817b0434a4181f5038202f408e41a383464fc40e891a683372bec57c82cf15e5025e02780e50336025a0d3c09d00da03940d441a18cb62de2085d56d0fd1020604b8b890069017e040805e812b02040854035812a00d204bc0970069026e04d80348337094c01a416582ca00d2025c04b00690136026803481cb039401a404f809e00d2036c06d006906068ac81a082e74eb41864171857e09ea05bc0b70411059e0e48190814302841d0401f8dd6007a0aec3710405056e2518a24820311bc12a407b820201ea035c06b04b10076251801c80af128c02b40d589460352041c0830cc5054e0ca884a82430654a58411f813a495208ec1950ca104560ca864c821f027425e409580da025204bc06d012d019e2518066821b0654958410781ea49b2082c0df20d503fe06f823a81f70fd4073c36d02710386827875f21661d64408800d038e003c276807910ea031407093c3024d03860cf953d02cd031604480df001a000c03c809d01662b2424480e110ea495407381c703be413c2e0875f2166003c27d80a30162142c0b3825901f605c40ab820501fe0312070c00d001e00340e3809d24aa18ac244808901be028c058850b04b2038410280ef001a027492a81c70a1602c405184fb03be1704244800301662b2407f80c5024603ee827875f2166055426e822901f503fe00681df0b821224001809d1592168c0b0917507de031c0d6896881c318ac04e82590112037c059803d072210240a283ef0356443487980c316de1c340c68191003603c4080824d209e25f43b0875f0a4a1fac3d083a8811b4f9c28493f0807302cc0cf81050b1600e2014c0290442084c8e088368113003403c887504e101ee01080ff04950036065800c80d7019c02b401d8aaa156c0dc80da801b03bc006806b01120574293801d013a4bec03d8174811301ac006811d00ca02cc22b815b007a413c9dd8fd10eb21d743af84d709b2136c3ff875121660224a2d814f021901ae035800d020e0074013406b803a027403592fb02e501ae827875f216617f4035401d801a038400e808d020e413c3af90b300d705cc0358e5b2a7a06040ed811e80d705cc10292f5023e15b4035410780ca02cc22b809f007a107c82787590eba1d7c19593bb1fa21ffc40887512166136426d945b0b9a0d7c0a98107092a4e448588443153a15cc30086cf245e085492281d90fbe1f84387873b284e1dca083c0b3209e1d743a885cd02a6053ca2d822d08ae3f442c193bb09b6136426b80650656043c0b7886d020e4b0c074831b0409043e0a7904f0ebe42cc3ac87ff021b019405984570ada146c27686ed19ba1cf2046c01d01c20034059811d02b6066c0ba845700ca413c43693bb1fa21d643ae875f09ae13643ff87512166016c2e6815d029e15b428d84ed28e2117c222401d8166038404f800d0912007408e8457209e3f443ac875f0b0642cc196815d272242c42f2914680b7413c3af90b30eb2027c4689390803b0074059822d01c2413c3ae875128b6) (ReplayFast.packedGroup 6 0x2c8458f872d163900be00e891d07e600bc136836f047a0514004808901ea1c6c1c48e5f103a148a044c1b70abe1482033c37104d9007600b801d0112036403384b70ba2026e015809d0ada144423a80bb02c6093c010809a80cf036400e80cd00ce005c0728be7006a103400b80df01ca00ac35d85d1023e03f40f58013010a11bc6068b0d023a00c410081f306ee04ec0e240d980ce033400e808901b2036c411805081b7005c25b820f0c8a177206cc01d019a0224033801701ca0274236847f0dc203640f0845d0176094428b800d081a01ca06cd3c10039027e127802f01b90226066806700c6145c00b80e50112027c3928ca902d22c9a066c01d00b2054c02c801d06e209b40f48021005611bc0664067803a00ac033837100b209b40a981e908de0084066c1eb0a22026e23f86bb0d8e142ca364067803a005c072805300ce03640064067803a014c01586bb0136491c10485f10ba2045423a806701990366098850b038d026e00e81b1003a014c04d840d013a280c07c80b500f500fe00b80e50eae103403280130cba00ac95c91592af245e401f88a913421d643ae8233045e0cac2c18697026613643ff87510fee415407491b703023ffc41386b90fc20f740cb8fc51ece07340d18f988137007402981eb002e039432e840d01be026c22b8ed71406145c4d081b3208e072c04281ef13162abc3308b388137002432e900680a7005c24484b703b2014432e81b101da005c072840d01be115c06d8ed680a3005c07280358362003200ec01701ca007424484b70026014402980d9013600d40ec80f7016600340e381df0a1e17440d440f7802e037c07280090cba196c8228edf081a036e01f89a1267e2f5a01ac489002e004c04d84b701be0394004809d11a60dc410e826d035a00d4aa981bd01ba003401080150cba196c09680d681b3005c00e84b717ce005c00e8489096e004c028805301ca32640428b1d0a1e071c0068823035a2e2a029cbc1183e005c07280df0172077c06c80531846067a06cc2cf0ba204145a540b9802e0394004800d0cba196c822904b08ae305204dc01701be039400484d70a0e071c006865d0cb6411482594b51dbd014600e84890026005c25b80df00622f0400b80df0062004c0728051001a00e40e3850f14b2014e32b80e102f9014600b80df0062004c072823101b2307a00ec01701ca027435d80b9068607ac0298511003a15b428b850b00a250c40e388d307e6003406e8021013605cc06d81ad03c62d74162872316b5036e00b80e5046200ac9258a5901b3197432d8fea8137026c5e38bc30e462f1204dc01701ca06b40f18b3f0e462cf200ec0b903d6014c00e8051802e039404e856d0a2e142c12c809a803b005c06f80e50012027446983f3028a06f406e800d004200542b6851700a226b400e81ad03c6197432d828301af3e2c82690452a263b7a028c145006a0efc02840b980b2027402e80b900c5032600b80df01ca0024064870d13423b4a064c9a11d9d02e604e805d002e0164072856d0a2e142c04dc1c7001a022404d809f0e4a073c654409f964a329c0428bf081371cc4167872b17ed022600b80e500e601ec4ba8723039501ee636872318dd01ce6348b0d010a2f6a02ec0bb00ce1c6202cc3710271015e0a694d318261cc4619405384be004c31186271b1e1a7c28b801300561aec8ba801701be039404e856d0a1614445af8103038e13540c4800d0042078c04682cb059a2ce2026d499040d00fe03991de804f17c412281150af235c200bc017004e004a01ac3bd0289005e0658016803b145c288812a802f013400b85170981005e01f809d009a076c00b863d00f6007408784c10912144401a8053025500d601f8035011200749af81af0172074200bc04d007e007431e86bb0056027403d805d002e122406c80db234e0e2409b8031070a259428884c0809b00fc00e802b013a013435e80570c7a01ec02e80170912036406d91a7026e00c418d92a9035a24b202bc09d02da15b402b813e809b0074026804f11fd014e02c8030809f0f140a2404d807e00d400e802b013a243c0f6822b028a023c093804f234e0134490403f82ce07d4004809d007e026c00b80db071219ec40e892d013a08f4029836f0a3e06c4281409b807e07d404e81ed00a6013c1b789210136243c0428a6b003e29b2026c085013e29b201fc1f5003a070c065809d0d76076c36580d702ca013428b83b7031200fc0d281dd0042523c0bf403f813a032c0c4803f00560d3c05c80c90135035e365809d03b61aec0b381f5003a070c065802b00ba005c24480d901b600c4086834f031201d40fd80f701ae07f40f88142835f06bc0da41fb87aa1c6c02641db86e2014a0b3c01d0196059c0ed41f5803a070c1e781db038600741e783c5013a05b453e40c98112103406441c38386009c38241c3813a070c0fa848b19b601720fac1c3003a02740c881db00ba122409b41db8ada29e20e1c1450196064402641b58c4a2a541678ab8835f189439887231575061e5ee89730e4e2f8209fc705091206d202bc3cb079e06bc01586bd027e1b5c02b86ff01b21c5435386a5069e00c409483731799061633486730dfd036e200814901b505b69ac88d701b505965598ad10e4a2b3a026ca8114e61c9453f403582ca013401a414d8e16)))) (q (q (ReplayFast.packedGroup 6 0x5c06f80e50012008c012800b00760334006840d003a175400280fd18d2026c03d40258032001401f800a8033008c000801701ca00ec006840d01be002400c802d1d62005c07280df0279008e00b80e50076281c00640198002005c072803b001a103406f8009019a012476f4001802e039401d800d001608b400c904f0eba1d44012945b201a008c002801701ca0274000800b00820fbc02e8343066a0e5404a4023804a00ec0028001001608b4011803fa48e17c408f85d3007e0452011c01701ca413c3ae875128b61d843e4800d0122064c00c840d0046005400b80e5001a06cc7c1840d1342053c0048a03208e004c4de898b09ae500c023402380460672012c01701ca002c012803b001a08b400c8009200e010600585d706ea1aec00b80e5209e1d843e4803b001a02440c9822d081a00ac04e80010c46097c14182d1012a0a4c0204025802e039401d800d001608b400c8005013a00041f7802500ba0d0c19a8095072a03b2012c01701ca00ec00683ef03660244005822d0032001406f80090002249c01f8f7d14061c6c82080250332060c023403f8412491c2aa85d308e900ee002809d001601e401a83ef036209640dd805c806b17540ef402d800a005c072809d0002002c00e83750bae188c9238283012a0d0c02e807b18d100766348c6d0e5a31aa00cc26b0075001600b80e5001612dc49385d503be00342eb848903b211bc23680df00120004116840d000a034c0668193006e02b43b087c90032196c0d98c7b003a411408e80238526004c168401d88ae10bc0f78a1b20a63ec200cc01701ca208c0064005802e039400584b7124e17540ef800d0652000600b800501be00040c684b700310006002801701be06340008019848e2dca000c56d0032004c00c8017005a001406f818d01ca027400e8001016a00d409b84d116820b1c5a7401d802e001406f818d00160fbc02b85110a2e07dc0948247000a005c06f818d04ba2df43918b7e8033005c016800501be063404e800b03f2000413083ef0bae144428b862303ee0e5c0948ffd048e0202002c017003a12dc00e8019000a00fa00cc023003a005c01680df003200fe1f786c7007d01061a18236807f0074011801707de14442858b5f001617542eb86bb005a037c015809d007e058c8ba81370026015a01fc47f03a6356a00cc02b013a1c6c00080bb016a01bc1278713066a11fc23a8021002a00642df80bd063e0642016c01701ca0274005802d017600be1a18335012900b600b80df00160fbc2eb813504ae030402b40238ada007600e801701be089200ec0630016005c06f892700561c6c35e83750baa07ac236846f003a07049bf401d8686086c08e871c80331c6c38b838902ee0084127400b802e0394005801d0032008c0168bf50e662fc2016c72f0e622fba011c01d17ba2f7c3968bda8033002c00e8927003a002c1f786bd002e001404e802b096e15b40c78001016a1c6c3898251001a08cc11782390bc617843228163005a00643a584cf099a10346468c7918ba30dc359814b07c9006600b801d00160fbc25b809d0ada00042f0864502c616fc2f180b5031e0014128800d049e0cd41a280df0056002401186ad128651f444f81ff0031008e006802d07de1c6c00b80df00460e4409b8398805b0b141678c3b0e5a30f2011c00d046210340f24019804626b4985811b1251002e016800b003215b4aad402d8016007c00e801707ea088c50184b7005a00bc01f808507b500fe00e8beb0e5a2fa2017c097164100b60e48c9880170064005808f003a005c469802c8017002c00e820916ca309c0d680c6801700bc201801f006a049c00e800b008218ac00494bf012226848208159026600fc0d89046807f52fc01b8013015e1d743fb87510eb21ffc22b80650302444c01f830f1949010600b80df00123b3c76d865d0de606c40928ca6801700bc009801f006a005c06f852700823adc00e865d0de601141fa800b003e05141c882311856332c1de89fe808b1bcc32e801f028a0e4411e808f024e255c02287c3111609a4a0d823113fd01164ad9470808300640178403003e26840a7811109ae00d40d98037017e52fc00481b1008e01046aa8d511efa01147c140479f6235ac6b38fab008b413c3ae87f7022200dc26c915900b6051a020c145002e414c034810a805f005c00c801f005e003446981bc805f50c400b80df0012051400e802f0cba196c82690451dbe262c06b8fb90306031a017c019003e0074a18800b002e023c0388085008e0dbcab6802d837a0c3200fc0e5002d006600b80d1034e00bc002826d06de0074020801915ee007c57a4019803a00bc0028041001609b41b783f3002e03440c9823d028a01140938071011206dc00c8ca3005a178c0ae874b09f6071a00cc01701be0364059800d08ae028c0d8815500d2055c00c81752942038a06cc01701be002432e865b01a6002405181b100d2035a069c091019b3b4422b8ed68113005c25b8a02808300bc002801d008202140384041800a09b41b7801701a2011c04482c5001a005c06f856d016609b41b783f3032608f40a281b7014601a402080e32a8203c2044cb0116061c845824005802e034c2ad84b7000900be00e802f04da0dbc0448085193a09b41b78089010a326c396826d06de02240428c988113) (ReplayFast.packedGroup 6 0x1dc1a48343033a34ec0db404b8232024c08b820a808f000400b893b025241dc049807701b9009600083c707ea088c094402192520f3c0098024802b1af40158005003e065400082090be2149404f80790042005403a8077001a011c1e783cd12d21334095814f009300043758112808f35fc021c6bd069e02541fa89288083469c0944039926e0002012c025007230340b88bfc80730b3c2ac402597862eec1638bbc803b01ac6098c310e6630b2008c127005606540008c9f0dfe09bc4c686d70016054c02c400b802e12dc6104005802e03940028001170e004437d86fd00160064006400b803a00e4021840d05b21f0c3ad904f000a002c00e80390082005c5c3801100021bec37e8043081a009416c87c30eb6012402380df1d69012600b80df0012413c769845700323b62021c039003a0014005801701be01040218049008e3ad2024c2631f86011e3868bf28087010400086eb0086005c06f8eb8807300740088001000a002c00b80df00821bac32d80391d72010e13180a71fd100e600b811f0cb6037c00480010dd6103401280391da6021c8214039800200e45de83c7166900e6000804f0c3a061c5ec8511085e2f52012cbd3078a2efa00ec00100221bf437d8005002e2e1c06f80410dd600640068231003a196c1658eab010e3fa200ec00500162e1c00880010df61bf400c800d0462010408f840d003a021401282bd00720f140478aed14b100e61c88001181a01cc1e5851703c90096006840d002e009461c8c9100e60344064850d176a115ca6e8c78804b005c047815d061a55b428b8afe803b005c0008c69078a057460b956d057a30fa008c0450012000476480050016005c5c380df00560274020804300221774a4080390d3a00740ec80470b9e41641a483370686026401289f9113d011e0009481038e143c012c0310026066c0428bbd178e1cac5e1401d811e019c02c80e707e206f2008c00500160104008800900023b240218039004a0274137869d00aa327c0a0801700120004764809d04de1a742ef86a900aa010c02280df005601e42e4802d003a071c03c85230a02028444f83f7006207540af83d0805b005c04e802c802300240008ec9008600e4012809d04de1a7402a8c9f002e2e1c015804702821464280807d046201e41a7957b07e6004201cc01701be02cc01c80e102fa012c0784025802e00240008ec9013a09bc34e85df00aa010c02280df066e173c0e384ed0a46053c1b78049016600e4070894d004a05f2024c40d2af608c44d08047802e037c0048ea31d523a9c0258eaa808702740008017096e010c2f1401980560062020c01701be01041968030808b28e4000404180020cb402083c7002615b45a54041865a003c2b6800d002600fe20680b9181900ee48f8c0e805b09b4008d56d01b9002e00086630dae002c33686ff091217cc0f0811e8017000415a83430cc606ec03c85cf000a0cb400480011d920ec42ef40058002001433182b503760d0c19a809500d90016005836706ea0ccc19d822d003e001400080110df61bf400c800d06760ccc00086fb0dfa006400f8391005a196c4b6803b08ae00f4206904f03ca42dc99e403d802e037c004840d065a05e4767403b802e037c01d840d065a05e476a403b8cb6413c1c887610f92103499e81e4805b005c06f801f00021bac0168ed92b1e0244292852703260354824402d802e037c004801f005a3b4c206845718d2331c637402d8012007c00086eb0052563c04885250a4e064c06a9042805301fca2d401981d64f940e3401180160dd4116800500320a4c014801701be007c016803b002e037c00494bf1da63aac2c580108077007c76f8feb081a413c13189ea805b005c06f800900021bac32d802d081a0b5c3e187c50f8e1d6c3a88813209e12c47548ed11db642640078ed6805b005c32d80010dd6103416b87c308f203fc3084029802e037c00f80b3001a00e40e384ed073e12dc070817d0cae280c4b6802586d603c200cc001000a005c005837501be02741b98367066e007c00c839f096e09bc33685cf038e06f427e8193004a00e4070802901e100960048001002e0e7c25b809d00aa0cdc00c826f0cda173c0de81c709fa02a419880df07221034012865d0cb6035a012cc4d18e23234586955906ad00760de81930121006600480011d921762005c01f0002005c04a834906960cfc1a18219043e086c04e80df00160064009801d096e008e0ef80b9183d007600480011d92007c04a8343067e02741a481ab03162b5a00cc09d00021bf400c861722ea2b5c08f832d0a22142c5af80988033122404e896902c619fc299812e801700c430f86190c3a1bec37e81630b02356c3428533013100161b6808f012a007a000c00b00020db40478145003e02541ca801d000a0004005836d080609b400f9317037a003411680cb00260b6404e80090f861f1406e875b08f21d44030802300322454045803d1da1008e00688fd2a96446200ec0050002002c1b6840304da007c98b81bd001a03ec1168ca30196004c16c80090f863284327875b08f217942ea80712232006682780cc800b0004047814500160db4136801f012a04e498b81bd001a03ec116865d0cb60e540658013013a0024002864f0baa174c06383c303cd00168258edf2af24112000c0190002)) (q (ReplayFast.packedGroup 5 0xf3c00681c7006a143c0f18b730e562e42002c0010006001435486ff0db61b6400983cd002e083c25b8b4a8017005c25b839e800b001400892690002003c00580150cc5002e0018013002e03940028011040e001c00c846f096e002c01a85d5001a045401f4019800e000c0098001013a06ac0c5801c801f000c009801701ca02740028011040e001c00081d70722006400f81ab0316003c006840d0076300200fc02b0002005c23684b700160404aa9815b06ea03cc12092bc8033000c009801701be00ac04e8005002249a400380450002061464f86d7076223140dd8719003212dc028840d1815006693481bb040e00640108373003e41dc2aa81b901b9008601c8242803f28ec00f83d1046a03d4830401f804a062429b81b88033081c9348219043651ec12d8025014a0f4200ac24f24b1004600180010d4a1bfc00986d70db21b6c00b820f096e002c2e881150045001e00180450002061464f8005002e0f1c1e083c5076602740158007002a0064352816108da12dc009817b2aa6308400885d7135a023200cd269040e4c5c06e401580020f141e08003000a1b5c07d804c800f00ac04e8001078a0f040018045030a327c002826d00ce0db400982070d4a058437f86d70015000e0008003078200141418007112a49a401640078b4e0012001c32d002e039400086fb0dfa000c00680050b4e0a0c9d185f3247e122401580090fa6001c375954713721aec28885170a1645cc40f8b5f09aa458c1168015006e4b9c293852d13da00a47d440158312002420681a10245000e0018018800b000400b8005001200ac06f8015004208242f886fb0dfa328c08a80cf0292009c1e583cf0b7e04548ed81212566007c34284cd09a600cc020805e804f005400280210be2045410492b30a4a122400086fd0df601440158d71004e174405b8969149e133c9fd8048804300540028051002e037c0008031002600841e38011169e2d5434e872716a100860098001030a327c0158195002e007434e826f131a12dc08a85d500a60b2200ac00500a20024000801500423b241d880398c921762010c00500a200e400ac0150d7a005c06f802b000a007c0ca80010042082404f807500ee011c92c8335008602dc0c440478be2047437e8209005616fc2e54021802a005c06f8009000a007c0008ec90762008407d802f24b2009449d84b703c219142ec4025877606fc0c4402180020ec40049480802b00140288001002a327c0158045118a1b5c37f86a9004a1a1c1d88109000a007c0ca8391002e008402383cf0306004c025804f012a0d442068c010e8e303a027c001193e00ac02288c50762) (q (ReplayFast.packedGroup 4 0x6ac381869d01ca091c0a28c6918d61c9c63780c524b24d6401780f8800f000c000832d0e090016001801701be091c002856d044a0842002c01701ca037c0018001013a1c1424481ab225643cc12386eb000a3ff42938a31029e055400d86d2800b005c06f80e50002000c38280c5013a12240d587030d3a44ac879910d048e05140048679000a196c00382591da651fc5b789b90162006a003c01701ca0004001870501be075c04e848903561c0c34e912b21e6443412381450dd608246b8852504be15145188831029e1fac00d83ab0d1e2dea002c0170002000c38281d7013a12240d587030d3a1a1c89590f3221a037c12381450bfa32146388c4d191a09746348359021210bc18887d10b25000e005800504be005c00180e5001a00dc057875f21661e8400083b9079e0f2c00383910dd6021c37690870a92003c206809128b22d845b383e706fe0d5a007c151020e05ba005c00504be005c00180e5001a00dc057875f21660004005818b079e001c37594bf28e243648fc80b308ca10bc1d1890a801b000400283cf0196001c00680ef081a19745bc400d8002000c00586ff0d4a1a9c0028009079e032c003817d29ca3b42005c00b081a001400b8007013a00040d584b7079e2dca005c005002e001c04e8001035612dc36b800b01ca) (ReplayFast.packedGroup 3 0x14055800100061c1400b809d01ca12240a281ab21e6001c06280090ec21fac0058ffd04ce4c4c1bd809102d6064c292820f27b223c2005c0090ebe42cc3ed80008013001400b904f01c9001600480050002000c04e8705091206ac886801701be04d46b840098006005c06f82470002002433180830ada0842004c003048e0514004800b18cd0026001801700021c1407280c50006000404e8705091206ac895910d002e037c1238145001200346428c71085e00f4769400d8002000c04e8705091206ac381869d2256443400b80df048e0514004865b1da6030c3938c728017000c00b856d000a000404e87050912)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34014 : (runProg 6 (evenMask 217) (s34014,get4 s34014 0) p34014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h14 h16 h21 h38 h46 h52 h64 h80 h85 h104 h108 h110 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u48 := (R u64 (R u46 (R u16 Z2451 16) 46) 64)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34014 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R (R Z7586 u21 21) u85 85),(R u1 Z3 1)⟩,⟨Z928,Z4604,Z928,Z928⟩,⟨(R u91 Z1598 91),Z5432,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2758,Z6726,Z2758,Z2758⟩⟩,⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z1138,(R (R Z4767 u8 8) u14 14),Z1138,Z1138⟩,⟨(R u101 Z1902 101),(R Z5736 u48 48),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2943 121),Z6906,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4182 u14 14),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4976,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2205 108),(R (R Z6050 u21 21) u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z3206 u128 128),Z7063,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z702,Z4426,Z702,Z702⟩,⟨(R Z1473 u21 21),(R (R (R Z5150 u14 14) u48 48) u100 100),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2537,Z6382,Z2537,Z2537⟩,⟨Z3417,Z7260,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3718,Z7650,(R u65 Z25 65)⟩,⟨(R u91 Z973 91),(R (R Z4658 u48 48) u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5491 u48 48),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2800 u120 120),Z6754,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4028 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1180,(R Z4810 u8 8),Z1180,Z1180⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5778 u100 100),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2975 121),Z6948,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z504,Z4264,Z504,Z504⟩,⟨Z1354,(R Z5040 u48 48),Z1354,Z1354⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6106,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u64 Z3265 64),(R (R Z7104 u21 21) u85 85),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u16 Z733 16),Z4462,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1513,Z5194,Z1513,Z1513⟩,⟨Z2574,(R (R Z6432 u21 21) u85 85),Z2574,Z2574⟩,⟨Z3472,Z7338,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,Z7760,(R u1 Z41 1)⟩,⟨(R u116 Z1019 116),(R Z4696 u120 120),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1773,(R Z5550 u100 100),Z1773,Z1773⟩,⟨Z2830,(R (R Z6806 u21 21) u85 85),Z2830,Z2830⟩⟩,⟨⟨Z298,(R Z4106 u120 120),Z298,Z298⟩,⟨Z1205,(R (R (R Z4864 u8 8) u100 100) u120 120),Z1205,Z1205⟩,⟨(R (R u104 (R Z2062 u100 100) 104) u120 120),(R (R Z5848 u48 48) u120 120),(R (R u104 (R Z2062 u100 100) 104) u120 120),(R (R u104 (R Z2062 u100 100) 104) u120 120)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6979,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4316,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1385 91),(R Z5088 u14 14),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R u46 (R Z2350 u38 38) 46) u48 48),Z6187,(R (R u46 (R Z2350 u38 38) 46) u48 48),(R (R u46 (R Z2350 u38 38) 46) u48 48)⟩,⟨Z3331,Z7142,Z3331,Z3331⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4524,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1539,(R Z5320 u48 48),Z1539,Z1539⟩,⟨(R u116 Z2623 116),Z6521,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3545,(R (R Z7492 u21 21) u85 85),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨Z1106,Z4732,Z1106,Z1106⟩,⟨(R u37 Z1880 37),(R Z5671 u100 100),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2916 57),Z6839,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4144 u14 14),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1232,(R Z4901 u8 8),Z1232,Z1232⟩,⟨(R u108 Z2145 108),(R (R Z5980 u21 21) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3143 121),Z7037,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4370,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1403 27),(R Z5116 u14 14),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2429,Z6254,Z2429,Z2429⟩,⟨Z3378,(R (R Z7217 u21 21) u85 85),Z3378,Z3378⟩⟩,⟨⟨Z901,(R Z4560 u100 100),Z901,Z901⟩,⟨(R u27 Z1558 27),Z5372,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),Z6590,(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩,⟨Z3579,Z7534,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3653,(R (R Z7595 u21 21) u85 85),(R u1 Z10 1)⟩,⟨Z932,Z4612,Z932,Z932⟩,⟨(R u64 (R u16 Z1622 16) 64),(R Z5454 u100 100),(R u64 (R u16 Z1622 16) 64),(R u64 (R u16 Z1622 16) 64)⟩,⟨Z2768,Z6732,Z2768,Z2768⟩⟩,⟨⟨(R Z163 u8 8),Z3881,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1142 u85 85),(R Z4782 u8 8),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5742,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u57 Z2947 57),Z6914,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z459,Z4202,Z459,Z459⟩,⟨Z1307,(R Z5005 u48 48),Z1307,Z1307⟩,⟨(R u108 Z2253 108),Z6056,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z3210 u110 110) u128 128),Z7083,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4434,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R Z1494 u85 85),(R (R Z5156 u14 14) u100 100),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2558,(R (R Z6401 u21 21) u85 85),Z2558,Z2558⟩,⟨Z3433,Z7285,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3742,Z7679,(R u65 Z29 65)⟩,⟨(R u91 Z982 91),(R Z4668 u48 48),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5503 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2805 u120 120),Z6762,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4042 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1184,(R Z4824 u8 8),Z1184,Z1184⟩,⟨(R u101 Z1995 101),(R (R Z5785 u100 100) u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2979 121),Z6956,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z508,Z4280,Z508,Z508⟩,⟨Z1358,(R Z5060 u14 14),Z1358,Z1358⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6126,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u64 Z3271 64),Z7113,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z764,Z4470,Z764,Z764⟩,⟨(R Z1524 u14 14),Z5216,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u116 Z2581 116),(R (R Z6440 u21 21) u85 85),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3491,Z7357,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,Z7789,(R u1 Z45 1)⟩,⟨Z1026,Z4708,Z1026,Z1026⟩,⟨Z1789,(R Z5598 u100 100),Z1789,Z1789⟩,⟨Z2850,(R (R Z6813 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R Z323 u8 8),Z4114,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1212,(R Z4874 u8 8),Z1212,Z1212⟩,⟨(R u57 Z2074 57),(R Z5852 u48 48),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u108 Z3094 108),Z6989,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u91 Z557 91),Z4328,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),(R (R Z5092 u14 14) u100 100),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u46 (R (R Z2355 u14 14) u38 38) 46) u48 48),Z6198,(R (R u46 (R (R Z2355 u14 14) u38 38) 46) u48 48),(R (R u46 (R (R Z2355 u14 14) u38 38) 46) u48 48)⟩,⟨Z3339,Z7170,Z3339,Z3339⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),Z4532,(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨Z1543,(R Z5330 u100 100),Z1543,Z1543⟩,⟨(R u116 Z2630 116),Z6526,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3550,Z7501,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3826,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1110,(R Z4748 u8 8),Z1110,Z1110⟩,⟨(R u101 Z1889 101),(R (R Z5713 u100 100) u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2930 121),Z6851,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z391,(R Z4154 u14 14),Z391,Z391⟩,⟨Z1239,(R Z4908 u14 14),Z1239,Z1239⟩,⟨(R u108 Z2159 108),Z5994,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3155,Z7042,Z3155,Z3155⟩⟩,⟨⟨(R u108 Z611 108),(R Z4384 u100 100),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1423 91),(R Z5132 u14 14),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2433,Z6282,Z2433,Z2433⟩,⟨Z3385,(R (R Z7225 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z907,(R Z4572 u100 100),Z907,Z907⟩,⟨(R u27 Z1566 27),(R Z5400 u48 48),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2706 37),Z6679,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3594,Z7559,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R (R Z7624 u21 21) u85 85),(R u1 Z16 1)⟩,⟨(R u27 Z938 27),(R Z4634 u120 120),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1643,Z5462,Z1643,Z1643⟩,⟨(R Z2777 u38 38),Z6737,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z173,(R (R Z3978 u8 8) u14 14),Z173,Z173⟩,⟨Z1147,(R (R Z4795 u8 8) u120 120),Z1147,Z1147⟩,⟨(R u101 Z1941 101),(R Z5749 u120 120),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2951 57),Z6920,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z482 u14 14),(R Z4238 u120 120),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1331,Z5011,Z1331,Z1331⟩,⟨(R u108 Z2261 108),Z6081,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3251,Z7090,Z3251,Z3251⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z4444 u48 48),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1500,(R (R Z5177 u14 14) u48 48),Z1500,Z1500⟩,⟨(R Z2563 u52 52),(R (R Z6410 u21 21) u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3443,(R (R Z7320 u21 21) u85 85),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3747,Z7695,(R u65 Z33 65)⟩,⟨Z1001,(R Z4678 u120 120),Z1001,Z1001⟩,⟨(R Z1734 u38 38),Z5507,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2811,Z6774,Z2811,Z2811⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R Z4052 u14 14),(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R Z1196 u85 85),(R (R Z4849 u8 8) u100 100),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1999 101),Z5794,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2998,(R (R Z6961 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨(R u27 Z515 27),(R Z4298 u120 120),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1377 27),(R (R Z5069 u14 14) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2291 37),Z6135,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u64 Z3279 64),Z7119,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z770,Z4506,Z770,Z770⟩,⟨Z1529,Z5245,Z1529,Z1529⟩,⟨Z2585,Z6456,Z2585,Z2585⟩,⟨Z3509,Z7367,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1030 116),(R Z4716 u120 120),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1814 u100 100),(R (R Z5610 u48 48) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2855 u120 120),Z6820,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z334,(R Z4122 u14 14),Z334,Z334⟩,⟨(R Z1222 u8 8),(R (R Z4888 u8 8) u48 48),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2106 121),Z5872,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z3112 57),Z6998,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z566 16),Z4348,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1394,(R Z5099 u14 14),Z1394,Z1394⟩,⟨(R Z2404 u48 48),Z6221,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3353,Z7183,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z859 65),(R Z4540 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1547,Z5361,Z1547,Z1547⟩,⟨(R u116 Z2675 116),Z6549,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3568,Z7509,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3840,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,(R (R Z4755 u8 8) u14 14),Z1114,Z1114⟩,⟨(R u101 Z1893 101),(R Z5721 u120 120),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2934 121),Z6876,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4164 u14 14) u48 48),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1250 u120 120),(R (R Z4917 u14 14) u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2191 u44 44),Z6020,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u64 (R u46 Z3170 46) 64),Z7050,(R u64 (R u46 Z3170 46) 64),(R u64 (R u46 Z3170 46) 64)⟩⟩,⟨⟨(R Z642 u14 14),Z4404,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u91 Z1427 91),(R Z5140 u14 14),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2490 57),(R (R Z6349 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3401,Z7235,Z3401,Z3401⟩⟩,⟨⟨Z914,(R Z4580 u100 100),Z914,Z914⟩,⟨(R u91 Z1584 91),(R Z5413 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2729 101),Z6702,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3620,(R (R Z7569 u21 21) u85 85),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,Z7640,(R u65 Z21 65)⟩,⟨(R u91 Z964 91),Z4644,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5470 u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2788,Z6746,Z2788,Z2788⟩⟩,⟨⟨(R Z191 u100 100),(R Z4008 u8 8),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1158,(R Z4802 u8 8),Z1158,Z1158⟩,⟨(R u37 Z1971 37),(R (R (R Z5770 u48 48) u100 100) u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2955 57),Z6929,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z496,Z4250,Z496,Z496⟩,⟨Z1347,Z5034,Z1347,Z1347⟩,⟨(R u108 (R Z2270 u100 100) 108),Z6090,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R Z3259 u128 128),(R (R Z7096 u21 21) u85 85),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u16 Z728 16),(R Z4454 u120 120),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1505,(R (R Z5189 u14 14) u120 120),Z1505,Z1505⟩,⟨(R u116 Z2568 116),(R (R Z6415 u21 21) u85 85),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3449,(R (R Z7329 u21 21) u85 85),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,Z7730,(R u1 Z37 1)⟩,⟨(R Z1013 u52 52),Z4688,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1760 u100 100),(R Z5538 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2821,Z6796,Z2821,Z2821⟩⟩,⟨⟨Z294,Z4078,Z294,Z294⟩,⟨(R Z1200 u85 85),(R Z4857 u8 8),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R u104 (R Z2058 u100 100) 104) u120 120),(R Z5813 u120 120),(R (R u104 (R Z2058 u100 100) 104) u120 120),(R (R u104 (R Z2058 u100 100) 104) u120 120)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6969 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z534,Z4306,Z534,Z534⟩,⟨(R u91 Z1381 91),(R Z5077 u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),Z6162,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u64 (R Z3290 u48 48) 64),Z7132,(R u64 (R Z3290 u48 48) 64),(R u64 (R Z3290 u48 48) 64)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4516 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1535,(R Z5307 u120 120),Z1535,Z1535⟩,⟨(R Z2616 u52 52),Z6487,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3536,Z7395,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 Z1034 116),Z4724,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z5652,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨Z2863,Z6829,Z2863,Z2863⟩⟩,⟨⟨Z349,(R Z4131 u14 14),Z349,Z349⟩,⟨(R Z1227 u8 8),(R Z4896 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u46 Z2122 46),Z5966,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z3136 121),Z7007,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4360,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1398 27),(R (R Z5111 u14 14) u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2416,Z6226,Z2416,Z2416⟩,⟨Z3372,Z7210,Z3372,Z3372⟩⟩,⟨⟨Z887,Z4548,Z887,Z887⟩,⟨Z1551,Z5367,Z1551,Z1551⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),Z6562,(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩,⟨Z3574,Z7522,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1134,(R (R (R Z4761 u8 8) u14 14) u48 48),Z1134,Z1134⟩,⟨(R u101 Z1897 101),(R Z5728 u120 120),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2939 121),Z6901,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4174 u14 14) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4955,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2197 108),Z6034,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u46 Z3178 46),Z7056,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z666,Z4412,Z666,Z666⟩,⟨Z1446,(R (R Z5144 u14 14) u120 120),Z1446,Z1446⟩,⟨(R u121 Z2516 121),Z6362,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3408,Z7248,Z3408,Z3408⟩⟩,⟨⟨Z922,(R Z4588 u100 100),Z922,Z922⟩,⟨(R u91 Z1591 91),Z5420,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2740 101),(R (R Z6718 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3637,(R (R Z7578 u21 21) u85 85),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R (R Z7588 u21 21) u85 85),(R u1 Z5 1)⟩,⟨Z929,(R Z4606 u120 120),Z929,Z929⟩,⟨Z1606,Z5441,Z1606,Z1606⟩,⟨Z2760,Z6728,Z2760,Z2760⟩⟩,⟨⟨Z151,Z3866,Z151,Z151⟩,⟨Z1139,(R (R Z4774 u8 8) u100 100),Z1139,Z1139⟩,⟨(R u101 Z1903 101),(R Z5737 u48 48),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2944 121),Z6907,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4184 u14 14),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4977,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2222,(R (R Z6052 u21 21) u85 85),Z2222,Z2222⟩,⟨(R (R Z3207 u110 110) u128 128),Z7065,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z703,Z4428,Z703,Z703⟩,⟨Z1476,(R (R (R Z5153 u14 14) u100 100) u120 120),Z1476,Z1476⟩,⟨Z2541,Z6383,Z2541,Z2541⟩,⟨Z3420,Z7262,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3721,Z7655,(R u65 Z26 65)⟩,⟨(R u91 Z977 91),(R (R Z4660 u48 48) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5492 u48 48),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2801 u120 120),Z6755,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4034 u8 8) u120 120),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1181,(R Z4811 u8 8),Z1181,Z1181⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5782 u100 100),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2976 121),Z6949,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z505,Z4270,Z505,Z505⟩,⟨Z1355,(R Z5051 u120 120),Z1355,Z1355⟩,⟨(R u108 (R Z2275 u100 100) 108),Z6114,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u64 Z3266 64),(R (R Z7105 u21 21) u85 85),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z739,Z4464,Z739,Z739⟩,⟨Z1515,Z5197,Z1515,Z1515⟩,⟨(R u116 Z2578 116),(R (R Z6437 u21 21) u85 85),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3475,Z7340,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,Z7761,(R u1 Z42 1)⟩,⟨Z1021,Z4698,Z1021,Z1021⟩,⟨Z1786,Z5587,Z1786,Z1786⟩,⟨Z2831,(R (R Z6807 u21 21) u85 85),Z2831,Z2831⟩⟩,⟨⟨Z300,(R Z4108 u120 120),Z300,Z300⟩,⟨Z1206,(R (R Z4865 u8 8) u100 100),Z1206,Z1206⟩,⟨(R (R u104 (R Z2063 u100 100) 104) u120 120),(R (R Z5849 u48 48) u120 120),(R (R u104 (R Z2063 u100 100) 104) u120 120),(R (R u104 (R Z2063 u100 100) 104) u120 120)⟩,⟨Z3052,Z6980,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z550 91),Z4320,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),(R Z5089 u14 14),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R u46 (R (R Z2351 u14 14) u38 38) 46) u48 48),Z6190,(R (R u46 (R (R Z2351 u14 14) u38 38) 46) u48 48),(R (R u46 (R (R Z2351 u14 14) u38 38) 46) u48 48)⟩,⟨Z3333,Z7143,Z3333,Z3333⟩⟩,⟨⟨(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),(R Z4526 u48 48),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48)⟩,⟨Z1540,(R Z5323 u120 120),Z1540,Z1540⟩,⟨(R u116 Z2624 116),Z6522,(R u116 Z2624 116),(R u116 Z2624 116)⟩,⟨Z3546,(R (R Z7496 u21 21) u85 85),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1107,(R Z4736 u8 8),Z1107,Z1107⟩,⟨(R u37 Z1881 37),(R Z5691 u48 48),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2917 57),Z6843,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z385,(R Z4146 u14 14),Z385,Z385⟩,⟨Z1233,(R Z4902 u8 8),Z1233,Z1233⟩,⟨(R u108 Z2147 108),Z5981,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z3144 121),Z7039,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z605,Z4372,Z605,Z605⟩,⟨(R u27 Z1404 27),(R Z5121 u14 14),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2430,Z6273,Z2430,Z2430⟩,⟨Z3380,(R (R Z7218 u21 21) u85 85),Z3380,Z3380⟩⟩,⟨⟨Z904,(R (R Z4561 u48 48) u100 100),Z904,Z904⟩,⟨(R u27 Z1560 27),(R (R Z5378 u100 100) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),Z6591,(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩,⟨Z3589,Z7536,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3656,(R (R Z7600 u21 21) u85 85),(R u1 Z11 1)⟩,⟨Z933,Z4616,Z933,Z933⟩,⟨(R u64 (R u16 Z1625 16) 64),(R Z5457 u48 48),(R u64 (R u16 Z1625 16) 64),(R u64 (R u16 Z1625 16) 64)⟩,⟨Z2771,Z6734,Z2771,Z2771⟩⟩,⟨⟨(R Z164 u8 8),Z3888,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1144 u85 85),(R Z4784 u8 8),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z5743 u120 120),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u57 Z2948 57),Z6915,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z475,Z4210,Z475,Z475⟩,⟨Z1324,Z5006,Z1324,Z1324⟩,⟨(R u108 Z2255 108),Z6058,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3211,Z7084,Z3211,Z3211⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4436,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R Z1495 u85 85),(R (R (R Z5174 u14 14) u48 48) u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2560,(R (R Z6402 u21 21) u85 85),Z2560,Z2560⟩,⟨Z3436,Z7290,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3743,Z7680,(R u65 Z30 65)⟩,⟨Z985,(R Z4669 u48 48),Z985,Z985⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5504 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2806,Z6765,Z2806,Z2806⟩⟩,⟨⟨Z247,(R Z4044 u8 8),Z247,Z247⟩,⟨Z1193,(R Z4827 u8 8),Z1193,Z1193⟩,⟨(R u101 Z1996 101),(R Z5786 u100 100),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2980 121),Z6957,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z509,(R Z4286 u48 48),Z509,Z509⟩,⟨(R u27 Z1364 27),(R Z5062 u14 14),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6130,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u64 Z3273 64),Z7115,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z765,Z4472,Z765,Z765⟩,⟨(R Z1526 u14 14),Z5224,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u116 Z2582 116),(R (R Z6441 u21 21) u85 85),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3493,Z7359,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,Z7794,(R u65 Z62 65)⟩,⟨Z1027,(R Z4710 u120 120),Z1027,Z1027⟩,⟨Z1791,(R Z5601 u48 48),Z1791,Z1791⟩,⟨Z2852,(R (R Z6815 u21 21) u85 85),Z2852,Z2852⟩⟩,⟨⟨(R Z324 u8 8),Z4116,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1214,(R Z4875 u8 8),Z1214,Z1214⟩,⟨(R u121 Z2093 121),(R Z5869 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6990,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4332 u100 100),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1391 91),(R (R Z5095 u14 14) u48 48),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2382,Z6199,Z2382,Z2382⟩,⟨Z3341,(R (R Z7175 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),Z4534,(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48)⟩,⟨Z1544,(R Z5333 u48 48),Z1544,Z1544⟩,⟨Z2632,Z6533,Z2632,Z2632⟩,⟨Z3551,Z7502,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1111,(R Z4749 u8 8),Z1111,Z1111⟩,⟨(R u101 Z1890 101),(R Z5714 u100 100),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2931 121),Z6853,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4156 u14 14),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1241,(R Z4910 u14 14),Z1241,Z1241⟩,⟨(R Z2168 u110 110),Z6010,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨Z3158,Z7043,Z3158,Z3158⟩⟩,⟨⟨(R Z612 u80 80),Z4388,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1424 91),(R Z5136 u14 14),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2434,Z6283,Z2434,Z2434⟩,⟨Z3386,Z7228,Z3386,Z3386⟩⟩,⟨⟨Z908,(R (R Z4574 u100 100) u120 120),Z908,Z908⟩,⟨(R u27 Z1570 27),(R Z5401 u48 48),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 Z2708 37),Z6680,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3603,Z7564,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R (R Z7625 u21 21) u85 85),(R u1 Z18 1)⟩,⟨(R u27 Z941 27),(R Z4636 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1653 u80 80),Z5463,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2778 u38 38),Z6738,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z184,(R Z3986 u8 8),Z184,Z184⟩,⟨Z1148,(R Z4796 u8 8),Z1148,Z1148⟩,⟨Z1958,Z5750,Z1958,Z1958⟩,⟨(R u57 Z2952 57),Z6922,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z484 u14 14),Z4242,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1344,(R (R Z5017 u100 100) u120 120),Z1344,Z1344⟩,⟨(R u108 Z2262 108),Z6082,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3252,Z7092,Z3252,Z3252⟩⟩,⟨⟨Z724,Z4446,Z724,Z724⟩,⟨Z1501,(R Z5181 u14 14),Z1501,Z1501⟩,⟨(R Z2564 u52 52),(R (R Z6412 u21 21) u85 85),(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3445,(R (R Z7322 u21 21) u85 85),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3749,Z7700,(R u65 Z34 65)⟩,⟨Z1006,(R Z4680 u120 120),Z1006,Z1006⟩,⟨(R Z1735 u38 38),Z5508,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2813,Z6776,Z2813,Z2813⟩⟩,⟨⟨Z284,Z4060,Z284,Z284⟩,⟨(R Z1197 u85 85),(R (R Z4852 u8 8) u48 48),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2000 101),(R (R Z5798 u48 48) u120 120),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6962 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4300 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1378 91),(R Z5071 u14 14),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),Z6150,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u64 Z3282 64),Z7125,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4508,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1530,(R Z5258 u100 100),Z1530,Z1530⟩,⟨Z2586,Z6460,Z2586,Z2586⟩,⟨Z3510,Z7368,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 Z1031 116),(R Z4718 u120 120),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1815 u100 100),(R Z5616 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2856 u120 120),Z6824,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z335,(R Z4124 u14 14),Z335,Z335⟩,⟨(R Z1224 u8 8),(R (R Z4890 u8 8) u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u121 Z2109 121),Z5954,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z3117 57),Z6999,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4354 u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1395 27),(R Z5100 u14 14),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2406 u48 48),Z6222,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3355,(R (R Z7202 u21 21) u85 85),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z866 65),Z4542,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1548,(R Z5363 u100 100),Z1548,Z1548⟩,⟨(R u116 Z2677 116),Z6550,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3569,Z7510,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3841,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1115,(R (R Z4757 u8 8) u14 14),Z1115,Z1115⟩,⟨(R u101 Z1894 101),Z5722,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2935 121),Z6881,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z406,(R Z4166 u14 14),Z406,Z406⟩,⟨(R Z1251 u120 120),Z4937,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2193 u44 44),Z6022,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u64 (R u46 Z3172 46) 64),Z7051,(R u64 (R u46 Z3172 46) 64),(R u64 (R u46 Z3172 46) 64)⟩⟩,⟨⟨(R Z643 u14 14),(R Z4406 u120 120),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1428 91),(R (R Z5141 u14 14) u48 48),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2493 57),(R (R Z6350 u21 21) u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3403,Z7236,Z3403,Z3403⟩⟩,⟨⟨Z916,(R Z4584 u100 100),Z916,Z916⟩,⟨(R u91 Z1585 91),(R Z5414 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2732 101),Z6704,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3632,(R (R Z7573 u21 21) u85 85),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,Z7643,(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z4646,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5471 u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2796,Z6750,Z2796,Z2796⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z4012 u8 8) u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1167,(R (R Z4803 u8 8) u100 100),Z1167,Z1167⟩,⟨(R u37 Z1972 37),(R (R Z5771 u48 48) u100 100),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2956 57),Z6930,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z497,Z4256,Z497,Z497⟩,⟨Z1350,Z5035,Z1350,Z1350⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6094,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R Z3260 u128 128),(R (R Z7097 u21 21) u85 85),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4456 u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1507,(R Z5190 u14 14),Z1507,Z1507⟩,⟨(R u116 Z2570 116),(R (R Z6429 u21 21) u85 85),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3469,(R (R Z7330 u21 21) u85 85),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3755,Z7736,(R u1 Z38 1)⟩,⟨(R Z1014 u52 52),Z4690,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1761 u100 100),Z5539,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2824,Z6801,Z2824,Z2824⟩⟩,⟨⟨Z295,Z4080,Z295,Z295⟩,⟨Z1201,(R Z4858 u8 8),Z1201,Z1201⟩,⟨(R u104 (R Z2059 u100 100) 104),Z5816,(R u104 (R Z2059 u100 100) 104),(R u104 (R Z2059 u100 100) 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6972,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4308,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1382 91),(R (R Z5084 u14 14) u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),(R (R Z6181 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3317,Z7134,Z3317,Z3317⟩⟩,⟨⟨(R Z775 u80 80),Z4518,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1536,Z5313,Z1536,Z1536⟩,⟨(R Z2618 u52 52),Z6488,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3539,(R (R Z7489 u21 21) u85 85),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 Z1035 116),Z4726,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z5656 u48 48),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u64 Z2868 64),Z6830,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z350,(R Z4132 u14 14),Z350,Z350⟩,⟨Z1228,(R (R Z4898 u8 8) u120 120),Z1228,Z1228⟩,⟨(R u46 Z2134 46),Z5974,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z3137 121),Z7028,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4362,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1399 27),(R Z5113 u14 14),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2418,(R (R Z6241 u21 21) u85 85),Z2418,Z2418⟩,⟨Z3373,Z7212,Z3373,Z3373⟩⟩,⟨⟨Z894,Z4550,Z894,Z894⟩,⟨Z1552,(R Z5369 u120 120),Z1552,Z1552⟩,⟨(R (R u116 Z2695 116) u120 120),Z6563,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,⟨Z3575,Z7526,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1135,(R (R Z4762 u8 8) u14 14),Z1135,Z1135⟩,⟨(R u101 Z1898 101),(R Z5732 u48 48),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2940 121),Z6903,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4176 u14 14) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4962 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2198 108),Z6038,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3193,Z7057,Z3193,Z3193⟩⟩,⟨⟨Z668,Z4414,Z668,Z668⟩,⟨Z1447,(R Z5145 u14 14),Z1447,Z1447⟩,⟨(R u121 Z2519 121),Z6364,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3412,Z7252,Z3412,Z3412⟩⟩,⟨⟨Z924,Z4592,Z924,Z924⟩,⟨(R u91 Z1592 91),(R Z5424 u48 48),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2748 u85 85),Z6719,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3639,(R (R Z7579 u21 21) u85 85),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R (R Z7592 u21 21) u85 85),(R u1 Z6 1)⟩,⟨Z930,(R Z4608 u120 120),Z930,Z930⟩,⟨(R u16 Z1620 16),Z5443,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2764,Z6729,Z2764,Z2764⟩⟩,⟨⟨Z161,Z3868,Z161,Z161⟩,⟨Z1140,(R Z4779 u8 8),Z1140,Z1140⟩,⟨(R u101 Z1904 101),(R Z5739 u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2945 121),Z6908,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4186 u14 14),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4978,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2250 108),Z6053,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7066,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z705,(R Z4430 u100 100),Z705,Z705⟩,⟨Z1483,(R (R Z5154 u14 14) u100 100),Z1483,Z1483⟩,⟨Z2547,Z6389,Z2547,Z2547⟩,⟨Z3425,Z7263,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,Z7657,(R u65 Z27 65)⟩,⟨(R u91 Z979 91),(R Z4664 u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5493 u48 48),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2802 u120 120),Z6759,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4036 u8 8) u120 120),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1182,(R Z4812 u8 8),Z1182,Z1182⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z5783 u100 100) u120 120),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2977 121),Z6950,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z506,Z4272,Z506,Z506⟩,⟨Z1356,(R Z5052 u120 120),Z1356,Z1356⟩,⟨Z2276,(R (R Z6117 u21 21) u85 85),Z2276,Z2276⟩,⟨(R u64 Z3268 64),Z7108,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z761,Z4466,Z761,Z761⟩,⟨Z1518,(R Z5204 u120 120),Z1518,Z1518⟩,⟨(R u116 Z2579 116),(R (R Z6438 u21 21) u85 85),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3483,Z7341,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,Z7766,(R u1 Z43 1)⟩,⟨(R u116 Z1022 116),Z4704,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1787,(R Z5591 u48 48),Z1787,Z1787⟩,⟨Z2843,(R (R Z6808 u21 21) u85 85),Z2843,Z2843⟩⟩,⟨⟨(R Z321 u8 8),Z4110,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1208,(R (R Z4866 u8 8) u100 100),Z1208,Z1208⟩,⟨Z2064,(R Z5850 u48 48),Z2064,Z2064⟩,⟨(R (R Z3076 u44 44) u52 52),Z6982,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z554 91),Z4324,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),(R Z5090 u14 14),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R u46 (R (R Z2353 u14 14) u38 38) 46) u48 48),Z6194,(R (R u46 (R (R Z2353 u14 14) u38 38) 46) u48 48),(R (R u46 (R (R Z2353 u14 14) u38 38) 46) u48 48)⟩,⟨Z3335,Z7164,Z3335,Z3335⟩⟩,⟨⟨(R (R u16 (R Z800 u14 14) 16) u48 48),(R Z4528 u48 48),(R (R u16 (R Z800 u14 14) 16) u48 48),(R (R u16 (R Z800 u14 14) 16) u48 48)⟩,⟨Z1541,Z5325,Z1541,Z1541⟩,⟨(R u116 Z2626 116),Z6523,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3547,(R (R Z7498 u21 21) u85 85),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3824,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1108,(R Z4740 u8 8),Z1108,Z1108⟩,⟨(R u37 Z1885 37),(R Z5709 u100 100),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2923 57),Z6845,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4148 u14 14),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1235,(R Z4903 u8 8),Z1235,Z1235⟩,⟨(R u108 Z2157 108),Z5990,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3149 121),(R (R Z7040 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4378,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1421 91),(R Z5125 u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2431,Z6274,Z2431,Z2431⟩,⟨Z3382,(R (R Z7222 u21 21) u85 85),Z3382,Z3382⟩⟩,⟨⟨Z905,(R (R Z4564 u48 48) u100 100),Z905,Z905⟩,⟨(R u27 Z1564 27),(R Z5381 u100 100),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2700,Z6596,Z2700,Z2700⟩,⟨Z3591,Z7537,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3658,(R (R Z7602 u21 21) u85 85),(R u1 Z12 1)⟩,⟨Z934,Z4618,Z934,Z934⟩,⟨(R u64 (R u16 Z1626 16) 64),(R Z5460 u120 120),(R u64 (R u16 Z1626 16) 64),(R u64 (R u16 Z1626 16) 64)⟩,⟨(R Z2774 u38 38),(R (R Z6735 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z166 u8 8),Z3890,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1145 u85 85),(R Z4788 u8 8),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1937 101),(R Z5747 u120 120),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2949 57),Z6918,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z480 u14 14),Z4212,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1329,(R Z5008 u120 120),Z1329,Z1329⟩,⟨(R u108 Z2256 108),Z6062,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u64 Z3219 64),Z7085,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4438,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R Z1498 u85 85),(R (R Z5175 u14 14) u48 48),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2561,(R (R Z6404 u21 21) u85 85),Z2561,Z2561⟩,⟨Z3437,Z7308,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3745,Z7685,(R u65 Z31 65)⟩,⟨Z989,(R Z4670 u48 48),Z989,Z989⟩,⟨Z1712,(R Z5505 u120 120),Z1712,Z1712⟩,⟨Z2807,(R (R Z6766 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z4048 u8 8),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1194,(R (R Z4828 u8 8) u100 100),Z1194,Z1194⟩,⟨(R u101 Z1997 101),(R Z5787 u100 100),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2981 121),(R (R Z6959 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z510,(R Z4288 u48 48),Z510,Z510⟩,⟨(R u27 Z1371 27),(R (R Z5063 u14 14) u100 100),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6132,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u64 Z3275 64),Z7116,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z766,(R Z4498 u120 120),Z766,Z766⟩,⟨Z1527,(R Z5231 u120 120),Z1527,Z1527⟩,⟨(R u116 Z2583 116),(R (R Z6442 u21 21) u85 85),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3495,Z7360,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,Z7846,(R u65 Z63 65)⟩,⟨(R u116 Z1028 116),(R Z4712 u120 120),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1812 u100 100),(R Z5604 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2853 u120 120),(R (R Z6816 u21 21) u85 85),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z326,Z4118,Z326,Z326⟩,⟨Z1216,(R Z4881 u8 8),Z1216,Z1216⟩,⟨(R u121 Z2096 121),(R Z5870 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3105,Z6992,Z3105,Z3105⟩⟩,⟨⟨Z560,Z4336,Z560,Z560⟩,⟨(R u91 Z1392 91),(R Z5096 u14 14),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2401,Z6213,Z2401,Z2401⟩,⟨Z3351,Z7176,Z3351,Z3351⟩⟩,⟨⟨Z830,Z4536,Z830,Z830⟩,⟨Z1545,Z5340,Z1545,Z1545⟩,⟨Z2639,Z6534,Z2639,Z2639⟩,⟨Z3563,Z7503,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3835,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1112,(R Z4750 u8 8),Z1112,Z1112⟩,⟨(R u101 Z1891 101),(R Z5715 u100 100),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2932 121),Z6854,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u104 Z395 104),(R Z4158 u14 14),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1244,(R Z4912 u14 14),Z1244,Z1244⟩,⟨Z2170,Z6011,Z2170,Z2170⟩,⟨(R u64 (R u46 Z3161 46) 64),Z7044,(R u64 (R u46 Z3161 46) 64),(R u64 (R u46 Z3161 46) 64)⟩⟩,⟨⟨Z618,Z4400,Z618,Z618⟩,⟨(R u91 Z1425 91),(R (R Z5138 u14 14) u100 100),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6286,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3388,Z7229,Z3388,Z3388⟩⟩,⟨⟨Z909,(R (R Z4576 u100 100) u120 120),Z909,Z909⟩,⟨(R u27 Z1572 27),(R Z5402 u48 48),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2712 37),Z6682,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3604,(R (R Z7567 u21 21) u85 85),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R (R Z7630 u21 21) u85 85),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),Z4638,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1654 u128 128),(R (R Z5466 u48 48) u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2779 u38 38),Z6743,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z189 u100 100),(R Z3992 u8 8),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1154,(R Z4797 u8 8),Z1154,Z1154⟩,⟨(R u37 Z1969 37),Z5751,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2953 57),Z6923,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z485 u14 14),Z4246,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1345,(R Z5020 u100 100),Z1345,Z1345⟩,⟨(R u108 Z2265 108),Z6084,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3257,Z7093,Z3257,Z3257⟩⟩,⟨⟨(R u16 Z726 16),Z4448,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1502,(R (R Z5187 u14 14) u120 120),Z1502,Z1502⟩,⟨(R Z2565 u52 52),(R (R Z6413 u21 21) u85 85),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3446,(R (R Z7323 u21 21) u85 85),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3750,Z7702,Z35⟩,⟨(R Z1011 u52 52),Z4682,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1737 u38 38),(R Z5532 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2815,Z6777,Z2815,Z2815⟩⟩,⟨⟨Z287,Z4068,Z287,Z287⟩,⟨(R Z1198 u85 85),(R (R Z4855 u8 8) u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u104 Z2046 104),(R Z5800 u48 48),(R u104 Z2046 104),(R u104 Z2046 104)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6966 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4302,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1379 91),(R Z5073 u14 14),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),Z6158,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u64 (R Z3287 u48 48) 64),Z7126,(R u64 (R Z3287 u48 48) 64),(R u64 (R Z3287 u48 48) 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4512,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1531,(R Z5264 u120 120),Z1531,Z1531⟩,⟨Z2592,Z6473,Z2592,Z2592⟩,⟨Z3512,Z7389,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3792,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R Z4720 u120 120),Z1032,Z1032⟩,⟨Z1817,(R Z5636 u48 48),Z1817,Z1817⟩,⟨(R Z2857 u120 120),Z6826,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z346,(R Z4126 u14 14),Z346,Z346⟩,⟨(R Z1225 u8 8),(R Z4892 u8 8),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2112,Z5958,Z2112,Z2112⟩,⟨(R u57 Z3118 57),Z7004,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4356 u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1396 27),(R Z5101 u14 14),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2411,Z6223,Z2411,Z2411⟩,⟨Z3357,Z7205,Z3357,Z3357⟩⟩,⟨⟨(R Z878 u85 85),Z4544,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1549,Z5364,Z1549,Z1549⟩,⟨(R u116 Z2682 116),Z6551,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3570,Z7512,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1132,(R (R (R Z4758 u8 8) u14 14) u100 100),Z1132,Z1132⟩,⟨(R u101 Z1895 101),Z5723,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2936 121),(R (R Z6888 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4168 u14 14),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1252 u120 120),Z4950,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2194 u44 44),Z6024,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u64 Z3173 64),Z7054,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z647,(R Z4408 u120 120),Z647,Z647⟩,⟨(R u91 Z1429 91),(R Z5142 u14 14),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 Z2497 57),(R (R Z6351 u21 21) u85 85),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3405,Z7238,Z3405,Z3405⟩⟩,⟨⟨Z918,(R Z4585 u100 100),Z918,Z918⟩,⟨(R u91 Z1586 91),Z5415,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2734 101),Z6714,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3633,(R (R Z7575 u21 21) u85 85),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,Z7647,(R u65 Z23 65)⟩,⟨(R u91 Z970 91),Z4648,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5472 u100 100),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2797,(R (R Z6751 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R Z193 u100 100),(R Z4016 u8 8),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1170 u21 21),(R Z4807 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1973 37),(R (R Z5772 u48 48) u100 100),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2973 121),(R (R Z6946 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z501,Z4260,Z501,Z501⟩,⟨Z1352,(R (R Z5038 u48 48) u120 120),Z1352,Z1352⟩,⟨(R u108 Z2272 108),Z6102,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3262 u128 128),(R (R Z7098 u21 21) u85 85),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u16 Z731 16),Z4458,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1509,(R Z5191 u14 14),Z1509,Z1509⟩,⟨(R u116 Z2571 116),(R (R Z6430 u21 21) u85 85),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3470,Z7333,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,Z7738,(R u1 Z39 1)⟩,⟨(R Z1015 u52 52),Z4692,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1763,Z5540,Z1763,Z1763⟩,⟨Z2827,Z6803,Z2827,Z2827⟩⟩,⟨⟨Z296,(R Z4084 u100 100),Z296,Z296⟩,⟨Z1202,(R (R (R Z4861 u8 8) u48 48) u100 100),Z1202,Z1202⟩,⟨(R (R u104 (R Z2060 u100 100) 104) u120 120),(R Z5841 u48 48),(R (R u104 (R Z2060 u100 100) 104) u120 120),(R (R u104 (R Z2060 u100 100) 104) u120 120)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6973,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4310,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),(R Z5086 u14 14),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2325 u110 110),(R (R Z6183 u21 21) u85 85),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3321,Z7135,Z3321,Z3321⟩⟩,⟨⟨Z776,Z4520,Z776,Z776⟩,⟨Z1537,Z5316,Z1537,Z1537⟩,⟨(R Z2619 u52 52),Z6494,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3540,(R (R Z7490 u21 21) u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3814,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1036,Z4728,Z1036,Z1036⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z5659 u120 120),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u64 Z2874 64),Z6834,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z352,(R Z4134 u14 14),Z352,Z352⟩,⟨Z1229,(R (R Z4899 u8 8) u120 120),Z1229,Z1229⟩,⟨(R u46 Z2135 46),(R (R Z5977 u21 21) u85 85),(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 Z3138 121),Z7029,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z593,Z4364,Z593,Z593⟩,⟨(R u27 Z1400 27),(R Z5114 u14 14),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2424,Z6245,Z2424,Z2424⟩,⟨Z3375,(R (R Z7215 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨Z896,Z4552,Z896,Z896⟩,⟨Z1553,Z5370,Z1553,Z1553⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z6581,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,⟨Z3577,Z7528,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1136,(R (R (R Z4764 u8 8) u14 14) u120 120),Z1136,Z1136⟩,⟨(R u101 Z1899 101),(R (R Z5734 u48 48) u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2941 121),(R (R Z6904 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z429,(R Z4178 u14 14),Z429,Z429⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4969 u100 100),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2201 108),Z6040,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3202,Z7058,Z3202,Z3202⟩⟩,⟨⟨Z669,Z4416,Z669,Z669⟩,⟨(R Z1469 u21 21),(R Z5146 u14 14),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u121 Z2523 121),Z6365,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3413,Z7254,Z3413,Z3413⟩⟩,⟨⟨Z926,(R Z4596 u48 48),Z926,Z926⟩,⟨(R u91 Z1596 91),(R Z5427 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2753,Z6721,Z2753,Z2753⟩,⟨Z3641,(R (R Z7583 u21 21) u85 85),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3652,(R (R Z7594 u21 21) u85 85),(R u1 Z9 1)⟩,⟨Z931,Z4610,Z931,Z931⟩,⟨(R u64 Z1621 64),Z5452,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2766,Z6731,Z2766,Z2766⟩⟩,⟨⟨(R Z162 u8 8),Z3875,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1141,(R (R Z4780 u8 8) u120 120),Z1141,Z1141⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5740,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨Z2946,Z6912,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z450 65),(R Z4188 u14 14),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5003,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2252 108),Z6055,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3209 u110 110),(R (R Z7082 u21 21) u85 85),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z714,(R Z4432 u100 100),Z714,Z714⟩,⟨Z1489,(R (R Z5155 u14 14) u100 100),Z1489,Z1489⟩,⟨Z2551,Z6391,Z2551,Z2551⟩,⟨Z3432,Z7284,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3724,Z7658,(R u65 Z28 65)⟩,⟨(R u91 Z980 91),(R Z4666 u48 48),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5497,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2803 u120 120),Z6761,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4040 u8 8),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1183,(R Z4815 u8 8),Z1183,Z1183⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z5784 u100 100) u120 120),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2978 121),Z6954,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z507,(R Z4276 u100 100),Z507,Z507⟩,⟨Z1357,(R Z5053 u120 120),Z1357,Z1357⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z6118 u21 21) u85 85),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u64 Z3269 64),Z7109,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z763,Z4468,Z763,Z763⟩,⟨(R Z1521 u14 14),Z5211,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u116 Z2580 116),(R (R Z6439 u21 21) u85 85),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3489,Z7353,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,Z7788,(R u1 Z44 1)⟩,⟨(R u116 Z1025 116),Z4706,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1788,Z5596,Z1788,Z1788⟩,⟨Z2847,(R (R Z6809 u21 21) u85 85),Z2847,Z2847⟩⟩,⟨⟨(R Z322 u8 8),Z4112,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1210,(R (R Z4867 u8 8) u100 100),Z1210,Z1210⟩,⟨(R u57 Z2067 57),(R Z5851 u48 48),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z6983,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u91 Z555 91),Z4326,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1389 91),(R Z5091 u14 14),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R (R Z2354 u14 14) u38 38) 46),Z6197,(R u46 (R (R Z2354 u14 14) u38 38) 46),(R u46 (R (R Z2354 u14 14) u38 38) 46)⟩,⟨Z3337,Z7165,Z3337,Z3337⟩⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),Z4530,(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48)⟩,⟨Z1542,Z5326,Z1542,Z1542⟩,⟨(R u116 Z2627 116),Z6524,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3548,(R (R Z7499 u21 21) u85 85),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3825,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1109,(R (R Z4747 u8 8) u120 120),Z1109,Z1109⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z5710 u48 48) u100 100),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2929 57),Z6846,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u104 Z389 104),(R (R Z4150 u14 14) u100 100),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1238,(R Z4906 u14 14),Z1238,Z1238⟩,⟨(R u108 Z2158 108),Z5992,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z3150 121),Z7041,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4380,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1422 91),(R Z5127 u14 14),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2432,Z6281,Z2432,Z2432⟩,⟨Z3384,(R (R Z7224 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨Z906,(R Z4568 u100 100),Z906,Z906⟩,⟨(R u27 Z1565 27),(R (R Z5399 u48 48) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2703 37),Z6678,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3593,Z7558,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3660,(R (R Z7603 u21 21) u85 85),(R u1 Z15 1)⟩,⟨Z935,Z4620,Z935,Z935⟩,⟨Z1634,Z5461,Z1634,Z1634⟩,⟨(R Z2776 u38 38),Z6736,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z167 u8 8),Z3891,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1146 u85 85),(R (R Z4789 u8 8) u100 100),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1938 101),(R Z5748 u120 120),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2950 57),(R (R Z6919 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4226 u48 48),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1330,Z5010,Z1330,Z1330⟩,⟨(R u108 Z2259 108),Z6066,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3231,Z7086,Z3231,Z3231⟩⟩,⟨⟨(R Z722 u110 110),(R Z4442 u48 48),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1499 u85 85),(R (R Z5176 u14 14) u48 48),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2562 u52 52),(R (R Z6405 u21 21) u85 85),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3441,Z7315,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3746,Z7688,(R u65 Z32 65)⟩,⟨Z995,(R Z4672 u48 48),Z995,Z995⟩,⟨Z1726,Z5506,Z1726,Z1726⟩,⟨Z2810,Z6769,Z2810,Z2810⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4050 u14 14),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1195 u85 85),(R Z4836 u8 8),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1998 101),(R Z5788 u100 100),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2982 121),(R (R Z6960 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z511,Z4292,Z511,Z511⟩,⟨(R u27 Z1375 27),(R (R Z5066 u14 14) u48 48),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u37 Z2290 37),Z6134,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u64 Z3277 64),Z7118,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z768,(R Z4500 u120 120),Z768,Z768⟩,⟨Z1528,(R Z5237 u100 100),Z1528,Z1528⟩,⟨Z2584,Z6454,Z2584,Z2584⟩,⟨Z3508,Z7365,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,(R Z4714 u120 120),Z1029,Z1029⟩,⟨(R Z1813 u100 100),Z5606,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2854 u120 120),Z6819,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z332,Z4120,Z332,Z332⟩,⟨Z1219,(R (R Z4887 u8 8) u48 48),Z1219,Z1219⟩,⟨(R u121 Z2102 121),(R Z5871 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z3110 57),Z6996,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z565,(R Z4342 u48 48),Z565,Z565⟩,⟨(R u91 Z1393 91),(R (R Z5098 u14 14) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2403 u48 48),Z6214,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3352,Z7179,Z3352,Z3352⟩⟩,⟨⟨(R Z852 u21 21),(R Z4538 u120 120),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1546,Z5350,Z1546,Z1546⟩,⟨Z2646,Z6535,Z2646,Z2646⟩,⟨Z3564,Z7507,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3839,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1113,(R (R Z4751 u8 8) u14 14),Z1113,Z1113⟩,⟨(R u101 Z1892 101),(R Z5716 u100 100),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2933 121),Z6875,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u104 Z398 104),(R (R Z4162 u14 14) u48 48),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R Z1249 u120 120),(R (R Z4914 u14 14) u48 48),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2188,Z6018,Z2188,Z2188⟩,⟨(R u46 Z3166 46),Z7048,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R Z640 u14 14),Z4402,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1426 91),(R Z5139 u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2488,Z6288,Z2488,Z2488⟩,⟨Z3390,Z7233,Z3390,Z3390⟩⟩,⟨⟨Z911,(R Z4578 u100 100),Z911,Z911⟩,⟨(R u91 Z1580 91),(R Z5412 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2714 37),Z6683,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3613,(R (R Z7568 u21 21) u85 85),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,Z7633,(R u65 Z20 65)⟩,⟨(R u27 Z954 27),Z4642,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5469 u100 100) u120 120),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2784,Z6745,Z2784,Z2784⟩⟩,⟨⟨(R Z190 u100 100),(R Z3998 u8 8),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1156,(R Z4798 u8 8),Z1156,Z1156⟩,⟨(R u37 Z1970 37),Z5752,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2954 57),Z6927,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z486,Z4248,Z486,Z486⟩,⟨Z1346,Z5033,Z1346,Z1346⟩,⟨(R u108 Z2268 108),Z6089,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z3258 u128 128),(R (R Z7095 u21 21) u85 85),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u16 Z727 16),Z4450,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1504,(R (R Z5188 u14 14) u120 120),Z1504,Z1504⟩,⟨(R Z2567 u52 52),(R (R Z6414 u21 21) u85 85),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3447,(R (R Z7327 u21 21) u85 85),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3752,Z7703,(R u1 Z36 1)⟩,⟨(R Z1012 u52 52),Z4684,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R Z1759 u100 100),Z5533,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2817,(R (R Z6793 u21 21) u85 85),Z2817,Z2817⟩⟩,⟨⟨Z290,Z4070,Z290,Z290⟩,⟨Z1199,(R Z4856 u8 8),Z1199,Z1199⟩,⟨(R u104 Z2052 104),(R Z5812 u120 120),(R u104 Z2052 104),(R u104 Z2052 104)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6968 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4304,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1380 91),(R Z5074 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),Z6160,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u64 (R Z3288 u48 48) 64),Z7128,(R u64 (R Z3288 u48 48) 64),(R u64 (R Z3288 u48 48) 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4514 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1534,Z5266,Z1534,Z1534⟩,⟨Z2594,Z6484,Z2594,Z2594⟩,⟨Z3514,Z7390,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1033 116),Z4722,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1822,(R Z5648 u120 120),Z1822,Z1822⟩,⟨(R u64 Z2861 64),Z6827,(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨Z348,(R Z4128 u14 14),Z348,Z348⟩,⟨(R Z1226 u8 8),(R Z4893 u8 8),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2117,Z5962,Z2117,Z2117⟩,⟨(R u121 Z3132 121),Z7006,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z577 16),Z4358,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1397 27),(R Z5104 u14 14),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2414,Z6224,Z2414,Z2414⟩,⟨Z3359,Z7206,Z3359,Z3359⟩⟩,⟨⟨Z883,Z4546,Z883,Z883⟩,⟨Z1550,(R Z5366 u48 48),Z1550,Z1550⟩,⟨(R u116 Z2688 116),Z6558,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3572,Z7519,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1133,(R (R Z4759 u8 8) u14 14),Z1133,Z1133⟩,⟨(R u101 Z1896 101),Z5724,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2938 121),Z6891,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4170 u14 14),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1253 u120 120),Z4951,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2195 u44 44),Z6030,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u64 (R u46 Z3174 46) 64),(R (R Z7055 u21 21) u85 85),(R u64 (R u46 Z3174 46) 64),(R u64 (R u46 Z3174 46) 64)⟩⟩,⟨⟨Z665,Z4410,Z665,Z665⟩,⟨(R u91 Z1430 91),(R Z5143 u14 14),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2511,Z6353,Z2511,Z2511⟩,⟨Z3407,Z7246,Z3407,Z3407⟩⟩,⟨⟨Z920,(R Z4586 u100 100),Z920,Z920⟩,⟨(R u91 Z1590 91),Z5417,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2738 101),Z6715,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3635,(R (R Z7576 u21 21) u85 85),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z7649,(R u65 Z24 65)⟩,⟨(R u91 Z971 91),(R Z4652 u48 48),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5490 u48 48) u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2799,Z6752,Z2799,Z2799⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4022 u8 8) u48 48),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1173,(R (R Z4809 u8 8) u120 120),Z1173,Z1173⟩,⟨(R u37 Z1974 37),(R (R Z5773 u48 48) u100 100),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2974 121),Z6947,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z503,Z4262,Z503,Z503⟩,⟨Z1353,(R Z5039 u48 48),Z1353,Z1353⟩,⟨(R u108 (R Z2273 u100 100) 108),Z6104,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3263,(R (R Z7102 u21 21) u85 85),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z732 16),Z4460,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1511,(R Z5192 u14 14),Z1511,Z1511⟩,⟨Z2573,(R (R Z6431 u21 21) u85 85),Z2573,Z2573⟩,⟨Z3471,Z7334,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3757,Z7739,(R u1 Z40 1)⟩,⟨Z1018,(R Z4694 u120 120),Z1018,Z1018⟩,⟨Z1765,(R (R Z5547 u100 100) u120 120),Z1765,Z1765⟩,⟨Z2829,Z6804,Z2829,Z2829⟩⟩,⟨⟨Z297,Z4102,Z297,Z297⟩,⟨Z1203,(R (R Z4862 u8 8) u100 100),Z1203,Z1203⟩,⟨(R (R u104 Z2061 104) u120 120),(R (R Z5847 u48 48) u120 120),(R (R u104 Z2061 104) u120 120),(R (R u104 Z2061 104) u120 120)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6977,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4312,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1384 91),(R Z5087 u14 14),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 Z2335 46),Z6185,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3322,Z7140,Z3322,Z3322⟩⟩,⟨⟨(R u16 Z783 16),Z4522,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1538,(R Z5317 u100 100),Z1538,Z1538⟩,⟨(R u116 Z2621 116),Z6498,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3543,(R (R Z7491 u21 21) u85 85),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z87,Z3816,Z87,Z87⟩,⟨Z1095,Z4730,Z1095,Z1095⟩,⟨(R u37 Z1879 37),Z5661,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2882 u40 40) u52 52),Z6836,(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩⟩,⟨⟨Z382,(R Z4140 u14 14),Z382,Z382⟩,⟨Z1230,(R (R Z4900 u8 8) u120 120),Z1230,Z1230⟩,⟨(R Z2141 u44 44),(R (R Z5978 u21 21) u85 85),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z3142 121),Z7034,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4368,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1402 27),(R Z5115 u14 14),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2427,Z6250,Z2427,Z2427⟩,⟨Z3376,(R (R Z7216 u21 21) u85 85),Z3376,Z3376⟩⟩,⟨⟨Z898,(R Z4556 u100 100),Z898,Z898⟩,⟨(R u27 Z1554 27),Z5371,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6582,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3578,Z7529,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,⟨Z1137,(R (R Z4766 u8 8) u14 14),Z1137,Z1137⟩,⟨(R u101 Z1901 101),(R Z5735 u48 48),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2942 121),Z6905,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4180 u14 14),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4975 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2203 108),Z6046,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7059,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z670,Z4420,Z670,Z670⟩,⟨Z1470,(R Z5147 u14 14),Z1470,Z1470⟩,⟨(R u121 Z2529 121),Z6381,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3415,Z7255,Z3415,Z3415⟩⟩,⟨⟨Z927,Z4602,Z927,Z927⟩,⟨(R u91 Z1597 91),Z5431,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2755,Z6722,Z2755,Z2755⟩,⟨Z3642,(R (R Z7585 u21 21) u85 85),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34014 ok34014)
