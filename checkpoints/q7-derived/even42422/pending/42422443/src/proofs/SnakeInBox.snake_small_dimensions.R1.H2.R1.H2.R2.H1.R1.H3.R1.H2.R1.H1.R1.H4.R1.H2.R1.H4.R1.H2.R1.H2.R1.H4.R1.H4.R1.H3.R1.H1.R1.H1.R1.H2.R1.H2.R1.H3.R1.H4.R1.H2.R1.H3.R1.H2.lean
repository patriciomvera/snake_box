import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s30564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 57349) (lf 57349)) (node (lf 55528894308389) (lf 1008922877850550356) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477220814650114056) (lf 1080989269927690336) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175128751) (lf 7674692292762348781588) (lf 16175128751) (lf 16175128751))) (node (node (lf 9740061028098481635332) (lf 864774700667502616) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154436111) (lf 94568470151196) (lf 3154436111) (lf 3154436111)) (node (lf 102157552558725185994768402) (lf 936830091722645524) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114361) (lf 8191246184813662093372) (lf 16712114361) (lf 16712114361))) (node (node (lf 6641530511650192507012) (lf 1135014319085289502) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120639529) (lf 774706007795548188) (lf 8120639529) (lf 8120639529)) (node (lf 8389402715) (lf 1062958375723958342) (lf 8389402715) (lf 8389402715)) (lf 3326211)) (node (node (lf 12684861595) (lf 864790093830291508) (lf 12684861595) (lf 12684861595)) (node (lf 4362592287) (lf 864790096044884020) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 8191291192222633558024) (lf 16443547813) (lf 16443547813)) (lf 3277117))) (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855906) (lf 131955758227542) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794255) (lf 806225706286743560) (lf 1794255) (lf 1794255)) (node (lf 958547) (lf 1062930884510711828) (lf 958547) (lf 958547))) (node (node (lf 17985404932) (lf 1135014318682636312) (lf 17985404932) (lf 17985404932)) (node (lf 1532083) (lf 810743600102408238) (lf 1532083) (lf 1532083)) (node (lf 14295916693) (lf 1062947928685772826) (lf 14295916693) (lf 14295916693)) (node (lf 17114816699) (lf 8707863109667572662340) (lf 17114816699) (lf 17114816699))) (node (node (lf 14429708439) (lf 1026913083346157608) (lf 14429708439) (lf 14429708439)) (node (lf 8254873627) (lf 1080959578549895196) (lf 8254873627) (lf 8254873627)) (node (lf 105785658228184424664186958) (lf 129754385612908) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3211535)) (node (node (lf 14966579351) (lf 1144021519816441908) (lf 14966579351) (lf 14966579351)) (node (lf 9371810785588751483038) (lf 1117009267364134996) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15503777959) (lf 6936669404126758780942) (lf 15503777959) (lf 15503777959)) (lf 3408201))) (node (node (node (lf 565253) (lf 107214061830190) (lf 565253) (lf 565253)) (node (lf 15503515783) (lf 1144037459983581280) (lf 15503515783) (lf 15503515783)) (node (lf 5436465167) (lf 999897532694511624) (lf 5436465167) (lf 5436465167)) (node (lf 8389599349) (lf 7674737332057157451802) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956873) (lf 1026927927893983260) (lf 9731956873) (lf 9731956873)) (node (lf 134702859460757) (lf 125353990062152) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430036119) (lf 1112496872717058108) (lf 14430036119) (lf 14430036119)) (lf 1139548161054703804)) (node (node (lf 12416393365) (lf 107215270019136) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860061) (lf 1080987066340999196) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838161) (lf 8191020976244990836744) (lf 8657838161) (lf 8657838161)) (lf 3293467)) (node (node (lf 10671562897) (lf 963875882702389312) (lf 10671562897) (lf 10671562897)) (node (lf 1728707) (lf 1135006070465953844) (lf 1728707) (lf 1728707)) (node (lf 136355549839528) (lf 8707709957593427836942) (lf 136355549839528) (lf 136355549839528)) (lf 3408215))) (node (node (node (lf 2617368583) (lf 126453502009446) (lf 2617368583) (lf 2617368583)) (node (lf 7181131823) (lf 1144040758518464614) (lf 7181131823) (lf 7181131823)) (node (lf 1513262256791076936) (lf 936847138313863182) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443547861) (lf 7674737337554715590692) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161207443) (lf 864777999202385950) (lf 14161207443) (lf 14161207443)) (node (lf 1466535) (lf 7084252369413516525592) (lf 1466535) (lf 1466535)) (node (lf 1117015867253227672) (lf 891820486345408580) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023841345)) (node (node (lf 6862900449933387776138) (lf 139651064365182) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138605) (lf 1080962877890134056) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930162274341) (lf 738665114269679624) (lf 59930162274341) (lf 59930162274341)) (lf 3244337)) (node (node (lf 864778000343957648) (lf 116561319460936) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 47833655336967) (lf 1117024661869101120) (lf 47833655336967) (lf 47833655336967)) (node (lf 1639378441399517284) (lf 1062927585975828494) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3539297)))) (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (node (lf 10773348927598900822020) (lf 131955623551060) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 745551) (lf 9298276029010826690656) (lf 745551) (lf 745551)) (node (lf 15503843503) (lf 7305793440084505690132) (lf 15503843503) (lf 15503843503))) (node (node (lf 9740205152083657170948) (lf 954846693215076376) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 104465350049934) (lf 1134992877669023772) (lf 104465350049934) (lf 104465350049934)) (node (lf 14430134419) (lf 1062947928283119636) (lf 14430134419) (lf 14430134419)) (node (lf 8523849851) (lf 8707800054874742849596) (lf 8523849851) (lf 8523849851))) (node (node (lf 7822230220957683957892) (lf 107213927809064) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622745) (lf 1080956280014962716) (lf 12416622745) (lf 12416622745)) (node (lf 8389402653) (lf 108860242059334) (lf 8389402653) (lf 8389402653)) (lf 3383707)) (node (node (lf 1302559) (lf 954870335466537012) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 1144013272942362676) (lf 8523341883) (lf 8523341883)) (node (lf 134705543946405) (lf 999873892657643528) (lf 134705543946405) (lf 134705543946405)) (lf 3440961))) (node (node (node (lf 1335435) (lf 83572548526104) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855876) (lf 1135024766928781398) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925315) (lf 806234502379896840) (lf 1925315) (lf 1925315)) (node (lf 2056437) (lf 7674584209669826576410) (lf 2056437) (lf 2056437))) (node (node (lf 1216014782356905990) (lf 878288799225069596) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 31339638464533) (lf 864790094165835828) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443416725) (lf 846775147242684452) (lf 16443416725) (lf 16443416725)) (node (lf 2072701) (lf 8707800060372300988486) (lf 2072701) (lf 2072701))) (node (node (lf 10330428896601853558792) (lf 131954482937896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001528610971) (lf 810733699665920028) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202833862815) (lf 6936615357632695353352) (lf 140202833862815) (lf 140202833862815)) (lf 3358995)) (node (node (lf 87421577519247) (lf 1008913531397734458) (lf 87421577519247) (lf 87421577519247)) (node (lf 8657575997) (lf 1117015864433901664) (lf 8657575997) (lf 8657575997)) (node (lf 16712081639) (lf 8707556835206096961550) (lf 16712081639) (lf 16712081639)) (lf 3195211))) (node (node (node (lf 10000343173) (lf 105562781081664) (lf 10000343173) (lf 10000343173)) (node (lf 2751782921) (lf 131956697292900) (lf 2751782921) (lf 2751782921)) (node (lf 14027448519) (lf 666610813599121422) (lf 14027448519) (lf 14027448519)) (node (lf 8389566565) (lf 8191291202118238208026) (lf 8389566565) (lf 8389566565))) (node (node (lf 114358941237384) (lf 1116999920441557020) (lf 114358941237384) (lf 114358941237384)) (node (lf 9002857885867424759956) (lf 1008922874427998292) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255893) (lf 936852088599216188) (lf 15101255893) (lf 15101255893)) (lf 139104597409980)) (node (node (lf 12416393365) (lf 116561320181844) (lf 12416393365) (lf 12416393365)) (node (lf 68723570810909) (lf 1080989265364287516) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321425) (lf 6936669400828223897608) (lf 15101321425) (lf 15101321425)) (lf 3490079)) (node (node (lf 15100797073) (lf 1026926277485690944) (lf 15100797073) (lf 15100797073)) (node (lf 11953868501719538221060) (lf 1135009369000837178) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 893035) (lf 8191237152325639897102) (lf 893035) (lf 893035)) (lf 3178845))) (node (node (node (lf 9597689991) (lf 136349106659448) (lf 9597689991) (lf 9597689991)) (node (lf 163834346553390) (lf 138554572365948) (lf 163834346553390) (lf 163834346553390)) (node (lf 184724396580936) (lf 999897533097164814) (lf 184724396580936) (lf 184724396580936)) (node (lf 991351) (lf 8191291207615796346916) (lf 991351) (lf 991351))) (node (node (lf 46730922074131) (lf 954870333990141982) (lf 46730922074131) (lf 46730922074131)) (node (lf 2023615) (lf 1008900884732313624) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 936856482619195460) (lf 1794139) (lf 1794139)) (lf 70926889590881)) (node (node (lf 8043618172539877081226) (lf 107214061240366) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472877) (lf 9150593959243499175976) (lf 139101174472877) (lf 139101174472877)) (node (lf 13134568224772871192612) (lf 8191201120230085984264) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3473717)) (node (node (lf 1008911880251703440) (lf 125357412614216) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 98531217821732469624815622) (lf 9372062987713613070400) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091565) (lf 7305604288900155785236) (lf 139104396091565) (lf 139104396091565)) (lf 3539301)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 1135023667417153620) (lf 99517413499043) (lf 99517413499043)) (node (lf 876635) (lf 1135043461646352504) (lf 876635) (lf 876635)) (node (lf 1144046262452601006) (lf 882786899415564308) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 756688309476966532) (lf 1026904287253135384) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 20401618990) (lf 98967590404148) (lf 20401618990) (lf 20401618990)) (node (lf 5704933397) (lf 806234503587856410) (lf 5704933397) (lf 5704933397)) (node (lf 8523833403) (lf 1062952874743267388) (lf 8523833403) (lf 8523833403))) (node (node (lf 2080579607) (lf 864783496760524840) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 864785696924631068) (lf 16711688377) (lf 16711688377)) (node (lf 1567320846489042972) (lf 1112511167710609488) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 3326217)) (node (node (lf 52228882882575) (lf 1026919680415924276) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953575583) (lf 1008911881190768704) (lf 12953575583) (lf 12953575583)) (node (lf 1612353544697692198) (lf 6936642382528994508814) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3195205))) (node (node (node (lf 1597603) (lf 86871083409438) (lf 1597603) (lf 1597603)) (node (lf 3154436131) (lf 1026943873429831776) (lf 3154436131) (lf 3154436131)) (node (lf 8634058124478226382986) (lf 882803942382665736) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2056439) (lf 7305757414586021543962) (lf 2056439) (lf 2056439))) (node (node (lf 96216999387271) (lf 878300893853155356) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568007182266614972436) (lf 864793392700719162) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104422856248672278) (lf 936847139790258212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889492541) (lf 1062958372301406278) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1261038683667218440) (lf 1144006673658003496) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1126003273486450842) (lf 864776895194464284) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161194654) (lf 8190993954647226564616) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3408153)) (node (node (lf 122608365592731) (lf 1116999922454822970) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953559225) (lf 138554572636284) (lf 12953559225) (lf 12953559225)) (node (lf 16175112361) (lf 7674584203072756809742) (lf 16175112361) (lf 16175112361)) (lf 3178833))) (node (node (node (lf 13221666949) (lf 116557897359444) (lf 13221666949) (lf 13221666949)) (node (lf 10920724715757726105608) (lf 1135032459752079460) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14966972615) (lf 806234502782550030) (lf 14966972615) (lf 14966972615)) (node (lf 7852433461) (lf 7305757420083579682852) (lf 7852433461) (lf 7852433461))) (node (node (lf 5570207763) (lf 1144021518205829148) (lf 5570207763) (lf 5570207763)) (node (lf 319511) (lf 131956428898400) (lf 319511) (lf 319511)) (node (lf 15101255833) (lf 999902483382517820) (lf 15101255833) (lf 15101255833)) (lf 14093889002893308837950)) (node (node (lf 32437673631771) (lf 125357413204068) (lf 32437673631771) (lf 32437673631771)) (node (lf 11658900736126696718364) (lf 9298275991627431346204) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 6778806307) (lf 8191047997842755108872) (lf 6778806307) (lf 6778806307)) (lf 3375401)) (node (node (lf 15100780697) (lf 131954281373760) (lf 15100780697) (lf 15100780697)) (node (lf 125908377182341) (lf 131954280824896) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906726115) (lf 8191246159524894654478) (lf 15906726115) (lf 15906726115)) (lf 3342685))) (node (node (node (lf 10134610055) (lf 139647641542782) (lf 10134610055) (lf 10134610055)) (node (lf 15839109284) (lf 1135043458626453624) (lf 15839109284) (lf 15839109284)) (node (lf 1080987069898670284) (lf 693635709898276884) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2040055) (lf 999889285820432420) (lf 2040055) (lf 2040055))) (node (node (lf 46732801187861) (lf 1008913529518686238) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 8265006119719660945432) (lf 1515577) (lf 1515577)) (node (lf 745499) (lf 1062957276212330564) (lf 745499) (lf 745499)) (lf 14167680482238421467200)) (node (node (lf 4093878299) (lf 1026916381881040942) (lf 4093878299) (lf 4093878299)) (node (lf 139100905971869) (lf 9298275998224501112872) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789637) (lf 7674728314962298044424) (lf 15369789637) (lf 15369789637)) (lf 3408183)) (node (node (lf 319523) (lf 16107724872) (lf 319523) (lf 319523)) (node (lf 1035941177349128326) (lf 1135030259721961544) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9298240007368016167084) (lf 693635715065659412) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 1008923977362178134) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794253) (lf 135799215906830) (lf 1794253) (lf 1794253)) (node (lf 16175177937) (lf 891794098670321684) (lf 16175177937) (lf 16175177937))) (node (node (lf 1269899) (lf 131954482806808) (lf 1269899) (lf 1269899)) (node (lf 483379) (lf 125355869470820) (lf 483379) (lf 483379)) (node (lf 7852433429) (lf 936833390257528858) (lf 7852433429) (lf 7852433429)) (node (lf 16980599003) (lf 891820486949388356) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838725143) (lf 954870334661230632) (lf 5838725143) (lf 5838725143)) (node (lf 1531963) (lf 131952939335708) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 1112518864292118608) (lf 69825498701911) (lf 69825498701911)) (lf 3260685)) (node (node (lf 10671579279) (lf 1116999922052169780) (lf 10671579279) (lf 10671579279)) (node (lf 17114325179) (lf 1144019870012129344) (lf 17114325179) (lf 17114325179)) (node (lf 1892551) (lf 8191020979543525720078) (lf 1892551) (lf 1892551)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 11543904395) (lf 2483101701) (lf 2483101701)) (node (lf 11745419427) (lf 1117015862219309152) (lf 11745419427) (lf 11745419427)) (node (lf 129756332400836) (lf 1112497968739041288) (lf 129756332400836) (lf 129756332400836)) (node (lf 1859763) (lf 846761400931418138) (lf 1859763) (lf 1859763))) (node (node (lf 7600770206283894702214) (lf 954870333855924252) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702591025317) (lf 105562780532800) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134471) (lf 1062947929356861476) (lf 14430134471) (lf 14430134471)) (lf 114852675792889672658419772)) (node (node (lf 10268893333) (lf 107214464712756) (lf 10268893333) (lf 10268893333)) (node (lf 35738222026781) (lf 9371810766343270563868) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 6051198663690790535176) (lf 1843297) (lf 1843297)) (lf 3522841)) (node (node (lf 10671595673) (lf 105562444988480) (lf 10671595673) (lf 10671595673)) (node (lf 680003) (lf 1144052855360962684) (lf 680003) (lf 680003)) (node (lf 1117024664420122792) (lf 7231970431693979353102) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3342673))) (node (node (node (lf 1006706695) (lf 123154967126112) (lf 1006706695) (lf 1006706695)) (node (lf 12416524453) (lf 131956831969382) (lf 12416524453) (lf 12416524453)) (node (lf 14966972559) (lf 891811142040076302) (lf 14966972559) (lf 14966972559)) (node (lf 16712114357) (lf 7674728330355460833316) (lf 16712114357) (lf 16712114357))) (node (node (lf 10134659219) (lf 107213927727134) (lf 10134659219) (lf 10134659219)) (node (lf 1515687) (lf 138554572406908) (lf 1515687) (lf 1515687)) (node (lf 16711852185) (lf 103366106546236) (lf 16711852185) (lf 16711852185)) (lf 17114587327)) (node (node (lf 10404369013426366930962) (lf 136352529481848) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103916399665325) (lf 131952939352094) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876069) (lf 7305649318299359805448) (lf 1876069) (lf 1876069)) (lf 3309867)) (node (node (lf 12953264273) (lf 1135012668542779456) (lf 12953264273) (lf 12953264273)) (node (lf 1026937276495052932) (lf 1080987068756918336) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 8707800029585975410702) (lf 1941613) (lf 1941613)) (lf 3342687))) (node (node (node (lf 13356032135) (lf 878294296514854936) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 1144052856904466556) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 882803943187972116) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2039929) (lf 8191237177614407335996) (lf 2039929) (lf 2039929))) (node (node (lf 99516339658901) (lf 131951999672350) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543145) (lf 9298167903037351002136) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 936857586157355078) (lf 14967070875) (lf 14967070875)) (lf 3227907)) (node (node (lf 237589) (lf 1135002772938129454) (lf 237589) (lf 237589)) (node (lf 9298023808194401632412) (lf 837765199745728558) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16443613413) (lf 7674737322161552801800) (lf 16443613413) (lf 16443613413)) (lf 3359035)) (node (node (lf 1017911383462019235) (lf 138551552344136) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 40136939708425) (lf 1135039061720793172) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007367613317292) (lf 7674584206371291693076) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3309933))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (node (lf 10773132748219717271556) (lf 1026937272601968724) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1477224663142154248) (lf 1117024664016584800) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 17114734799) (lf 8191201126827155750932) (lf 17114734799) (lf 17114734799))) (node (node (lf 9740205143286557491204) (lf 878307490654584856) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228243471) (lf 954848892573876252) (lf 4228243471) (lf 4228243471)) (node (lf 14430150867) (lf 936847138716516372) (lf 14430150867) (lf 14430150867)) (node (lf 16712114361) (lf 8707755018878469062716) (lf 16712114361) (lf 16712114361))) (node (node (lf 7822122132367603810436) (lf 1144001176099864606) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639513) (lf 774711505353768988) (lf 8120639513) (lf 8120639513)) (node (lf 8389353501) (lf 1112518863621029958) (lf 8389353501) (lf 8389353501)) (lf 3416479)) (node (node (lf 103914386186389) (lf 878307492533633076) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523358271) (lf 131953476337716) (lf 8523358271) (lf 8523358271)) (node (lf 15369543845) (lf 8707800026287440527368) (lf 15369543845) (lf 15369543845)) (lf 3309885))) (node (node (node (lf 1335431) (lf 3211649) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 1117010364661170262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925327) (lf 693629112828510216) (lf 1925327) (lf 1925327)) (node (lf 811091) (lf 6936714446720102334490) (lf 811091) (lf 811091))) (node (node (lf 1171471) (lf 1143997877564981272) (lf 1171471) (lf 1171471)) (node (lf 1466531) (lf 837765197866680366) (lf 1466531) (lf 1466531)) (node (lf 117112149942421) (lf 84670985691162) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846250171) (lf 999906878006476868) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 1026927928699289640) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 9150368772665060474908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862875) (lf 5460875831733246869512) (lf 140202833862875) (lf 140202833862875)) (lf 3244303)) (node (node (lf 12819095695) (lf 878307492936286266) (lf 12819095695) (lf 12819095695)) (node (lf 1581121) (lf 1135023665873649748) (lf 1581121) (lf 1581121)) (node (lf 16175128805) (lf 7231817309306648477710) (lf 16175128805) (lf 16175128805)) (lf 3490121))) (node (node (node (lf 2483200005) (lf 98965711314996) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 1144037463741677664) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989319) (lf 1062947927477813256) (lf 6375989319) (lf 6375989319)) (node (lf 8121131109) (lf 8191246166121964421146) (lf 8121131109) (lf 8121131109))) (node (node (lf 114908697059465) (lf 131951865454620) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322458773) (lf 126453501706312) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976631495) (lf 891816092325429308) (lf 122609976631495) (lf 122609976631495)) (lf 139105000128700)) (node (node (lf 1253525) (lf 11543863368) (lf 1253525) (lf 1253525)) (node (lf 35738221977629) (lf 9150593952646429409308) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585337444088922192) (lf 8707529810309797806088) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3326235)) (node (node (lf 12953313433) (lf 963877535526600768) (lf 12953313433) (lf 12953313433)) (node (lf 1859779) (lf 1080987067951611956) (lf 1859779) (lf 1859779)) (node (lf 1925227) (lf 846754803861651470) (lf 1925227) (lf 1925227)) (lf 3473751))) (node (node (node (lf 4764852231) (lf 126456924602470) (lf 4764852231) (lf 4764852231)) (node (lf 7181131811) (lf 1144040762276560998) (lf 7181131811) (lf 7181131811)) (node (lf 1513262256791076936) (lf 936826795805245454) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443547829) (lf 8191246171619522560036) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161240211) (lf 878307491057238046) (lf 14161240211) (lf 14161240211)) (node (lf 1466519) (lf 8264843990133075312664) (lf 1466519) (lf 1466519)) (node (lf 136353804877976) (lf 1112497972765573188) (lf 136353804877976) (lf 136353804877976)) (lf 70927023808609)) (node (node (lf 8043492070650799079562) (lf 810743599766863918) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557138589) (lf 8265006128515753967656) (lf 106115557138589) (lf 106115557138589)) (node (lf 64328208785445) (lf 7231970428395444469768) (lf 64328208785445) (lf 64328208785445)) (lf 3309873)) (node (node (lf 1008893188419813520) (lf 117660831105096) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 98531217821735768226848834) (lf 1135039060378615872) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 200119438647396) (lf 6051225691885624573972) (lf 200119438647396) (lf 200119438647396)) (lf 3375461)))) (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 10773348927599102173188) (lf 131955624009812) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 876623) (lf 9372063005305799114848) (lf 876623) (lf 876623)) (node (lf 1144046262452797646) (lf 7674728321559367811092) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 6198790635083801870468) (lf 954870333587488792) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4362461225) (lf 783718703803252776) (lf 4362461225) (lf 4362461225)) (node (lf 8043744303020015894674) (lf 1112518860265586708) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615723) (lf 936852085176664124) (lf 8389615723) (lf 8389615723))) (node (node (lf 7822230220957885309060) (lf 783718703467708456) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622837) (lf 9150341751067296202780) (lf 16711622837) (lf 16711622837)) (node (lf 8389304349) (lf 135802974634054) (lf 8389304349) (lf 8389304349)) (lf 3178761)) (node (node (lf 17044242358287) (lf 963869285632622644) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 864793394579767354) (lf 4228243487) (lf 4228243487)) (node (lf 9003074083391570215076) (lf 1062924287440945160) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522881))) (node (node (node (lf 1597579) (lf 107212585435160) (lf 1597579) (lf 1597579)) (node (lf 2751782947) (lf 1144031962425442390) (lf 2751782947) (lf 2751782947)) (node (lf 1925339) (lf 846751500763291656) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 8707601877799440515098) (lf 2007267) (lf 2007267))) (node (node (lf 1216014783430647814) (lf 94568470110236) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 33538661720085) (lf 98965710766132) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470204565) (lf 882803944261713956) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615725) (lf 936857582734803014) (lf 8389615725) (lf 8389615725))) (node (node (lf 1261021641035644936) (lf 1116999921246863400) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 855787295844221082) (lf 1080962877084827676) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699579551) (lf 7231763262812585050120) (lf 140202699579551) (lf 140202699579551)) (lf 3227925)) (node (node (lf 122606218076311) (lf 1026922978950807610) (lf 122606218076311) (lf 122606218076311)) (node (lf 8657575993) (lf 1135030262943416416) (lf 8657575993) (lf 8657575993)) (node (lf 16175128745) (lf 693632416530776078) (lf 16175128745) (lf 16175128745)) (lf 3260747))) (node (node (node (lf 11074084997) (lf 107215269789760) (lf 11074084997) (lf 11074084997)) (node (lf 3825541157) (lf 131956697751652) (lf 3825541157) (lf 3825541157)) (node (lf 14966989007) (lf 806225706689396750) (lf 14966989007) (lf 14966989007)) (node (lf 8389566517) (lf 8707800036183045177370) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 1134992877333479452) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 1135023663994601556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711868629) (lf 936852084572684348) (lf 16711868629) (lf 16711868629)) (lf 2089087)) (node (node (lf 12416393353) (lf 123156846174304) (lf 12416393353) (lf 12416393353)) (node (lf 11658630518499585720348) (lf 1117024659453181980) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1843409) (lf 7231817306008113594376) (lf 1843409) (lf 1843409)) (lf 3522847)) (node (node (lf 15101075615) (lf 1026927930309902400) (lf 15101075615) (lf 15101075615)) (node (lf 11953940559313576148996) (lf 1080987068354265146) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 876643) (lf 8707745986390446866446) (lf 876643) (lf 876643)) (lf 3195229))) (node (node (node (lf 10134560903) (lf 136352529252472) (lf 10134560903) (lf 10134560903)) (node (lf 163834346553378) (lf 138554572824700) (lf 163834346553378) (lf 163834346553378)) (node (lf 123709085556881) (lf 1062947927880466446) (lf 123709085556881) (lf 123709085556881)) (node (lf 1040503) (lf 8707800041680603316260) (lf 1040503) (lf 1040503))) (node (node (lf 29139004497941) (lf 963857191004717086) (lf 29139004497941) (lf 29139004497941)) (node (lf 1368215) (lf 131952939302936) (lf 1368215) (lf 1368215)) (node (lf 778331) (lf 1112503470323793988) (lf 778331) (lf 778331)) (lf 70926889590849)) (node (node (lf 1286173) (lf 954870335063883822) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 9298167911833444024360) (lf 139101174472861) (lf 139101174472861)) (node (lf 13134604253569890156580) (lf 8707709954294892953608) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3506485)) (node (node (lf 1008911880117485712) (lf 126453166161992) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 98531217821735768159698950) (lf 9372081002112122585152) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127590573) (lf 7674539170375017906196) (lf 139104127590573) (lf 139104127590573)) (lf 3359079)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 1144030862913814612) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486246157188972610) (lf 1144050660901109880) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1144046262184165550) (lf 7674737328758622568468) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 756688309946753158) (lf 1026927927625547800) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 20401618984) (lf 102266125287482) (lf 20401618984) (lf 20401618984)) (node (lf 46734814781461) (lf 846761396367941658) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255266875) (lf 7674737355146901635140) (lf 8255266875) (lf 8255266875))) (node (node (lf 1677910023) (lf 878307491728326696) (lf 1677910023) (lf 1677910023)) (node (lf 12416524441) (lf 94568469561372) (lf 12416524441) (lf 12416524441)) (node (lf 1567320846086340636) (lf 1062963868517138483) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 3178765)) (node (node (lf 10551960982613777399830) (lf 1026927929504596020) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 131954281644096) (lf 17114341567) (lf 17114341567)) (node (lf 13208400238163494748198) (lf 7231790287708884205582) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 107212988088350) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6912598055) (lf 1035951072684589152) (lf 6912598055) (lf 6912598055)) (node (lf 14027432133) (lf 1112496869227397128) (lf 14027432133) (lf 14027432133)) (node (lf 2056419) (lf 7674692296060883664922) (lf 2056419) (lf 2056419))) (node (node (lf 96217938927759) (lf 864776899690758172) (lf 96217938927759) (lf 96217938927759)) (node (lf 103916265447589) (lf 102264245649466) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419007622332438) (lf 1112503468176310308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8658067517) (lf 8707863116264642429008) (lf 8658067517) (lf 8658067517))) (node (node (lf 1261038683667202056) (lf 1144021519011135528) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1126004372998078618) (lf 1080969474154692636) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161129118) (lf 8707502788712033533960) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3424537)) (node (node (lf 122606218043535) (lf 1135009370007896122) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115624304824) (lf 139654084264062) (lf 106115624304824) (lf 106115624304824)) (node (lf 16711983273) (lf 8191093037137563779086) (lf 16711983273) (lf 16711983273)) (lf 3211601))) (node (node (node (lf 13221798021) (lf 116561319952468) (lf 13221798021) (lf 13221798021)) (node (lf 11342766245) (lf 1135032463510175844) (lf 11342766245) (lf 11342766245)) (node (lf 1695943) (lf 846754799298174990) (lf 1695943) (lf 1695943)) (node (lf 16980582645) (lf 7674692301558441803812) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812127763) (lf 756691608145297438) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123072213014) (lf 1135030261064368224) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868569) (lf 1112511166368432188) (lf 16711868569) (lf 16711868569)) (lf 17114816735)) (node (node (lf 50031738724379) (lf 16107536523) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557187765) (lf 9372062967922403770396) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504023779) (lf 8707556831907562078216) (lf 15504023779) (lf 15504023779)) (lf 3457321)) (node (node (lf 12953297041) (lf 131954483134528) (lf 12953297041) (lf 12953297041)) (node (lf 1026937276964839618) (lf 1135012667535720512) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16846266603) (lf 8707754993589701623822) (lf 16846266603) (lf 16846266603)) (lf 3162463))) (node (node (node (lf 11208351879) (lf 139651064135806) (lf 11208351879) (lf 11208351879)) (node (lf 15839232173) (lf 1144050654123114616) (lf 15839232173) (lf 15839232173)) (node (lf 1008921229322190992) (lf 806229005626982420) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2089207) (lf 1062939680603734052) (lf 2089207) (lf 2089207))) (node (node (lf 83418980732527781374738436) (lf 1026907585788018718) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543157) (lf 9298023787849274884120) (lf 4362543157) (lf 4362543157)) (node (lf 6376087579) (lf 1112518863486812228) (lf 6376087579) (lf 6376087579)) (lf 14167680482238421270592)) (node (node (lf 237595) (lf 131953073414190) (lf 237595) (lf 237595)) (node (lf 139100905906333) (lf 9372062974519473537064) (lf 139100905906333) (lf 139100905906333)) (node (lf 15369789605) (lf 8191237149027105013768) (lf 15369789605) (lf 15369789605)) (lf 3424567)) (node (node (lf 811043) (lf 136348770959432) (lf 811043) (lf 811043)) (node (lf 1035945575395639430) (lf 1144037459110920264) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8855504637150434525356) (lf 6936714443421567451156) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 1026938372113596502) (lf 99517413499013) (lf 99517413499013)) (node (lf 1925325) (lf 107764152983620) (lf 1925325) (lf 1925325)) (node (lf 1974481) (lf 8191291198819703324692) (lf 1974481) (lf 1974481))) (node (node (lf 17985404932) (lf 1116976279800709144) (lf 17985404932) (lf 17985404932)) (node (lf 417827) (lf 16107536528) (lf 417827) (lf 417827)) (node (lf 64327135043605) (lf 936847139119169562) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980598971) (lf 8191291225207982391364) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671546515) (lf 963877533915988008) (lf 10671546515) (lf 10671546515)) (node (lf 67624193466427) (lf 1116987276057837596) (lf 67624193466427) (lf 67624193466427)) (node (lf 53332690001951) (lf 114361222824016) (lf 53332690001951) (lf 53332690001951)) (lf 3293453)) (node (node (lf 12819095707) (lf 1135006071473012788) (lf 12819095707) (lf 12819095707)) (node (lf 12819226783) (lf 123156845822024) (lf 12819226783) (lf 12819226783)) (node (lf 1892519) (lf 8707529813608332689422) (lf 1892519) (lf 1892519)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 11543904323) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 1117015865977405536) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 936847137911209992) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 7305793443383040573466) (lf 1728691) (lf 1728691))) (node (node (lf 7600842263877932630150) (lf 1008892087766876188) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702591025301) (lf 131954281414720) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134423) (lf 1112518861339328548) (lf 14430134423) (lf 14430134423)) (lf 139105067180221)) (node (node (lf 10268893321) (lf 107214867365946) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311931) (lf 1008892084880998428) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338129) (lf 7231790284410349322248) (lf 6510338129) (lf 6510338129)) (lf 3162395)) (node (node (lf 10671595665) (lf 107215269199936) (lf 10671595665) (lf 10671595665)) (node (lf 811075) (lf 837768491569725492) (lf 811075) (lf 811075)) (node (lf 131956832239784) (lf 7305757407988951777294) (lf 131956832239784) (lf 131956832239784)) (lf 3227987))) (node (node (node (lf 1543577607) (lf 123158389719136) (lf 1543577607) (lf 1543577607)) (node (lf 11342749833) (lf 1117019160754192486) (lf 11342749833) (lf 11342749833)) (node (lf 1695887) (lf 891790799531458574) (lf 1695887) (lf 1695887)) (node (lf 16980549861) (lf 8191237164420267802660) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 783713205909569566) (lf 10403094675) (lf 10403094675)) (node (lf 1515671) (lf 139654084034686) (lf 1515671) (lf 1515671)) (node (lf 16711950489) (lf 135802303545404) (lf 16711950489) (lf 16711950489)) (lf 1148555360443547838)) (node (node (lf 10404369013426501148690) (lf 138550008963196) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139100906021045) (lf 1144008873956327454) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930162520133) (lf 7674584199774221926408) (lf 59930162520133) (lf 59930162520133)) (lf 3326251)) (node (node (lf 15100747921) (lf 1135014321366990912) (lf 15100747921) (lf 15100747921)) (node (lf 8412670172895966150788) (lf 9150593972437638709312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792478821) (lf 936826796409225230) (lf 68726792478821) (lf 68726792478821)) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 94568201674776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 385063) (lf 94568201715736) (lf 385063) (lf 385063)) (node (lf 1080987069898653840) (lf 891794094777851924) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 13872528070710259515448) (lf 8707746011679214305340) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117110136316053) (lf 131954482855966) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543129) (lf 9371954879332323426328) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 936857582130823238) (lf 14698569883) (lf 14698569883)) (lf 3252619)) (node (node (lf 4093878293) (lf 1135014320159031342) (lf 4093878293) (lf 4093878293)) (node (lf 9298010295745849426076) (lf 95669054930990) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15906676933) (lf 8191246156226359771144) (lf 15906676933) (lf 15906676933)) (lf 3440955)) (node (node (lf 1351717) (lf 139647305891912) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 1144046260975550548) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114734827) (lf 8707601874500905631764) (lf 17114734827) (lf 17114734827)) (lf 3342701))))) (node (node (node (node (node (lf 286725) (lf 3473779) (lf 286725) (lf 286725)) (node (lf 10773348927599102173218) (lf 1026937276360065108) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1477224663142137864) (lf 1135039062526099552) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 17114734767) (lf 8707709960891962720276) (lf 17114734767) (lf 17114734767))) (node (node (lf 9740205152082650513412) (lf 83572212432920) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745419407) (lf 1008892088102420508) (lf 11745419407) (lf 11745419407)) (node (lf 14698586323) (lf 936830094340128788) (lf 14698586323) (lf 14698586323)) (node (lf 2039993) (lf 891816088902877244) (lf 2039993) (lf 2039993))) (node (node (lf 7822230220957885309074) (lf 1144021518340046878) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526453) (lf 7084306414808068325404) (lf 12953526453) (lf 12953526453)) (node (lf 8389402709) (lf 108860241657907) (lf 8389402709) (lf 8389402709)) (lf 3514795)) (node (node (lf 12684861589) (lf 107214463893556) (lf 12684861589) (lf 12684861589)) (node (lf 4228341807) (lf 1116991675178090548) (lf 4228341807) (lf 4228341807)) (node (lf 134706081079493) (lf 936823497874341896) (lf 134706081079493) (lf 134706081079493)) (lf 3350935))) (node (node (node (lf 1597575) (lf 3309953) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 1117010368419266646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695883) (lf 806229004821676040) (lf 1695883) (lf 1695883)) (node (lf 111830139851395718072385586) (lf 7231862351899992031258) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 25840603750407) (lf 1144021517937393688) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466515) (lf 1026916382216585262) (lf 1466515) (lf 1466515)) (node (lf 16443416773) (lf 84670986248218) (lf 16443416773) (lf 16443416773)) (node (lf 16846119099) (lf 1062957272789778500) (lf 16846119099) (lf 16846119099))) (node (node (lf 7895918115861830975622) (lf 1035920282600914984) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105016045559963) (lf 9297942725255005323292) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862871) (lf 5682236760618164142088) (lf 140202833862871) (lf 140202833862871)) (lf 3260687)) (node (node (lf 14966579343) (lf 107214866546746) (lf 14966579343) (lf 14966579343)) (node (lf 4362592317) (lf 1144030865128407124) (lf 4362592317) (lf 4362592317)) (node (lf 16711999717) (lf 7305604285601620901902) (lf 16711999717) (lf 16711999717)) (lf 3539273))) (node (node (node (lf 4630683653) (lf 107214464483380) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 1035953267949748324) (lf 1384489) (lf 1384489)) (node (lf 5302181903) (lf 1112518859460280328) (lf 5302181903) (lf 5302181903)) (node (lf 8121131093) (lf 8707755000186771390490) (lf 8121131093) (lf 8121131093))) (node (node (lf 14026940559) (lf 131954482839580) (lf 14026940559) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 16107307080) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976631447) (lf 1112497972228702268) (lf 122609976631447) (lf 122609976631447)) (lf 139105000063164)) (node (node (lf 101715094446217) (lf 13087637576) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723839311925) (lf 9298167905236374257692) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101321425) (lf 666607520231620616) (lf 15101321425) (lf 15101321425)) (lf 3359007)) (node (node (lf 15100797081) (lf 1008911878976176192) (lf 15100797081) (lf 15100797081)) (node (lf 1613893) (lf 1135039059573309492) (lf 1613893) (lf 1613893)) (node (lf 7315742819) (lf 7305793436785970806798) (lf 7315742819) (lf 7315742819)) (lf 3490135))) (node (node (node (lf 4764917767) (lf 16107307147) (lf 4764917767) (lf 4764917767)) (node (lf 163831125229602) (lf 136355549110392) (lf 163831125229602) (lf 163831125229602)) (node (lf 184723389923400) (lf 1112503466699915278) (lf 184723389923400) (lf 184723389923400)) (node (lf 16443416757) (lf 8707755005684329529380) (lf 16443416757) (lf 16443416757))) (node (node (lf 1220629) (lf 86870747316254) (lf 1220629) (lf 1220629)) (node (lf 1564839) (lf 1080949682676662296) (lf 1564839) (lf 1564839)) (node (lf 136354475983000) (lf 936856480001851443) (lf 136354475983000) (lf 136354475983000)) (lf 70927023808577)) (node (node (lf 8043618172539944263818) (lf 878307492130979886) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139101174472885) (lf 9298023796645367906344) (lf 139101174472885) (lf 139101174472885)) (node (lf 13134604257418382426180) (lf 7305757404690416893960) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375413)) (node (node (lf 1008911880251736216) (lf 123158389325896) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 98530627489893313900199942) (lf 1144046259633373248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091621) (lf 6936669407425293664276) (lf 139104396091621) (lf 139104396091621)) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 1117009265149542484) (lf 95119098552483) (lf 95119098552483)) (node (lf 745539) (lf 9372081019704308629600) (lf 745539) (lf 745539)) (node (lf 1144046262452797614) (lf 8191237155624174780436) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 684626317392527492) (lf 1008889888743620632) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 167130062766120) (lf 92368640999464) (lf 167130062766120) (lf 167130062766120)) (node (lf 1744981) (lf 81372450807828) (lf 1744981) (lf 1744981)) (node (lf 8389615707) (lf 8707863105269526151228) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 810740301231980584) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 9297915703657241051164) (lf 12953526441) (lf 12953526441)) (node (lf 1567320846489043028) (lf 999913472794427443) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 3211529)) (node (node (lf 34636696870927) (lf 1008905281906409524) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575611) (lf 1135009372222488634) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 5682263785514463297550) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 1335443) (lf 85771571781660) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 1144031966183538774) (lf 3154452519) (lf 3154452519)) (node (lf 1794187) (lf 846775145363636232) (lf 1794187) (lf 1794187)) (node (lf 2007251) (lf 738675009874329626) (lf 2007251) (lf 2007251))) (node (node (lf 1216014783430770703) (lf 107213927710748) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 93091568025198314593337380) (lf 131953476108340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098995421161226388) (lf 1112496871106445348) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8658067573) (lf 8707863110767084290118) (lf 8658067573) (lf 8658067573))) (node (node (lf 1261038683667218452) (lf 1134999474403246120) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1126004373065261234) (lf 9297969746852769595420) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161194702) (lf 7305550239107557474312) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3277077)) (node (node (lf 105014032031887) (lf 131953878720570) (lf 105014032031887) (lf 105014032031887)) (node (lf 11806492703664705601592) (lf 1144037462198173792) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16711999657) (lf 7231862345302922264590) (lf 16711999657) (lf 16711999657)) (lf 3293515))) (node (node (node (lf 13221568645) (lf 9664815176) (lf 13221568645) (lf 13221568645)) (node (lf 2751766537) (lf 1117018061242564708) (lf 2751766537) (lf 2751766537)) (node (lf 1712335) (lf 693632411363393550) (lf 1712335) (lf 1712335)) (node (lf 7852564565) (lf 936833393478991898) (lf 7852564565) (lf 7852564565))) (node (node (lf 1543675923) (lf 1135014318951071772) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 1135024763506229334) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150809) (lf 1112503469786923068) (lf 14430150809) (lf 14430150809)) (lf 70927023595583)) (node (node (lf 1253513) (lf 123158389948512) (lf 1253513) (lf 1253513)) (node (lf 11658900736126696767516) (lf 1135039057962696732) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 6913040483) (lf 7305604282303086018568) (lf 6913040483) (lf 6913040483)) (lf 3227941)) (node (node (lf 10537345169) (lf 1035933476740448320) (lf 10537345169) (lf 10537345169)) (node (lf 11953940565910645915652) (lf 954868679756546112) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1007723) (lf 882783600880680974) (lf 1007723) (lf 1007723)) (lf 3277149))) (node (node (node (lf 11208302727) (lf 138548129915004) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884133) (lf 139654083993726) (lf 130304812884133) (lf 130304812884133)) (node (lf 132505178579089) (lf 78073915924494) (lf 132505178579089) (lf 132505178579089)) (node (lf 974951) (lf 936838891037130788) (lf 974951) (lf 974951))) (node (node (lf 46731190542357) (lf 963877533244899358) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023591) (lf 1144008873553674264) (lf 2023591) (lf 2023591)) (node (lf 745555) (lf 999906881429028932) (lf 745555) (lf 745555)) (lf 70926889394241)) (node (node (lf 1946378261) (lf 1008901983371526190) (lf 1946378261) (lf 1946378261)) (node (lf 103915996946589) (lf 9371954888128416448552) (lf 103915996946589) (lf 103915996946589)) (node (lf 13134604257418382180388) (lf 846751505326768136) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3522869)) (node (node (lf 1335331) (lf 126456924258376) (lf 1335331) (lf 1335331)) (node (lf 1035945575865442498) (lf 1035951066443415624) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104127393965) (lf 8191048004439824875540) (lf 139104127393965) (lf 139104127393965)) (lf 3408231)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 1144030866671910996) (lf 95119098552453) (lf 95119098552453)) (node (lf 1695949) (lf 1144052859924365436) (lf 1695949) (lf 1695949)) (node (lf 1144042963649282222) (lf 8191246162823429537812) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 756688309946753156) (lf 1035911486507892760) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1466419) (lf 11543904328) (lf 1466419) (lf 1466419)) (node (lf 7852433477) (lf 882803943590625306) (lf 7852433477) (lf 7852433477)) (node (lf 17114833147) (lf 8191246189211708604484) (lf 17114833147) (lf 17114833147))) (node (node (lf 5838675991) (lf 107213658587176) (lf 5838675991) (lf 5838675991)) (node (lf 16711622825) (lf 954857689472204828) (lf 16711622825) (lf 16711622825)) (node (lf 1567320846488993820) (lf 1062963873282097232) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 3195149)) (node (node (lf 10551960982613777367054) (lf 131953476067380) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819325103) (lf 1116998272247857216) (lf 12819325103) (lf 12819325103)) (node (lf 1892579) (lf 7305577264003856629774) (lf 1892579) (lf 1892579)) (lf 3260741))) (node (node (node (lf 1089541) (lf 92368641548328) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 131956428857440) (lf 11745435815) (lf 11745435815)) (node (lf 15906513101) (lf 891787497708085256) (lf 15906513101) (lf 15906513101)) (node (lf 2056403) (lf 8191201130125690634266) (lf 2056403) (lf 2056403))) (node (node (lf 96217938911367) (lf 878307490923020316) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447573) (lf 131953878761530) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248573974) (lf 999897534573559844) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566573) (lf 999913475076243536) (lf 8389566573) (lf 8389566573))) (node (node (lf 10268893333) (lf 95669055479854) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 9150449837458353291292) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 639585922467348488) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3473689)) (node (node (lf 122608365592719) (lf 1135014320964337722) (lf 122608365592719) (lf 122608365592719)) (node (lf 565315) (lf 1135043457082949752) (lf 565315) (lf 565315)) (node (lf 16712081577) (lf 8707601871202370748430) (lf 16712081577) (lf 16712081577)) (lf 3244369))) (node (node (node (lf 882795696851320965) (lf 117657408987222) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 11342766217) (lf 1144039659006836836) (lf 11342766217) (lf 11342766217)) (node (lf 13893165199) (lf 882803942785318926) (lf 13893165199) (lf 13893165199)) (node (lf 16712114405) (lf 846766898489557028) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570256915) (lf 878294296917508126) (lf 5570256915) (lf 5570256915)) (node (lf 1515699) (lf 1135032460087623780) (lf 1515699) (lf 1515699)) (node (lf 16711950549) (lf 1062952878165819452) (lf 16711950549) (lf 16711950549)) (lf 17114816703)) (node (node (lf 10404368998033204142098) (lf 16107724972) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557187757) (lf 9372080982320913285148) (lf 106115557187757) (lf 106115557187757)) (node (lf 15504007331) (lf 693629117995892744) (lf 15504007331) (lf 15504007331)) (lf 3162411)) (node (node (lf 15100780689) (lf 1116998270033264704) (lf 15100780689) (lf 15100780689)) (node (lf 954875284410613892) (lf 1144019866924679232) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925347) (lf 891790800135438350) (lf 1925347) (lf 1925347)) (lf 3277151))) (node (node (node (lf 13355835527) (lf 878287699444989976) (lf 13355835527) (lf 13355835527)) (node (lf 129754989961380) (lf 1144050657881211000) (lf 129754989961380) (lf 129754989961380)) (node (lf 1080978823360118928) (lf 806234503185203220) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023655) (lf 7305793462074738245692) (lf 2023655) (lf 2023655))) (node (node (lf 83418980840616371454885892) (lf 1026927928028200990) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825639449) (lf 9371810764144247308312) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 107764153057348) (lf 14967070931) (lf 14967070931)) (lf 3162371)) (node (node (lf 4093878299) (lf 131954482987054) (lf 4093878299) (lf 4093878299)) (node (lf 7084401006900703232156) (lf 9372080988917983051816) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307497681093) (lf 8707745983091911983112) (lf 130307497681093) (lf 130307497681093)) (lf 3506487)) (node (node (lf 11208532131) (lf 136352529055816) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 138554572243016) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298240007368015970476) (lf 7231862348601457147924) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3195245)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 1026938375871692886) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679499) (lf 639585917299965960) (lf 1679499) (lf 1679499)) (node (lf 16175177937) (lf 8707800032884510294036) (lf 16175177937) (lf 16175177937))) (node (node (lf 2195460) (lf 1116999920173121560) (lf 2195460) (lf 2195460)) (node (lf 417811) (lf 136350985748600) (lf 417811) (lf 417811)) (node (lf 12544308434414017740820) (lf 936833392875012122) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114816747) (lf 8707800059272789360708) (lf 17114816747) (lf 17114816747))) (node (node (lf 14429642899) (lf 1008898684836642856) (lf 14429642899) (lf 14429642899)) (node (lf 4094124059) (lf 1135001674567352348) (lf 4094124059) (lf 4094124059)) (node (lf 69825498701855) (lf 135803645722704) (lf 69825498701855) (lf 69825498701855)) (lf 3326221)) (node (node (lf 14966579355) (lf 1135014320561684532) (lf 14966579355) (lf 14966579355)) (node (lf 17114325167) (lf 16107536456) (lf 17114325167) (lf 17114325167)) (node (lf 15503777959) (lf 666610818766503950) (lf 15503777959) (lf 15503777959)) (lf 3227975))) (node (node (node (lf 172037) (lf 13087637648) (lf 172037) (lf 172037)) (node (lf 11745419399) (lf 1135030260728823904) (lf 11745419399) (lf 11745419399)) (node (lf 5436465223) (lf 936823497270362120) (lf 5436465223) (lf 5436465223)) (node (lf 9224480056518695862450) (lf 7674728324857902694426) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7600842271574581174410) (lf 1008913529384468508) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 103915996881045) (lf 1135012668878323776) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038151) (lf 135800692932644) (lf 14967038151) (lf 14967038151)) (lf 139104664527037)) (node (node (lf 1253527) (lf 105564660129856) (lf 1253527) (lf 1253527)) (node (lf 33539064504349) (lf 131951864905756) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 7305577260705321746440) (lf 8657838175) (lf 8657838175)) (lf 3195163)) (node (node (lf 12953313437) (lf 954868683447631936) (lf 12953313437) (lf 12953313437)) (node (lf 1614019) (lf 954862082686779444) (lf 1614019) (lf 1614019)) (node (lf 136354878750888) (lf 7674692289463813898254) (lf 136354878750888) (lf 136354878750888)) (lf 3391829))) (node (node (node (lf 2617319431) (lf 125353990381668) (lf 2617319431) (lf 2617319431)) (node (lf 12416524425) (lf 1117019164512288870) (lf 12416524425) (lf 12416524425)) (node (lf 1712209) (lf 1112497969141694478) (lf 1712209) (lf 1712209)) (node (lf 16980549845) (lf 8707745998485074772004) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161191059) (lf 810734803673841694) (lf 14161191059) (lf 14161191059)) (node (lf 2023609) (lf 774704908015468568) (lf 2023609) (lf 2023609)) (node (lf 136354475983060) (lf 891820483057057843) (lf 136354475983060) (lf 136354475983060)) (lf 70927023841401)) (node (node (lf 102815008792731) (lf 138551552737404) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399599773) (lf 864777994706092062) (lf 103916399599773) (lf 103916399599773)) (node (lf 55531981545509) (lf 8191093033839028895752) (lf 55531981545509) (lf 55531981545509)) (lf 3178801)) (node (node (lf 15101075609) (lf 1144019867797536832) (lf 15101075609) (lf 15101075609)) (node (lf 1630279) (lf 9298167925027583557696) (lf 1630279) (lf 1630279)) (node (lf 200118431989860) (lf 8707863079980758712334) (lf 200118431989860) (lf 200118431989860)) (lf 3490145))) (node (node (node (lf 1122313) (lf 107213927677976) (lf 1122313) (lf 1122313)) (node (lf 516143) (lf 131951597060120) (lf 516143) (lf 516143)) (node (lf 1728595) (lf 891811142442729492) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583224) (lf 882808889648119868) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 99516339626117) (lf 1116999920575774750) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120705081) (lf 1135039057694261272) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 1112503470458011718) (lf 16846119067) (lf 16846119067)) (lf 3260675)) (node (node (lf 499741) (lf 1144021519413788718) (lf 499741) (lf 499741)) (node (lf 1564735) (lf 1026916384095633454) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 8707754990291166740488) (lf 15906676901) (lf 15906676901)) (lf 3506491)) (node (node (lf 55528088969251) (lf 139651063988296) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535120437257) (lf 9150621006130030886998) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114734823) (lf 7231970434992514236436) (lf 17114734823) (lf 17114734823)) (lf 3285391))))) (node (node (node (node (node (lf 548869) (lf 3506547) (lf 548869) (lf 548869)) (node (lf 10773348921001831055364) (lf 1035944475614822484) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 647235) (lf 1144046261780856928) (lf 647235) (lf 647235)) (node (lf 17114652847) (lf 846758102396534804) (lf 17114652847) (lf 17114652847))) (node (node (lf 9740205152083657170950) (lf 107212584845336) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12819226767) (lf 131951865495580) (lf 12819226767) (lf 12819226767)) (node (lf 14698602707) (lf 1112503467102568468) (lf 14698602707) (lf 14698602707)) (node (lf 2056315) (lf 8191291220809935880252) (lf 2056315) (lf 2056315))) (node (node (lf 7822230218758660702340) (lf 94569275416616) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622761) (lf 8264898035527627112476) (lf 12416622761) (lf 12416622761)) (node (lf 6510256157) (lf 108863664685126) (lf 6510256157) (lf 6510256157)) (lf 3547567)) (node (node (lf 103364630364308) (lf 954862086377865268) (lf 103364630364308) (lf 103364630364308)) (node (lf 4228341791) (lf 1135006073687605300) (lf 4228341791) (lf 4228341791)) (node (lf 130307497435301) (lf 8707863076682223829000) (lf 130307497435301) (lf 130307497435301)) (lf 3375425))) (node (node (node (lf 1204363) (lf 16107266115) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1135024763170685014) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794243) (lf 1112473779482869768) (lf 1794243) (lf 1794243)) (node (lf 2023669) (lf 7305649328194964455450) (lf 2023669) (lf 2023669))) (node (node (lf 1215997190170861574) (lf 711654512359882780) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1482805) (lf 837768496401563700) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 846766893926080548) (lf 14295802005) (lf 14295802005)) (node (lf 9372081034554964132026) (lf 8191291226307494019142) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1253401) (lf 131952670761000) (lf 1253401) (lf 1253401)) (node (lf 138001394393243) (lf 9371729701549977747484) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862863) (lf 6051171642093026263048) (lf 140202833862863) (lf 140202833862863)) (lf 3326223)) (node (node (lf 14966841503) (lf 1008908580441292858) (lf 14966841503) (lf 14966841503)) (node (lf 8657575999) (lf 131956429127776) (lf 8657575999) (lf 8657575999)) (node (lf 15504023721) (lf 7674539167076483022862) (lf 15504023721) (lf 15504023721)) (lf 3162443))) (node (node (node (lf 4630814725) (lf 107214867136570) (lf 4630814725) (lf 4630814725)) (node (lf 2751782949) (lf 1035953271707844708) (lf 2751782949) (lf 2751782949)) (node (lf 6375989263) (lf 98415418540040) (lf 6375989263) (lf 6375989263)) (node (lf 8121131061) (lf 891797397205205018) (lf 8121131061) (lf 8121131061))) (node (node (lf 14026940553) (lf 1116978478823964700) (lf 14026940553) (lf 14026940553)) (node (lf 9002857885867424759972) (lf 138548129792072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 936852081955274803) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1139548161054703804)) (node (node (lf 10268876937) (lf 116559776407636) (lf 10268876937) (lf 10268876937)) (node (lf 68723839311901) (lf 9371954881531346681884) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843423) (lf 6051225685288554807304) (lf 1843423) (lf 1843423)) (lf 3440927)) (node (node (lf 12953313425) (lf 1008913531800387648) (lf 12953313425) (lf 12953313425)) (node (lf 55531042054213) (lf 131953878171706) (lf 55531042054213) (lf 55531042054213)) (node (lf 8255283307) (lf 7674728318260832927758) (lf 8255283307) (lf 8255283307)) (lf 3539287))) (node (node (node (lf 4765048839) (lf 16107724944) (lf 4765048839) (lf 4765048839)) (node (lf 163834346455074) (lf 136355549569144) (lf 163834346455074) (lf 163834346455074)) (node (lf 184724396580942) (lf 999877188910473230) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298276040562678857908) (lf 891802894763343908) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 29138736029715) (lf 954849991749959710) (lf 29138736029715) (lf 29138736029715)) (node (lf 1564823) (lf 9297861658262689251352) (lf 1564823) (lf 1564823)) (node (lf 136354475966616) (lf 936856486645727300) (lf 136354475966616) (lf 136354475966616)) (lf 70927023611969)) (node (node (lf 8043618171440365453450) (lf 95666840338478) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557073053) (lf 9371810772940340330536) (lf 106115557073053) (lf 106115557073053)) (node (lf 13134604257418382426148) (lf 7674692286165279014920) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391797)) (node (node (lf 1008911880251736208) (lf 125353654517832) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 98531217785703672605851654) (lf 9298276011418640646208) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507057823917) (lf 7231817312605183361044) (lf 132507057823917) (lf 132507057823917)) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3408249) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 1117009268907638868) (lf 99517145063587) (lf 99517145063587)) (node (lf 876611) (lf 1135039062794535012) (lf 876611) (lf 876611)) (node (lf 1080992568866095278) (lf 8707745989688981749780) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 756683911430455428) (lf 1008913529116033048) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 20401471528) (lf 95669055520814) (lf 20401471528) (lf 20401471528)) (node (lf 5704933445) (lf 738675004706947098) (lf 5704933445) (lf 5704933445)) (node (lf 8389615675) (lf 999902479959965756) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910035) (lf 878300894658461736) (lf 1677910035) (lf 1677910035)) (node (lf 12953526425) (lf 9371702679952213475356) (lf 12953526425) (lf 12953526425)) (node (lf 1567305452923551772) (lf 999913478498795600) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 3227913)) (node (node (lf 52228882915343) (lf 1008913530995081268) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575599) (lf 954868685662224448) (lf 12953575599) (lf 12953575599)) (node (lf 1612353544697692230) (lf 6051198666989325418510) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3178821))) (node (node (node (lf 1597587) (lf 107212853870620) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 1026943869671735392) (lf 6912548903) (lf 6912548903)) (node (lf 1925259) (lf 882780298319126536) (lf 1925259) (lf 1925259)) (node (lf 2007219) (lf 7231970438291049119770) (lf 2007219) (lf 2007219))) (node (node (lf 9961593105864873598982) (lf 783712106397941788) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 93091568025198314593337364) (lf 1135006071808557108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 891811143516471332) (lf 1761367) (lf 1761367)) (node (lf 8658067565) (lf 999907977518104646) (lf 8658067565) (lf 8658067565))) (node (node (lf 10330428896601853558792) (lf 1135014319756378152) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029082) (lf 837755297430192156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265145767599913156766) (lf 7674485120582419595272) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3375385)) (node (node (lf 122606218076303) (lf 131954483085370) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575613) (lf 136355549380728) (lf 12953575613) (lf 12953575613)) (node (lf 16712081637) (lf 7305649321597894688782) (lf 16712081637) (lf 16712081637)) (lf 3342667))) (node (node (node (lf 11074183301) (lf 13087408200) (lf 11074183301) (lf 11074183301)) (node (lf 3825541129) (lf 1117018065000661092) (lf 3825541129) (lf 3825541129)) (node (lf 14027448463) (lf 738668407637180430) (lf 14027448463) (lf 14027448463)) (node (lf 7852564533) (lf 7231970443788607258660) (lf 7852564533) (lf 7852564533))) (node (node (lf 1812111379) (lf 1144000076588236828) (lf 1812111379) (lf 1812111379)) (node (lf 466967) (lf 1026943870007279712) (lf 466967) (lf 466967)) (node (lf 16711950551) (lf 999902477677985843) (lf 16711950551) (lf 16711950551)) (lf 115457138711704186634616894)) (node (node (lf 1515673) (lf 125355869429860) (lf 1515673) (lf 1515673)) (node (lf 11658900734477227950108) (lf 1144046257217454108) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7181475939) (lf 7674539163777948139528) (lf 7181475939) (lf 7181475939)) (lf 3309861)) (node (node (lf 12953297049) (lf 1035935129564659776) (lf 12953297049) (lf 12953297049)) (node (lf 125908377247941) (lf 1008911876090298432) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941739) (lf 7674737325460087685134) (lf 1941739) (lf 1941739)) (lf 3293533))) (node (node (node (lf 13355786375) (lf 138551552508028) (lf 13355786375) (lf 13355786375)) (node (lf 12617883812) (lf 139654084452478) (lf 12617883812) (lf 12617883812)) (node (lf 132506252353681) (lf 98415821193230) (lf 132506252353681) (lf 132506252353681)) (node (lf 974935) (lf 8707863092075386617892) (lf 974935) (lf 974935))) (node (node (lf 46732801155093) (lf 1008893187278503966) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361316282518) (lf 864774696171208728) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1007707) (lf 1112511166905303108) (lf 1007707) (lf 1007707)) (lf 70926620958785)) (node (node (lf 1946378261) (lf 1008913530592428078) (lf 1946378261) (lf 1946378261)) (node (lf 139100905971885) (lf 1135039058768003112) (lf 139100905971885) (lf 139100905971885)) (node (lf 15906676963) (lf 7305793433487435923464) (lf 15906676963) (lf 15906676963)) (lf 3359031)) (node (node (lf 303139) (lf 16107266120) (lf 303139) (lf 303139)) (node (lf 963883583311200390) (lf 131956428505160) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9298240007368016167116) (lf 8707556838504631844884) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 1008923973604081750) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679555) (lf 9372081032898448162936) (lf 1679555) (lf 1679555)) (node (lf 1974509) (lf 8707754996888236507156) (lf 1974509) (lf 1974509))) (node (node (lf 1171595) (lf 131951597019160) (lf 1171595) (lf 1171595)) (node (lf 434227) (lf 123156846215264) (lf 434227) (lf 434227)) (node (lf 5704818709) (lf 891811142845382682) (lf 5704818709) (lf 5704818709)) (node (lf 16980599019) (lf 8707755023276515573828) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080563219) (lf 954855489308098600) (lf 2080563219) (lf 2080563219)) (node (lf 9150449853405299277976) (lf 1008900885000749084) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1826911) (lf 1062963869255565392) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 10671579287) (lf 131954483036212) (lf 10671579287) (lf 10671579287)) (node (lf 12819325087) (lf 1135012670757371968) (lf 12819325087) (lf 12819325087)) (node (lf 15504007367) (lf 7674512145478718750734) (lf 15504007367) (lf 15504007367)) (lf 3342661))) (node (node (node (lf 73733) (lf 107213659177000) (lf 73733) (lf 73733)) (node (lf 15503532199) (lf 131956429316192) (lf 15503532199) (lf 15503532199)) (node (lf 15906480325) (lf 891811141637423112) (lf 15906480325) (lf 15906480325)) (node (lf 2056371) (lf 8707709964190497603610) (lf 2056371) (lf 2056371))) (node (node (lf 6420178585566483398790) (lf 107212853280796) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973625493) (lf 1135009370343440442) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038163) (lf 999889285216452644) (lf 14967038163) (lf 14967038163)) (node (lf 8389500989) (lf 1062963869859545168) (lf 8389500989) (lf 8389500989))) (node (node (lf 84122774184073) (lf 98967590363188) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222026805) (lf 9298023790048298139676) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 5682263782215928414216) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3490073)) (node (node (lf 8191210140077751713934) (lf 1144021520219095098) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 1144050656337707128) (lf 581699) (lf 581699)) (node (lf 136355549855972) (lf 738668412804562958) (lf 136355549855972) (lf 136355549855972)) (lf 3293521))) (node (node (node (lf 1105927) (lf 117660831580246) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 1144039662764933220) (lf 101716168319113) (lf 101716168319113)) (node (lf 1827023) (lf 891790796242968590) (lf 1827023) (lf 1827023)) (node (lf 16712114389) (lf 7305793448880598712356) (lf 16712114389) (lf 16712114389))) (node (node (lf 82814444134824463330082835) (lf 94568604327966) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1564857) (lf 136355549151352) (lf 1564857) (lf 1564857)) (node (lf 15101239449) (lf 1112518862949941308) (lf 15101239449) (lf 15101239449)) (lf 140204578693311)) (node (node (lf 10404369013426501156891) (lf 136350985551939) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139101174472891) (lf 864785697058848798) (lf 139101174472891) (lf 139101174472891)) (node (lf 8634112179769926238370) (lf 7231862342004387381256) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195179)) (node (node (lf 15101075613) (lf 1116999922857476160) (lf 15101075613) (lf 15101075613)) (node (lf 1026932878448541828) (lf 1080980471687053376) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056427) (lf 8191291195521168441358) (lf 2056427) (lf 2056427)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 756688309610414104) (lf 13355901063) (lf 13355901063)) (node (lf 129754989961380) (lf 1144052853146370172) (lf 129754989961380) (lf 129754989961380)) (node (lf 8855446076609906966672) (lf 846758097833058324) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023639) (lf 7674728343549600366652) (lf 2023639) (lf 2023639))) (node (node (lf 99516339626131) (lf 1035914785042776094) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639541) (lf 1080987066072563736) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 936857579513495603) (lf 16846151899) (lf 16846151899)) (lf 3187075)) (node (node (lf 4093878293) (lf 1116999921649516590) (lf 4093878293) (lf 4093878293)) (node (lf 9298023808194401697948) (lf 810743601981456430) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 125909316706469) (lf 882780302345797640) (lf 125909316706469) (lf 125909316706469)) (lf 3522871)) (node (node (lf 15235063971) (lf 138547794247752) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 1144052852273938504) (lf 44535120453701) (lf 44535120453701)) (node (lf 9298226494919463764140) (lf 7305649324896429572116) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3260781)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 131955757768790) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695939) (lf 806222407751811080) (lf 1695939) (lf 1695939)) (node (lf 958563) (lf 936830094944108564) (lf 958563) (lf 958563))) (node (node (lf 2195484) (lf 1134990678310223896) (lf 2195484) (lf 2195484)) (node (lf 1482931) (lf 138550009004156) (lf 1482931) (lf 1482931)) (node (lf 14295916741) (lf 999883785980239898) (lf 14295916741) (lf 14295916741)) (node (lf 17114816731) (lf 936856483223175236) (lf 17114816731) (lf 17114816731))) (node (node (lf 10671546503) (lf 1008913530189774888) (lf 10671546503) (lf 10671546503)) (node (lf 4228341787) (lf 1144008873822109724) (lf 4228341787) (lf 4228341787)) (node (lf 69825364418591) (lf 1062971569863491678) (lf 69825364418591) (lf 69825364418591)) (lf 3162383)) (node (node (lf 10671546511) (lf 1144013270727770164) (lf 10671546511) (lf 10671546511)) (node (lf 17114325151) (lf 1008922876307046484) (lf 17114325151) (lf 17114325151)) (node (lf 15504007367) (lf 6051225688587089690638) (lf 15504007367) (lf 15504007367)) (lf 3375433))) (node (node (node (lf 303109) (lf 95667176431662) (lf 303109) (lf 303109)) (node (lf 15503581351) (lf 1135030264486920288) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 1112503466297262088) (lf 6376005711) (lf 6376005711)) (node (lf 2007157) (lf 8707745992987516633114) (lf 2007157) (lf 2007157))) (node (node (lf 7600842271574514024582) (lf 1026906486276390940) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702859460773) (lf 123154966773832) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038103) (lf 882808893070671932) (lf 14967038103) (lf 14967038103)) (lf 139105000128748)) (node (node (lf 10268876937) (lf 105564659540032) (lf 10268876937) (lf 10268876937)) (node (lf 68723570860085) (lf 1134992876326420508) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329681) (lf 7674512142180183867400) (lf 70925010329681) (lf 70925010329681)) (lf 3277083)) (node (node (lf 15100797085) (lf 954870336271843392) (lf 15100797085) (lf 15100797085)) (node (lf 1630403) (lf 1008905279020531764) (lf 1630403) (lf 1630403)) (node (lf 136355549855912) (lf 8191201123528620867598) (lf 136355549855912) (lf 136355549855912)) (lf 3359063))) (node (node (node (lf 4764803079) (lf 125357412974692) (lf 4764803079) (lf 4764803079)) (node (lf 828755251310133384) (lf 1135033563021803622) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 53331750412361) (lf 936826793187762190) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980549813) (lf 882795695508586532) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403111059) (lf 837756401438113822) (lf 10403111059) (lf 10403111059)) (node (lf 1564851) (lf 6420169582758764707864) (lf 1564851) (lf 1564851)) (node (lf 123159665344664) (lf 891820490371940420) (lf 123159665344664) (lf 123159665344664)) (lf 70927023841377)) (node (node (lf 102814874558611) (lf 139649520590974) (lf 102814874558611) (lf 102814874558611)) (node (lf 139100906021037) (lf 1008900885806055464) (lf 139100906021037) (lf 139100906021037)) (node (lf 64328745918533) (lf 8707601867903835865096) (lf 64328745918533) (lf 64328745918533)) (lf 3211569)) (node (node (lf 15101075601) (lf 1144021520621748288) (lf 15101075601) (lf 15101075601)) (node (lf 56630687899719) (lf 9371954901322555981888) (lf 56630687899719) (lf 56630687899719)) (node (lf 200119438647402) (lf 999877191192526862) (lf 200119438647402) (lf 200119438647402)) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 783709907374686232) (lf 40134926082057) (lf 40134926082057)) (node (lf 385039) (lf 1134990678645768216) (lf 385039) (lf 385039)) (node (lf 5839167571) (lf 891794098066341908) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 7674737350748855124028) (lf 2040053) (lf 2040053))) (node (node (lf 117110136348821) (lf 1134993976845107230) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825541145) (lf 9372080980121890029592) (lf 3825541145) (lf 3825541145)) (node (lf 1126021967331868826) (lf 999907980940656710) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3318163)) (node (node (lf 10537361557) (lf 837768496066019380) (lf 10537361557) (lf 10537361557)) (node (lf 4362592315) (lf 837768498280611892) (lf 4362592315) (lf 4362592315)) (node (lf 16443547845) (lf 891787501600555016) (lf 16443547845) (lf 16443547845)) (lf 3522875)) (node (node (lf 55528894275619) (lf 963886881576763476) (lf 55528894275619) (lf 55528894275619)) (node (lf 1477224663142154308) (lf 1135039061855010902) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16175128783) (lf 7305757411287486660628) (lf 16175128783) (lf 16175128783)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p30564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23fc47789071ef23e6c1c9860512da08b4496827304de0ecc2f38305044924b651e86411ef219a419a836106ce0d544cd88bb134e0a5c07583851dca0aba483c94b11fe223448e8029004e005c34a8a350bd21b1435f8f831f02196c4c688bb0202089451780eb0402378a47fcf9f14823e3c47f8a34915720fc37486e31f42241c4558f9d12be0da47c44907925a241c49388ff86d23e12455cfa1072620fc374866901320c04455895b1f36227c3028979045a23fc4fb8a2702621cbc384876f05a60e144d982a106aa0caa513c099052a0a5c14c899b13660d8419549f780fe27da47fc1150222289c79f88fe91573e8404c8029002e1a54455895306d23dc43648f950d86061c4d685eb0cbe230c1128a49132a0cf41008e229f4719744a3c6170d7d22ae7d08695107e025c00f80171156197436186bf01220da430c80c9107122ae7cb8f8106d2251c28388aa9f4320fc37786e30cf23de449e89d113ba17a434a86c50d7e0dcc32e84e11e7e079250bc9dd0dde2902477c1150222285c79f88ee9f3f3e7452086dd14793e7637486e314ed090e014801f0bfa18141214f9b946a1ba45344f9991761b8c4674de3813205cc6f14e238132388a7cbc6170d91388e0b98e229f2b009c00b86950d86197432f81069f030dac1b98f809f2704c47c8cf4110290b3614f82cc9f1f1b8c37289c49ee302641508f709f1b1a543604f8b813237cc0b68e229f1329b47c2895e9f0f0a7c18282c89f0b17a41394f8386ca0dbc7c0c93d0dde252a7bfc91d0dd224b24cdc98d0dd2266a7bec67d055a3dee7b2880e9ef33de451e86eb13893de637486ef13b13dde4a586e912b53d6e3398f5a9e7f0e7c79f4de582e637927bac65f0d853dce0ea88688f171c1c3c547338e6604c27b8c38d06553cfe04c809702423cfa7b7c3050cca0a7c014801706ca0b1c36485e50bd2088a3f7c7ff0fdd3db67b3812c9ed71cbc09648018e1220043124f699e3a1cba7b3c7311ecb20743b34f638d421b6a7b0c7090ede0b4a7afc8210fd53d0e014801f0db618142fe84bf1e853d76096878985a63b8c39747338e6620443c44f5b87261a547a786da9eb3077c41a4f578c6e0bba7aac7530ffe1cd27a9c36910713d4600f801701213d3e2168425038614ba7a6c59b05dd3d2e33182ca9e93026404b8d231a82063c69b4f47803e005c7954f4587ee30da7a1c24305dd3d0638287369e7f14ac0db4ec185423b0279ac2a10ce61a8431e4937929e080449b4f29853e0b1a165c29f059520fe79a8f290c3620fa79ec4cb0a5d3ce634a86be9e6f051c0484ec18d423b02799c27106c2089241fc097003e005c41f85a910d203247978090907f3ce404b801f002e3ccc79b8425083a025c015801f002e022c41f886910c216bc1eb885d07e2213479e83df10aa132c42883c704fe34aa79ec09704fe34b2799c425083a00ac00f80171e5e21a42d784d309b20f5c1f88f329e73109420e80970056007c00b807d019221a441a883f0b5e16a41eb885d10c20fc4426807f1052134c26c885510a20f7c1e3827f1b893cd604b8f290c2e1804302861b1e6a01f406488351e7220a479dc07f10993ce604b807d01922184438842d084a1074015801f002e0fc443485af09a6136426d83d70a5a213442e885510a2216428c83df078e3a5279acf351e723cbc4344f39812e007c00b88691e6f02440644f35812e007c00b85af1e6a0244064883510ba21843368097019208bc75c87eb0e121d4479b82ff10513cde04b80c904a207ec13888389e6b007c21283f1083a005c01583d709a613647978f33811e213442e886110aa21441e38f3187be35ba797c0971e5b05340644f29803e005c7948f2b829a0242794c425083a025c43280c91e4f152c2384f258fd620843974f2381922192790c6e713a13c7e2e485de9e3b20843df4f1b83ea090a396c7fd0e593c660cd819702ce0a84196863105dd0b1614f82c48d931b2431486c49e2f0a8434d83309e2b0a8419546c78cba1b1a789c2d31dc61e1a609cbe118221b846094bad82fa36fa5c8cb910dca2eb2788c3930db53c3e25e83ee8f27202c3c944b58cde12d2539c8110ee50fc61df83f0947329cc51c86e713a93c3604b80ba9e17152429a4f09807e02741478f078e2a20643af4f05812e02e405d808f011a04841cd83131d851d5640b87548df7027438b86fb0f260f2a781c09f1e03144477fc7191dfb1ff43e64759847608e430746ff8dfe1d6277dc5cf08613be609f81008e9f1f5c3a74ef789ea18f277ac39b05dd1d5e40c87569d9f3b3c3ab4ef389f210c2765c03f1d960272778c44d1ddf186c23a4eed808e09341fc805f01093bae18a825e8f8312c431287c11dd320744014799902e1e62773c5c90bb93b9616987651dc720843b74ee18062008c2cc83f09dbf1d5440b87129dbb018c0554edb889a11d2762c39f0d2a3b1276cc0ab1daf102c1334ed58e261c7e40b871e827704ec1774ed3902e1cea768c73d1d9f20643904ecd8ff21f5c38d4ecb840e3b2638b874d90161d3223dc44f017511e623c841508f51f763ef87dc9d8f11fc2584ec58ce614a436d4ec38cea08dc1774ec187320cca197c3990d420cba75fc45b017d3af6337847f0c9a0f1c259856d0f7e20843f14ebb8a9a159a5fec66d0cde2ff275cc54d0b21) (ReplayFast.packedGroup 6 0x12f429748dd829a0792465c23505110abe0bd85b5114e0abc32e84e711960da40ec883891970abc32e817b0b6a139c30d8f2f11950df633482f71ef90abe0bd85b5055e0c3447342af82f616d446e86730cee0df427281d9055d237600f842502f616ac1f885b10b6a229c2168029002e23fc46e837d06d2089c485825f05d60abc0ec81c709ce13942998483098d0abe1578868921710742d8801700560f5c2da890a921b139426e81470959242e1b58027002e053408084e709ca120c25648ff82f616d4453836511cf0df446ec695128d22ee31a86c2914f05ec212841d117616d423888a712a5235e36d88d3873a183a45dc17b1f2e233c1868a65111a22ea467ca3514ca1bbc4e848cb90d22164377884886fb0df451c48bb946a1b8c53648a7914e09ba455ca351e4229b2453c09704b63c8a446c393076521c6144860e907f009c00b864182860402121c6690c8a3b1c33e898d0f7d05ee320883f02f60df4121891d138a21c451a475185a63b8c3a84871851618144b647678cbe0b2a121c83f0dde05ec320824306fa274434a8029002e24f42f4827304e21afc7c1858104491d1e1698a730e8d0df67c78a1682f70df412181d91ea60df40e181cf029e090c320883f02f63e641c9869511862234361417b86fa07641218641107e05ec7ad82af90b21b8c438417b86fa0764121814310ee190426686c9055e05ec43242af923a141c48b417b8052005c2f285e9044a24dc7c5817b1bc5090e320837d107e19a47bc8f7f1f363e7c18783010ce60e4c45388bb119604f40a181d90386223412182ef053e18ec4cd84ad0c8e19f440787030ece0abc4558f768487190441f8f9b04863e7a157c297066a0abc078885091970e4c339830f027a232c7a786db0c6e090c17748cb883a00ac00b84cd07a922ee45d86e91195229e41f86411ef2073c1be488d8ce610b421286290c5e1b6c7a1852e8edb0e644bc47078e0e1db2436c297055d20d61fc83fd0a96384a320c37d09a2135c41f81c503ba076c4328669106a20c442a884910a22134180811908fe1b9432288710cfa20342fe870910c21efc1c2c3df09650df641f888d06fa0e1432086e50dba27640ef886c8d8b02640b98d368c831b141818669126229dc375864113ba229c26489fb145601fc08a8f930cf9229e0eb8a1314ee142c467489f9f2204ba362c89f0dba228a1c2c88d070a252c446838503ae20fc33483030d8a21dc0ef81cb1086191c416883110ff03ac088887f02591b16446838503ae009c00b81010d8a0e144468027002e075c0ef81031ede27bc03f88348d8b20fc1818385111a1b140eb81cb026604c4072811110ee229c07588dc8d8b20fc18186690e6e1c1440a86c51167191433e4877853e0d94182865f05911b16446838503960df441f86c514121cdc38288150e5e1c243df83030cd21324483867d0c4229b450f887711f11b1639b8705102a1cbc38487bf060619a4362867d0396075c3348027002e188431f86471166040c4c383651f0d22ce2648f6f120e23744c588778a3e12c2362ca13115e3dbc323899e870b0df4446883f0cd21b1437282fd14da24c44518877142613244fd8a2b00fe04541c2813090ef0bf43228877115e04cc09880ed0222233c0df8902915f19a443f48778a96025c03e80c910e11b16362888d107e22044888877137a22cc4fb8645060619a445748b3813203b43b78187116522be099887f8e6e1c1440a867c8edf03b4077876e90ef27441818669099226e44e0807f022a21fc09846c5911a20fc33480e50d8a2204488830313a221dc26489b9138201fc08a812f10ff1cbc39b87090e0a1efc40a867d0c42190c25989c907be26ca43bc027002e040c0ea88488d8b22341be883f004e005c37282fd14da24c445186c50206075443846c581ca19a426489fb145601fc08a812f070b1cbc39b87090e0a1efc40a867d0c42190c2598a5507be168c530437d907e223447f83850a8e1a5433986db06fa0e641cf839d11f2249c44b811106061b1432d86bf0bd6254a3b7c8b306e22602362c669135a25cc5248299045a190c3b743858d2a19cc0148027002e151c78886db06fa0e641cf839d0bfa3e8c3628947070a197c32d88d311c2237c47388dd020e23cc112833701de080446b8df306e617a44b146c590ee2204145887e870b3e8c3348027002e0c0c08889470cbe196c08383851216245c4928921121a03bc119854d025a3c942c843858052197c00b865b044a18fc1818385115e1b144b181d506e620e24b1c27106e922be14b865b0cbe18fc04c85e90d7a24dc0c388af01d6378a457c3010cd222bc116876e870b19a44b1897f045a0e1414c876e931b208440648ff91fe26324adc66912b5263641f898d14d21bac4e849f780fe26e24d9c5a31399263641f898d10da1bac42447538ffe1d4a4c6c88d012e11bc7a380c891ff223447f81df107125e604c833385421a8419948ff911a23fc4a5c1df105123fe47f888d06c20d9c4a58f588edf0b4c3b7870912b7203433e494b802e009c080801f0a8e077c0e5808b105a210c41880eb1e763d2247fc393111a23fc496c3050765241e08a811111d523fe45588ee85b30a2416c83b2915722ac13948ef83be2192455c029002e179c112826e911b20fc014801711562474446894b0602)) (q (ReplayFast.packedGroup 6 0x54011805700d201cc6bf82ef006e053c1d881e502d606040c2809b1c8e386438d87130e2a1c5c06787d7102e206440588890ff21bd4386872b0ab2177c00980850a0a07f412280f51cce0a9c11249479a0e342c20e8415017e0a14303860505de053c34284e7079e16da4a1c037010924f621e84410a82375239fc7fd0e7d24de04f8713102e1cec3a3c31d02ad045e0ab8159022e1d1c0ca4931809a0242492c06f07e124761448614920f238404e4903828623e6253810291ef1adc0be88ef8bbe23ae766809e91cb0a94151803291c33b342ef48df849a080a46dc8951d7d233e0a5808c918f16641f848a3886e10fc463843d088214e420c84150a8237344518e98918f150475148b38fae1d8a451c4bd034a14ba362c0410d89226e44b825505dd225e12e8145012122560cf81a305dd22361178eb8911300f405088859d9a177243fc7d70ff114d602983d88a6314d4210853090f7108c215852e8db719cc1cc8f62865719cc36d42c785420d6416482c70656013c10880db006521a602683d881f30a7c07c83090591218604c882d854220b242ac14303c921460f78eca909b050c0f547af8f5e104a424c7090f65210e0208835813a118c418c71d0f0a1ee2416c397065520a6188888c8e1f202c38748278bbe207e39087eb90321fd23dfc5b509c90c8e14c815106451ef614c83228f230dfc1c188df0eda240a3c3c7870ef3208440f476f89e6063c0aa4767819e055239bc69301391c2640c87908e0b186c238470382aa1bde76987128d8b026c1e486938e3a1e143cb46218e42206438a84d182e6026a24ec4f102a90e162228063013e3b5405442af828e023210cc0ef10d906464108778805705ec04b82af032216d4015854b070a12740ed80c900fa27cc10c89b9110a16c433486e505fa04444f389fb026218142fe872f12ce27ac38482330fd63ae224ec02b109911f61cd8288870b077c4264219937227cc47286e51d8a27ea015c21902f606442da82af0b620e145068a4d078e005c20e802b07aa3dcc463893102f20264217c1731bcd0e160c882af070a0c0c17e842f11021a4c424442f83ba252a1c2c66904320abc0138017070a1344310842f03ae040c43b81df039621444218831105a191443f442f8c420e1410c8191055e05ec212801f0a8e10bc4de87670c8a19dc33485b113920f1c33e880f102a1c0c38287bd0fca1cdc2d589cd0a9a15942ec86c90ede04b424e810d08fa131a217c2af0a8e0e140c8817b0d8a1bdc2178425012e16ac46586148def1b94212801f0dee1d9e2d583f08def0b9c33b84c70c5a18d435f85e912bd1b162a38677084a007c34a86db05ce17f41f884c70c5a251a310c2af070a134433b821902f60644212801f111219144a588810dca228c34a85250db60b9c2fe83f1112a131c310862d101e1afc2d887030bb222443f283c70a9a1592349c46f1e5d0e160bd8219032216d427182af03ba08640bd81910b6a138c33482af070a27044de86450b56273433e83df102a1c143e2891d038a23821c2c21902f606442da84e3055e1b94310880d0e121fac1c28693038a240a349c6690d2a181476285ab11b623ac30b88f70d7e0f7c119865b0b26153447946218cd2188434a867d0c7e190c32286bf0bca280a310c6691166284a1c2c7bf0b6a138c33485ab03b6214442a886107be247210cc17b032216d4157865d09ae13242d8821903be0e14440889b0dca228c34a86bf0bd221ea1c2c2af02f606442da865d09ae13242d8821903be0e144dc89f30dca27ec34a86bf0bd2250a1c2c2af02f606442da865d09ae13242a585b1043207244838097019201f40ef838514462754526866f05f604c439787090fd616ac52d83df0a9a163a1c2c30302621cbc39b87090e0a1efc40a86690b5619f43108643148a0e1450d4219883a005c01583d710d2213442a882910ba19a418181150c8619f440688150e121c143df8737025a0394256847d09660f7c2d5886083230abc0bd842f083a23bc4e8869309aa197453286e514da1a5436186bf03220dcc2f985470b4e233a0c8c4d7112e23bc4e88ec511f21db44d6837f0cba1a5436183350d7e19cc26a8a65060610bc20e88c302a21b142a3854b0db6064416b80eb132a1d9c1b782188d8b197434a86bf0d8619cc26b842f083a009c00b84a1124a0402349ca09055e23bc4e880990d261b140c381bf03a20cd41b888f9112e265417d81110ca203bc45346c58d2605ec157842f083a009c00b81d1030a041c364829f060e197c1638213043308642f94693918602644988693135a3c5c1af89528d270abc0bc854b0a8e23bc4e8837f06721b1444b82fb0322054447c81c910c9064614c88270a72026404b8ded1bd6363421f84eb08ce21943d881c90dee23e43d38191082604b4349873706461c143be46c582f2109420e80990056007c00b84d1038a05341ea83ef13de23e43628151106a379a498c027002e050c0814927871e232a492c36f0be60a7c2b7c56f0c79247608c847f0965245e7bd886c91af0dcc2f948cf8d2a19cc217842511ad22ae33985250db60b9c26348a79eda21b2157c2af114e22ac212817b055e229c46785ad085e025c307839d1195229e4538369055e254a488c425083a11c2485c01f002e23fe0a6808c86fb0a5c323837c91cf) (ReplayFast.packedGroup 6 0x88a536c0410ac21bea534c70d0e42020c05481270312078a532c06b00da0bba530c48d14c1296e01b8a5a8e231e143884a5b94b62902530c4af024e137a52dc7b3148b1c5404d4a4187f6119204ac53f08cd024e0498015012928e635b8510933f017c4a1496d85a6189477487708453096417742218452006c11040bb812e01cc14280ba835306a4177495f801a0562477c273153d1fe612e82ee8eef0b4c3c687768e7b206439e47478096096c11441bd81661842044c747088a06f44cf84431b7e1fe40b5817302f236840448d908ff31d1c22281bd133e3704205809f0e361f5c3fc85df0d5e370a3fac09709f206bc52047cd8e1a1c5640c87148f2b336466d82ee8ecf1514238473b877a014c1eb471d8d5e39f20dec7630e8e1114221899f037a37745d68443088a102c20486b70bbe1fdc3fe87cd0a26123420585df0ff21f5c38d80a1006a01044bf8dc88de302644b641bd82fa06f2197c2a1065d19e64e389df0dc6275a23bc7cd0ffa1e520dec747088a1d8c4cf8549087623bc3fa8de1075219e40ce8da90d6611dc0c4840908661b246e5804101421c6c38e87130fae1e1440b87830fa21cec1a885130ece0554153848d1b36032c0a18105020e06f40278277172d19e64cf8747088a1fd46f083a911de1d8c2a4843b12be11dc6f085490876102420c84330a66372c365804101421c6c38e87d70f0a20943e886f10a2619e424684971b36050c273495f8d6637823fac8ef0e8e11143b1899f0fea06240ce8549087611dc20584330d6e177c3fc89ad0fae368c38d8823808202823fac4450a9210ec20586b70bbe26043fc87d70e36028401e804112be11cc20586b70bbe1fdc3fe87cd0fea206441185490876102420c84330a66364c6e686cb0a2604fc1d486f1091a19e4273495f887628e469548ef8e8e11143b1899f11de37841d4861b1bc2257c36486b31699257e0e9895e9483058c01080b8933f267c3b14a3d8d3e0caa4cfc0c50c36267a51cc43308e528d6783829294572dc45b586e316e9289e04e8f070521288e34284e6943f1b241398bb0943701a4024808a942f02f4302853292ff0ef421983d491df1adc20588ee8ec71d1c21e876312fe3a22506c583044925fe21e843b088a36f42218e87034a25cc6b38a0d13011d8e0be8747088a10f43b1897f1bb128260a681e892ff102c4bf8dda926f1adc2ef47638e8e110c21e8763031206940cc8e4902e2102449b476382fa10ec4b98747087a1d8c6c1843b12e6102c6c2897f8d6223ba3b1c747142e10f404b843b1436027c38d87d70ec61e0c148829304f2091412680bf1cd600540118a0912fd286e35b8980942f10ec4b98747087a102c50b88f71b05285e3a3843d0752285c4c08eb6942f10f435b8eb694271c6c3eb87f90bbe28363578e8a9007200c3124a098d663ada501c159001a09aa4f7c02304451d263ef87488e8f1d1c4f78e830d5e3a124fdc7cb0f6527de3fa88190f65022604c819d12d9021e0448001010d27be3a386b313de3ac24f9c12703d127be35b874693d703d4395c80b0e55279e0678158865b0a8419649dd8bae175431e49d9802a008c1398222939b0ef402683d692f309cc588495f84e62e4a3a3c74712f2257c6dd8e83139a39fa4e8c27f014d27362238e811986331421d840b0bbe252c3fc8035008200fc01e87d71cea39446ff871b077a10cc1ea83d7094612ac2bb809f0c7a05cc27b85d71c6202642184995805e10c24afc95f1329261e36c853292bf1d1c4bc89cd018e257c40c875f130e0a4413f89d0930f1d1c4e680c7130d275645481c7116927466e989811a59273620588f71d51271634d832c93830f0c31e49bd8a7a14424dcc2a7041526ce18683b2935b10243f987f9102e1f5c39d871b02aa000c050499b8eaa1fca3b3c4090ecd25e63a389791d0639fc4c0894b018a359401a803d00d20abc6ff44778c3611da4bcc74712f2266c21d89ad02e225cc0cc8e40935b3aa44c08d7892f3102c20489790312066447585df126e39124bcc43b12f225cc4c3c3a9130e35fa4cfc2731535266e062899584e61b2454f498d84f2099a4bcc40b11d6177c4bc498b891a144a4b3c7f7069a1e063fe878092c71e1438e4747881611044b389631ba636ec2ef87f3102e1cec220843f1ba206746d28175088210fc6e8819d1b4a0624204874692c7259c0c4843f034a066474089631c861fcc40b873b08120c740ba81568f9720643e549678882259c6ea8967087625cc6bf8967130f260475849678816259c220898711ee36ea4c3c40b12ce10ec4c3897311ee35924b9c09712e5261e4b38981806e252a4b3c54112cd25e604b8e83087625e440c875f05220a4c13c8245017e005401180691afa00dc126809d1cca1c6c3eb878302fa25fe1a882a704e6087a4bcc0970876257c4b9c069018202e24b6c0db09f2058a4b3ce83081205f478149638816177c756495f8e2a1fd420585df1afa254e01b809c9297102c483494788321054451c6770ce614b2444c16d0ecd1a06340863c88bf222421f845f0882150429c88a300ea24f620a88c69147106420b84151bbe12f4297852d07da06742fe8dab158a05cc0dd8b3c9113228c21e843f08be102c20385390832105449e85411d323ac46858eaf1a0e0694299852f11ee1b6425f8e85128e))) (q (q (ReplayFast.packedGroup 6 0x6ec05f40fd9ace3ec473b84ab01fa39fc0fa8dbd012e115403a893d0b9e0efc6648ccd0862166430b860b07ea17cc2fa8695090e0b662bc856e83eb359c7d88e7701fa39fc0b5803701421c4c38f80a300b209fc0648ebf014e20e45478453088e062474381f5083227420fac4ab0b9e0efc77981870286151c0f4838f05b103f60b5803701421c5c3c9870f0e261c7c38d86ff076a12ac6648cc71996333402f83f91dda0f241e5899f0106394c2ac82450492093c11082311b7a125c07e8e0103da008c0fa817f056e1be47198819021e09e409682650e5e0c7c7b047a78ace1f943d34fb59dae3afa7d9c415084617ca7d8c4ab1f5f10dc2bd8fa49f5b02e403882ee9f57129c1ed4fa98d52144a7d3c58707ad3e962e786170be503f60b5804101361c5c3c9870f00be0fe404283c90afa091424b8221044603f47004fa388b214ca2e9c5d30ba23e8624f84a50c793e7e27881589f3b13ac287413b829604ea788c9630135261e6b389871e213e6e0268f99894e0f527cbca450f353e5632e86c2823f151c299411b8236047c0194f918e7e1c940544f8f81de02027c5cecf04cd3e2635785e29f0f176c2894f83804202327c0c1ef04cd3dfe1d181e49efb16641f64ef388ae3bca7bdc4e909d610c422b8e869ef301bc0194f778d5e177a7b9c4cd07dd3dbe02c8f5a9edb12f41f649f3874627ca7b1c53d1d153d6e13f8f5b0e4202aa7adc7570b9209fc3ba801104cd1c062e481ef0e021eba7acc5c90ee92dc65b883ca9ea70fe41e44f218ee21fca789c173013d3b760fb8edc9d131f5c3f649d18a8e239a4d6c17f1e2d26362a3852e89573a244e88dbd1e421024205843b095606240d281991d0e38cc2218173135a39fc2ef80750d5e027c0cc8e3303121c6c38986ff1da605540ab800d01a6263413981991c66331c6658f0d037607040e38267063e2b74588827b05f63c4a790c9d11b7a12ac0c481991c6605cc7908f4f8e26027a790c1731d1217247904f1988b625ca6f9c6150a621634509c4af07d5236e22c84551d0e39fc27588da93a33a246f98409088e3a1c5098189033a38cc0b9809f0e261c7c769815500122742509c4471d0e284c04f816b1e31284e2058a129be7332466684ab1be63d244a98e011ace012404e809f008200fc0b581731cee394c71983bd0132066c0cb80db175a01b479dc1f5006537ce0c48df30e251a960b9857789e2055a255ccc9199a3cec4a98d671e923804024813f013a027c020803f02d605cc73b8e531c66036c78b81610206106435284fb095618f42bb83d69e9305e401e80a09e8f01441ed4f4388221442728c17f1ca116262bb85890c793c4e78983ac9e7f125c1e64f3b9d1217245094f238fd61dd428185de975b013c5d64f219da613c40aa800f0ee1279e27889e69e3305cc0bc8e330de2380278bc0db02c53c466b38f0f806e026a785c5c90ee13c1e2298f058b32183a781c4f30e053ba602c80a89dc704d40a082ee9dc3114c1f74edd8ae63b1e2ca855683ff07fc37a4ebf80b202aa75cc45500ea02fa6f9c71f1be5394606d81029c47027400080aa9be709fc0564a6d846239fa52dc25b01210e663508399065929060c7876f001202a250bc0750f09271622a80750171261e02c87130e3e02aa46dc3b70ee1231e055800b04cd226e38f823184fe37b2115c23104560a3a44bc71f111b0164412c27f01552086024889a903b026478c481b88b6285a40cc09711b5205e0348f048df7010437d4703807a1c0a408c43d14b5202e21e8a4090130ed453648078092225a402c457130d200e336888c8fff114478747f588963c2a3f3c66d1d71164e33685928b1f19b42c745918cda16421e4c3b507910f361da83cc87970ed41e544b18cde12c233dc6690cf519f6334867c896719bc25946cf8cd61b3a368c66b0da10fae1db83ea87c70edc1f143e9876e0fa21f3c3b707cd0ab614b82ac85630a5c15843e5876e0f923efc2a113891e3622c87f48f0b114c463477f8f1a1dfa3a5c78d0e951ce63c687388e53204439447018f0a1c023adc7850eb51d0e3c287428e4f1e14393477590321dd23e2c7df0f891e8e3ef87a28fcb1ffc3f347d7903a200a3e9c81d10351eee40e87e481af208406b474590421d123d6c7d710491e0e3eb87828903202c24046f990161be23cec80b0f391dc640b87708deb205c37a47ab902e1f4a312c8090c491ea640386248f4f201431244818f761202209c7ab08251dd63d484128ee71eb420947718f4e104a169c77505a51ca63b982d28dfb1dc416940d78e52035a009c6fd00251c0638080128df31be400946f58dea004a6f6c4451db921a61de88688a6b0ef429a4de38ce63c420b2c09902c9058604c816082cf02640b34169813205a21fac3bf07e90fb61df83ec816f025c05b4da1812e3afa05fc097017d0cc6150833082c702640b1448b8782122a1eac3bd07a90b2614f82c887e70efc1f943ef877e0fba2abc3c30aad0f4e1de83d287b70ef41ed43d9877a0f621ebc3bd07ad07e615181f897fb114c77040bd812e02f205cc097017111ee04b847a898f19dc26340bb88b602ea3c8c3810f211ff63348bfc8fab1ff43ea470382da033c38180a0998b04fc024808c975b0bbc0a082b702012dc6384870c94ef1144473457f8ae215fc31e4a73809e) (ReplayFast.packedGroup 6 0x3bc09650318d2a0caa817c61d205b10d423849bd89d626f2815c03f013940a629d84eb0a41118629d8460a04f1dc43f985dea04b3a2440150238ea61da2792c12d1e4a200a810c42b0be504f60a7813d05dd054e3ab87150b921dd404f809d02a60014135501f9dfa143280ec17f033a3c5a80dc6710b713dee0f78f7aa03311640d280b88f7309e405e4701819e13c438047118e221ee2103c1ef040d3b36766809ca02f20c404e4fa3834a3e8a3aec71f0eb940560059000a027008404850118b9e1842378c1af0de12dc61fc803b16e1403e2538106a01b15647d24eed836602e25b8ceed0ac22dc22aac4f709ea1552790c5c91e421772805c4f70861402602385610799401e03184450151401626083ee9f7f3efc218500384fe0992800c5c904cd29b60b38a6d02c53ffe12d8224902f115403783f1102e0fba7d3c06f0f511ffe2b08f888fbb01d43d4c3bf0ffd16163ee87a88aeb01147d345558aea161431e41f9847615540fc47f984aa1fe2242c5d309093ff618482c89ff70f1c4e54ff9850a0a1c1774ff3836606d41774fe58862059c351832c9e6f1c3438a8f0e89870374261848a9de70f541eb85711f413b662c185348eff1dfc3124e8788b602e20d6c07100e60bba0d4c1ad035139fe32c86851e5139de0288e53886e3e62719c023044938060248f369b7b01e41774ccd896e122a243c487015133262e780991de529b61cb87de92db016404147a19fca026a35cc041013912ae13f81ef1db10c7e18f832112d9039e0f7820301ce1be21edc5990b7502de1ed814d016d03f63498f3e816f0f6c07e8cc9199a12ac6de80690182024c12e8255016d12ae1ed84ab00de29b473f44ab89560f6c7d88e7700821e8412d809d0e263b4c12e80fd0d7201247f1802f0196036c71981730ede3a1c44d87ff1cfd1ae625583db1f6239dc02087a104b6394c04e87170f260ed403e85d91c023fe45368e7f077e05e424b8f3f0ac61ae2536c3db09563ec473b87d3808226e20ffc1ff01e91e861ed84ab1f6239dc02080fd1fe6027438b87930f4201240488021020604042468665079a3ca42ac830b0c2e17023d0c4ab07b63ec473b8041013a1c4c38f87a100de29b23d0c3db09563fcc7298e011ff23ec473b8041013a1c5c3c983b500fa1764048801d02f2125c79f856310721ae673f87191dfa1c4c20187ff0f423a1c3e9844709d61ae43b8868b0a253fe625583db1f6239dc7fbc3b51f8d3fd60c787029f6310dc7d84ff3809615bc13f80911cee01bc0208e7f1fb33f646f64ff1888e063c056420f8132036c080820f00653fbe0808665020502de44a80b703c23fb61c783b29fd7069422c89729fd3030422d80bb112a25ca7f3c09d1fcb1a4c1e54fe38202040c3328f289fc30f9c6b3c2790b1a183a4dcc839013924f6354850c87b7359c49e83db142e39fa35cc4eb0d71236e24683c7137204121edc4ab11b639dc7e583f907b5236e04b8cc9199a10dc2bd856f07ae0f4c7298051091a09347008f4902f21c6c389871911663bf446d85d3130e13a4289850f05261bb474548db8876236a4c3c3bd086e10c249ecd67095636f44c38e7f1f8a24f24e8c4471d7d23e602888f8930f359c25589871ca6254c38b870f1dda39dc6b383bd086e15ec1eb83d3002e014424689530b9e380438c81791dfa27424c3cd67095607ec2b78e7707f2261a2b7c4370add24f649e8fdf84f23c162e784530c2e3c120fbc1f70b2e155a7e4c02d044529ce1268fc9133d042e53982c8820b042c00c81049fbb09347edc9530f9a250a7ecc7210e2a02727ebc199017d3f5627d863c87b712ac30b845b0b9e017c1db803701fa1764729857d1f8e38040a189530e261c5c7e987990e1e1e4c221899f01060f24743824507b606942a385b90c1e0794342828707653f4e02f80370e261c5c3cc870f0f260f9c7e8c99f07960f242c8c54d045e164432687ed0f76159a7e7c19913593f361ca87de9f973bb47e4c7cd12a53f1e0bc84970d893f163908fc38e2a254a4c3c27f088a359c02f80370956176475f89870e421c8c384870f0f3a0f2c1e48083133e0f941f3854d0c9a045407682ff0ace04b439c87e8920701444814fc180de23fa242c3bd07ae0f5421885750b0a12147dfc4f70c793ee624b80f281fb03f47dc8dbd01823324666845b017625cc44a8189037206940cc8e871c6613cc3818e0104ba286a7dec04b11fd3eee060806911fd3ee607e8fa91cfe3ede0378784918f1c6c38986ff0e3e231a7d8c57b13993ea60b58f8a9f4f125c1e44f8b84621c8438a809e9ef71bd466346b98a26143c29e86b89ec7173c22985990c2e332e305860f073a0a2411e83f0951f3e2c05548db88b2236c74384111ec6143a4e8c6171ef6274207ec0fd142e2a3a663c71301412a3e07e8d67006e05ac6de80a10e261c7c13f893d9d7e111c743858788a616647b640fd9ace00dc0b584ab1cfe017c07e8e7707f2028438987170f321c3c3c983c9079615644cf8083048a185c2dd83db824e12342c683e707d2110c2578e870a8e137a07ece7f127a36f407e8d67012e12ac2e7845b077a10dc21884e9006e05ac05087191dfa09bc029858707b6185c24689d19f5217ba49ecd67006e05ac050883991361c4a40cc43704de15be0298fa6890f3b5405041f59e1a)) (q (ReplayFast.packedGroup 6 0x2640b581e5028605e46f84733929e02640148017012e249c7b881d306c224844d588bf044a09340a88e2c875b09fc4b8885d05d623cc891894f01320eb422e8f2f11221b444e48f7103a60d844d588bf132220fc0a880eb1be11b4608882fb0e6640da1d6c8f310ba09fc4b880990da2063c1d646d19aaa031c72643ad875a36240638eb4875b10b421285470a66181452442eb812e026423e839b05d608d40db89210a2e071c0e089c9110229243028a5507060eb43c386d0a247026471c885d224606ec0b988bea247025c6e180991c7209fc4b890e3135610b421288f302a244447c5854711ce3a127b8c3551ee1448638d809c86bb0d741b989ab2226294288fc4d902010e561ca8288a23b192c436511b860a446632f8f28a22f054445f51158132025c6d5816d1b39438e04c90e28d9f05440c789ab0eda0d7c52a86cf14a1444e34787bc8d9f1b8434486cea223370c0c78e8ea21f0e54308495f85a63d04822470180861c02134c7551da609a4132841112bd1a4e020809d0d264022764cec9041144361ce9030a1a313c486886f7013d3cde01b80591e6e0212440c2ff05f22202874c831013d055687481549f6b1c4c38f871b0dfe3ed2885c7890261442606780f4a20f0c2c164473f888a1cfa3c0c0a1069e1e0438c50eb83de080a874c4090151438e1ca8f1490b309fc41280ad0016054413247d990b62164019440d8c361032393c7270fb13b460c7876f1da202ba206ce9d081a43ac6ba8441087a372c8748e96881b3a7420690eb1aea119c86687b31c1e1c5409f902b013e39740b5817302fa438a882c89b0f611bce1d486b30de5440e14782f9052144060be809ea1e3093414950eb8c363a744a987150f6643ac8788dcaa1d7254c38a87b31d3a4324750880b21d543fe43686510c96144a87ec0d30222055202ec05b00b943ee03a8032a0bb031482e50f98e3e209287bc7b12191425e412871f212d43d6220888ca127111c84950f388822092878c441081a119a3aec27f104a1d7414750ef84fe0a3a0abc4f1063a05640068156a1db10a430a50eb8fba3a5a86bc3a921ad1c4602f83fb0e22202a184c309058943a6060807508aa33c4679903b138a0e6c1f783f1098208fc873c2ef027609740494f6d88a23db2872c31d04d527ee4fd8510a1c739ec71f82bd01b641f2870c147012503e632c80f893df00544f750df8892249286ec6db0c29436e0c481270a7207a286cc44100b21194388c7110109435e359834c8e8313c4381440f8e421c547a4440d8a823a92007c40d001e103c0ac831d0e821bfc1354159863a05d40ac50d581be065c0b150d3860e0b12378c1830de143460b98154a19f3bfc04f50cda0aa3d220dfc1d5037e2712865c0bf03923c32864c53b087e119a22fc46508be11a2810c4192041431e14c83870eed164e117854d0b2543161b486c8a17b116c03a859f07e1265604c84fd064e26527f0c4452179282630e843508e91ee6063854b14111dce219873a8e7f018c38f87991fc202aa209c5c9063a104c3b9873f0dfe0564006905088e7151423941579da61d540ab826503121ee2861c03b07fa0f22860c041079142fe21983d29d1315342e38e890fcd42f63cc871f00c6416c05490bb895e41a285cc05f07cd42de2be85f0a0cb1444788cf110fa140ce342813d09c90b3e832809e82670bd4819412b82660b3c0954dbd80ee36f285ac03d013620c484350b394821c4a858c44d0e09426e1fe805908821c4c38b871f0e1e02ac0548085213604441c5822d05fe3d72857c171148142b60a384e6a157017c1fc808280bb01747b050a9897a1372811d02305613df62298f7c932b26540b350a787fa118a852c0151c6511ce2258472a147013c08390a1805a089284fc44520b542762208462a127063c7744acf957e2b241e38ace971b197435f46698cd20c0c394c1110e512ab65568abb066e2ad25c5c0cf007a424c0ac4b878b32183c144807507e12dfe5bf8b97170e0cdc5c64b7f96fe2e2c19f8b8096ff0cec1a28b7ea1370ff401d8082a133110405550978f621192520ced30e3e111c52050798e2a1ecc2324a459fe241e4390800314891e8602087a0a12b047401950938e7e1c64050509180b2029a847c7070c49423622080ac815f018c22280ae97930d2419e8bc8a1171104232508980821cdc1e45087887a1192842c42b0842420e33a86730c15420601c907f80b2021283ec04f020141ee06c81008df70ed437d50799fe241de768876ea0eb31ac6f68d00a0e72994048507180320054092506f8e260272836c5dd0ab20f62835c35902cd41a60c4852e893b05cc24e506782f23d24832ceff0a1d418e2788510a0c313ac21f8774a0bf018c1f3505d889e11ca470c8e10141416e03183e4a0b313e40ce852e902f013440b505789e2222223bc3c908ee143a82ac83108cd05160a29053856a0402828c5c904d5413e0b98822a09b0ed4020849702f2026c38987170e321dc43c98efd1f0e0f32825c2b11ece04ba824c22f04a117c62f8841b0bf1411e27c8164847300cc472823905dd411608881309deb18dc318823f1de91a5e34b86990861410e00a8023044d410614381a3017940fe1fb8462a07b191c33e46918d221ef281dc07508aa3c3281cc65d0d8e10dc256503787020eb281ac1112067) (ReplayFast.packedGroup 6 0xaba22fc58d142614ba157c11d1ada117c12d8e55055e11cc70342af823a35b422f825b04ba01240a382af004201a47f18fa91b8511ce4798e7d03fa3a2c7a48179092e1c5c38c87931dfa402474884350c3a11cc23c8e8f0a723e72479c1fd125a3a2a22fc11d1ada0fbe0a6809283fb07f438a87b307de370c220811d1ada119c29d8e8f0e261c7c7d3845e83fb07f408e8d6d20563954025825b14923a141fb8e7d0b060f647a488f2949304746b6902b1caa012c517c06f1e55272609d8090938300fc04d43ef83fa04746b683ef1d0a0fdc73e89ab809a3eea1f7c11d1ada01a466d8cd908aa0fbc26080c1029a25cc04981a383461fe24c8d01708cd07f64c887b3023a07f46b64991823a35b44c881fd88c23a3c7f581fc93231c5408e8d6d0f621c7c4a7902b1caa04746b68991018226aa4c8cf491c0e04746b68cdb19b226444d5c2311b85264609f8a1b04ae3fa24a7cfb71d0922fe3d8871f0f661d5c13f878ba02a209213ac4210171047613a8e7d007604741fc83fd1d0a3a2c224854b0f1603146e1809d0e261c7c30d858721621664747841b0f2f183c223879584f23afa3c5c2751cfa04741fe8e8b0c27152c30d8478823b0474745854b023a3a2c226811d1d16184c8168613023a187474540878f9a021a309ce910c2605ac13a8e7d101239544a78e07009e05cc71c80db028622fc081477380b229a2309c94f1c0e047474582751cfa0ed441186c50f4215642a5848d0e2609d473e86c90286137c85884150832184c6e180c5158e141456746138e3e1e2c74784bd1fc23a1208ec2751cfa00ec80b8773023a017c74280570f51047608e81fda116370a08ec2751cfa0ed43cb80970c26156413a8e7d00761194205843b087e10f47478e85034a0efc03a80bf04f20a1c142809d0e361c5c37f870f04ce02140f681fd048a39540278225056e16640198795023a0fd24b8c03b213602724a7c2751fee39f245fc48d2111184e13a8e7d076a184c3cbcfc71c0d184e30987739d1e118621f84608c2709d473e803b07961e5c4b188be89470f044e0445f84623a1213ac45f04ea03143094485a1f21c4a22fc037016e027438a87b3090a117c742807d04ea1f740644485a1923a3a22fc4851d2200dc04e87150f66202c74587730946395213ac92d016e09d47428037013a1c543d990c90b0e3a3a13ac92d016e0fec242845f04ea2a5222fc43d07f60edc2428e91078a160c0298ac107ae1b2456385db08be204479187b28ee7160c3b9492d88663bc2309c6131b85249e26483ee92430edc27584430ee112162bd8484912301447d5448591221214479c4a71c0d22fe78781731c72174e27c901c890b218405b84851d0a174c0bc90b4912310dc1e9488188962172430c44d10bb152c81745d3890a3a1421b83bd19b633641fd8e8b0af618741e983d7091a174c25380170bde381c3548f9502f23d2434b871908963bf474785f989d6144a242c5f9016e12142288e8f09d614ec40c80510fb6381c2469066903310dc3a0c57b07ad12162fc80b70e82121440c801500a21ea47038e8f09d6419c42ac48d0fb5206621b83bd19b633641ea8e53091a174c703843109d2419a242c43719b6336429d8e8f0f52005424283d48fb710dc2bd83d28f7300543d44741812e007c04c8dc31c7201640b98f0f0e261c7c3d487408bf310dc22488190c3a11c429c85f90f72005c04c83d51c7212342788173059d17e621b857b0bf11ee622483bd0d2e1b0c7ca865b217d1e463ab90008f17111c446478787f2416a3bcc4bd09bd1d060518e8f22221cce22380a889571c2c38f870d0eae12aa309c4330c263bc2394c54b08f1184e21980c71ada00dc02c809d0e261c7c226861b08e2152474784471049128e2268433077a336c66c861302f205cc7038e3900a202641ea83d70cc2128c4ee843109fa15c431e46138e5200fc050871b0e2e1c6443f874f0e1e3bf4309844d0866186c23885390a1e12341ea801500a201343c28e071ada3a14126805f1f1e082a394c5d903f609dc22684330ab2186c76d847107ae014470381790d9f075458c461388221772306c27f1da110b61af8fcc8847184c211860c884b036c0b043ad877e01e479d435d897e14ba175c64f10d907c633280fb1ff905ee0f8802b02f6217452881d303be22fc2848a2e82f707c40158a5102f627243758a490b6a29320f8c42d0132109404b81f1066a0bac4b8827f1b560d7418e88bf13561db44308a5510ba23cc0ea8a2f0a6614746ef42eb929e07c419a826f0052005c04b90e313560bac4e48927071e24b411242eb866a0cec5288f85149107c68918099012e07c46d582eb06ba22fc0c287411b390d7604b809902e636aa175c097013207c46d59123129e0bac7b88367222e26aa175c189012e2724175885d01923cbc03e86d111210bae04b81f10f72152c69a803705d605ac42a911485d7025c0f89123083a005c45f80a1030a1c5c6ce87931e7e0f5c6e641f1a246253c04b827f12e2217417588f3075a01f4064845d0a9628bc39989c90f2207c40c785430fb61f843bc878b0d9e40dc45f82f306da26420f8c3ad006e09fc4b8885d05d6448c479873313921e444a78099194632943c388bf01420db41ae81cd1f6a26443bd889103e20bcc394478790ba025c03e80c90a96)))) (q (q (q (ReplayFast.packedGroup 6 0x61415e8104a06f12f40d2854707eb14c41fa8607017d40d61d881e482971a14177408b8096052c0454f3f84aa1fe479f902d8ce2139280ec0c100d23ef23f0ca171cc11d2e3a587e0a0373ddc7364fbf8b923ddc70f47c1892a123c3e040dd89420372666c9dd1f7d055e0ba81568d4712dc31e43318d460cc22c8c05f087a00ec3d987b10f6a1c243cc870f21860f2c85c85910109037606e8ccc837b06f4299501584923aea801ca171d59259e1d489669feb1b4c3534fd58fca159a3f7c7ef10253f3615e90a292b73d7c4ad4ebb9d761f9c7af87e29f931b2c30a4fad86da089252dc04b14b51d563f980050eaa4002797c29f0546089213dc27b04fa1bf20c1c18302cd3c6e11182251de30af41394137826e03640924eed8b923e02209c4f102ea104a61fceed187e0fe467e4eed87fa0fdc61c4a4988aa29226e1cc931cc1333e6ad82578ac221fc77341af88b206bc12b8168994f3ddc7554ca5878e144a651c5c91241324e01d824d0ac2081a647c87f1f11259e35889670bbd32367bb8d8498ef3aa41fc8d82836b0a1c0da8da0933717244cd4c6d876a3c82114c2530451317e06f81689337266c2ee4c578b363c6a4cdc99b1f01314e06d818320f917762b085dc989f025c034804b11c9312600c8fc898470a7c1518226983b01040b98f1116c130660388eec96c313c40b9851094ab06bc6d0802102d1292633a867700ea0fd250dc19902c9284e29d85411b11237e09f8a1a904310f421f8d7a900f01040d9d01708c904e603881b3097e036409c81248f0319d41fa472d89e213ac72446f78a22145420483c708c511ee15282a102cd0d2e509847b0f02314c37b8c5f086a1cb414c829b052e010404e88210e361bfc3c18807189e099430c817d069e0d2c354828b0bde087410b8b60900f010404e871b0e9e11ec50986f718be201c46f8a490ab23074122861d018e170423c84db01251e06509847b0e5a09b462786f718be10d414c829b008202746e188070e36170c2ac874f0dfe185c46f8a4904ca17bc60e828b06d20d7c0638ab08def11ec5098c7688f71bdc14e8299053601041da809d0e361c4c37f86f500ae0314797847a8def1e04020809d0e361e0c14c86f71fea323464990d719451e06396826d0dee3fd46118c988e5b284c3c0872d18a60a64020817d01421c6c3c190d718d91cb65098781191e317c14e829b00820ed437b872d189a312404c817f01b60274496871b0e261d3c37a805714aa329460e4a5598320a5402f88df18ae29546274c8f94261e0463bc29500821bdc3968c4d1892174c633809d087e14ec38a87b308c2429c1fb8c1d041e315a12bc0210171022e12b808a8f031e0421a8c76991b1bdc0be8c9298ef152c82e40c381863bc2638c4fd1fa930ae03480c119891e063c08559100e3fd437b857d191d1e066388c2b016e1e0437b872d0d5232646408fad1f9d30ae63886f71856324c3c086b3194530ae3968c2b18ee1e043598c8c985706640208fcf02fe174c06d8421083210ac4b985f70d521e046678c2b0a7643241fe87b31f8e1c5424681432056040c0278ca69f8f0f24424c84908d131c614e8299053601041da8c710dee32640cc8fcc98e33f1c7fa86f70e5a31c27fac199053a0a6414d8041076a3f3604e871b0e261bfc37a826500ae09e46d04fc7830a3f1c611804f057a089c64fc02d028641f2611c6f7191e40ac38d87150e9e1ecc46f90c918463fac64f4fc7853a0a6414d8041076a06647e784210d721c6c38986ff0dea015c79780be9b870a6414d80411b8602727d6c419085617da7d5d01721913e763d990c88f030a6414b804102fa1e02526cefd1379208602085c3149a20827ccd0550135087e00e8031043d3e3e15982209ef7198c7944f71912a3eb279fc67702420bba79dc67520353cbe13c82649e47061477181e09de3113c50449eb80820fdc4f590869dbf21242304edd85ea412a76dc03f1ef5206e04b881a9c4711047114ed182e64342761c4f31fe92e2e0b68b8a9d230bd481a48df8072237a3c3c4450f0d05662788158801f00440074e8f8c8619f2745c54521510516024814481af0a7406b448187721202742c0451e7d39f6222905e9cab0bdc81e469187121a42729c45b2081333627a8ccc9c7301447cc49e782de279a716c3652235381e2ea8edc900f0104403410b821608826e1cedf04d527ae42483ca90430a6414d826a900f027438d874f13d50fce12d8092841f01bc70083bf028e012406d817f1fde083c08088071e5224b41f984c1032e04921f9c06f100e2084761867707e535b6810835f0bdd29560278a5499b705248294cd982fe066c212838d03c932960638cc4942732943aa8a12994b010483746f782e6413c37b8ac0959f012409f8e5095830a7414c8f9e91a7234c3054013853a0a6c14b803d02f2004c07a4a699dc6414a396c041053a0a5c7a484970e5903f602080fd1e91295615e83ad1dc641f2528c54108cd27ae14d8297007e0822396c17913d61c5a362c3b50d89004e3968012949b1bfc89048df85360a5c46f4a4985360a5c01f820294270a6414d9002929f10f41fd90b8925b0604192819b02c123ce0ce84f90302058a239c4eb20cd07f63e889631e91047608e8d6d03fa253a157c06f0096096c79541fd83fa3a2c08e8d6d018e) (ReplayFast.packedGroup 6 0x54388878518f90f461e8919e96930a841528b4887a3468c1e887da8c7709344cf43d187a20b5402682e100a6097c21b8017002a18dc31d82a1054a46948d385cf0c2e116c7d28987233609bc27f8373033205828d3c5472136069429886070c0a16ea8d2c63b05c6131c265909b0b7a18042e051a3802a1e128d0c2791e1111ce29d8472a33f014c65c902b0e2a1ecc38d88b3049a0054405828f1a0209e475c81890332347c7818ca0a2e3025c8b8519d98d641d475f8fb71885388e3d987b10e2a1c7c711519b886e15ec2f75199853e46343a38caa9d9f010455ec3f7202d1d1e136857d0e8d2ac67678eec95532aa4558833f1579465e61b824d195d46562088512a3273edc66f4d1f9a021ea468f5191995e1ea465a518b85420a94650918b1a3d2836151829f1419463e7fb8c7ca31b3d1461883fb19bd3d161fe8f44a01f0a7c152900e9ef30a8c15283bf1ef106be27c81aea2e301a48b8518b89f205a28c4ced302b1060e06d83270305198e331863ca30f1cbc78e84b0a30b15648c04885910a027a8c1c5832303014425383d8912310dc448517f8a6645f62648536a2f7160c2e05179819e3b6a8bbc6870c7945d618e8e3ca2e7036c0c15171877a01344724b49833202e4210816896572d24584820116553b2649c820112a105de0bb82ab1d920282645cc8b19120bba60cc459183145860bc9160a267066489948bb8c5a22ea8b7c67709c137960be8de4a2db05a40b1818106593d5e3188f56a2d7061415e8374a2d305f40b98e36a2cf0db4083484d830a213281fc4f10a2508f621e903e847308e411e82eea2cb3f0c3d951639f4e3ac28b0c17d1c09457e0b98a40a2bb1124238515b863a39028a6c2ff00b23afc054822d2299456632986c2a2af036c0bf8166903b20740b151558812102c5014f11808205f47889150a2a7150435986f6a2a31acc4de47798a8e1de28a7c041210d239e2a2844911cd4536088838b1eb9452e13c8f80a293036c8a3c17f02011276065849c909321241e5514582e6369a8a1c0dd0c7906c60d88804a2830e4c308513f80de380289ecc511bda32ba7e6c2a51f9944ee33a86710b7d11d62278474a27301cc62b5137a26e3aac1fc8d84a26f0fdc1fe8d7ea26b06640b45133830207825d6c17f175944c65d986e5175d44be67c83f9187544b63e489bc9d9b067453b45e39d9a178a526ca4d0e3144ae2238770a25316643c284531efa0f6c2df84b90b021a144ee88d31b79449e04e84410e2a1ecc52851258046006c04651239dfa144a890c1a70a5d446e31a86be909b152c42651178ce6108a88acda702da365a888c02d0036042285fc6af217d438e208850c975b036c5d650d18a9211e2861c9530f9a25b285fc9530e36428e43f8f1ea10f11040d9501b93a239a2766c0411d99400e6de87a8918f231c04e4f2598e205a278dc04108821e2e04e871b0e261bfc38f878a9b8710fc29d884298a717042df85530b1505c618e817104d2331a0a4c1490952139a333c2bd18a50b0e33f82c30952199a043c24d010e40aa666c58d0b79329e7db8e60952b0c74134408b80d203040458fe894ab13e452a43f5828e296a074ca1701d107b61c683570fbd047e0d2811e81d307b407483f5152a010404e871b0e9e21fc6e18b710b92406a63bc4e70942131a0f6c0e90082027463b871b10fe33340a183f503da329a18bc685062d07b6020809d0e2e1c3c3898799009e03941da83f900be333c37d9089010609141278559091a428c78d82bd03da022437a83e7021e3c927e9c1791f7f1abc4704fbd8b923dda667c3f9133d333602080e9013a1c6c43f83f518ee33341fc8ca78b92329a666c0e90082027438d887f07ea3fdc7df4c8d86d2079263bc04101d2027438d887f199a0fd42e48c8c952b01041fa8ccd013a333c38d40e9999a0fd463b8d831d523f2c735805f00820ed404e90890e261c5c24687990e1e1e4c4cf808307963f4c1228249024e1564326844301123aec1f4847f022a12c43e187e50ace154437a80e9152933361fa90030182053404980691f7a116c72989731e1a067c13c899b1999400e0a680c107ea345468c809304ba3fa27e6c29f020d33366588cb30ff12a567e68e1c87eb285c1fa459185660c5a1fac3f507ee2a541fe80411afa027438d887f0b92164254ac0c1029a024c12280c100d2010404e871b11660a3c13c845b1e1916467bb8d7e87eb010485f8a95199a0fd480185911cca09348158f090e2e201c13c870f087e250c75680572135400e6be8d5f210e20c48154ccd942e33321fac45500ea0f74020809d100e1c5421f87b308d214e480181a5097a0fd2666ca950082430c2c88d011a060274403871b087e02244598ead034a151c666909b04f20a1414382910746434409e81e4a1a306148684ccd9c0e3404681845b078a025c0108015004a10e466690d19fee385a861d0171af92a56060901d04e22a5285fc09d216b422438a87b308ca11a4282894aa1531a1427250a783121c0a80bd017210d426e22c81a5017d33360a180dd199a422e25482c3020d417e0c280b6a0b702e40108101060a07820b7c4f1092e05bc287459180761c44405824d0b21414e33b86730a61412e35b85e2a06f0ad418b468180ea40da2dcc2ef04521a042dc5035830a40d2820c143207b)) (q (ReplayFast.packedGroup 6 0xe3c1cd81e8933f25b4609497f982625fc4b6c6e512d925fe36e8be292db1bac60a493d8dba1b8c5ee493597262ec43708bb28f471e8c40a47a7818e184a3c5c4a712fd1d86391879d0e1e1c8438483f90f0e4304530896c830713f40c1475b891a24f23a1c05901561c9e39385208aa7154c7d0474184fe1e2a399c0e901911a2e1b986c88bb7153c2ed868b0f4d1a060b98f0e8c77027c38d871910fe3bf47a185e08ba30bd407782b08a4f19b42a690248a47013c15e822688cb17442ab438b8a8211a20dec04b1c6602420b6c5270a4610c20a9c4591c0e18f436981bc822f016439940958e861d6c5014083871a1a9a03ac715013a001c0a9405580920a7c152813f228d011603a816d008a01540418095022e01a47f58b49198a33b464a838b18f1045e04182e105be0a2462a827f05422a8c14f8aa1012a3edc66f8f8b04620cf43908cbf0e2a40ac8cc40958e824632041c09519560a540414095a0561c4c38f8083018231541189192810711748c68a1701910156022816d00ea020c01e8465022e32ac0418f490e2e1c3c07286811862015404a863b19bd1a060348feb01822d246768c9507173c0c0c48f18822f045c6188295809624d208bc0831e921c543d987130e3e118467690f518aa115c041803d0d02405c66f408398360a5463c899f009e2ddc04e871b0e261c5c38a86ff0e3e3b4c38787b30ec230c42308ced054632540b984f116f2061465f8159063a05c400491550aee020c7ed82ff071608b48a6811696f30a7c152864096ef0a7c1528003006e30c409f907d02d606140bf809f197e32548c48712933f267c6554a8d88823afa4cfc03f013a1c543d987170e1e118467684570ec230c4126907f133e31543408cde8ec3027438a87b308c233b47f58465a10e31521e8c0491df10a8e27c82a1054a0f420d9c5990b7d0116022816d00ea2a34151855908ca1d8461480470366463404e81430e2e1c543c987b3079a12343bc90c918811d86151855907fa1c4601d8fe688cb15f4151c761009e0a8c12284650082027438d88b3051e09e47828f45202e30da232c3fd00761c4486c8b7718b2370c7ed846519fe015c13c909a96ef0b8416f809505123c123b0c76118520ff401d9017210e370c6578c510fba32d23b0c2d505c2097c02381b3231a0ff4815871b11663f7c150829f05220e8c3b0818506ee0dd42f483da8ec330b41d48c46836706cc80b809d081610fc38d86ff1f0209e47828b7719fe465c61b909b00ae3f6a151c2a3053e013c1124465851e1d7c3b088b30eae1c3c3db808508ca002c76b4a8d808a2a340b64b77986e465c86c8c58951b1d047a28041202e463a3a0c4530b9e0b8416f8617170d02b61268f08812b025c15182a5077e43ea022c045002a00d4024804b012a02b4220809d0e2a1ecc843846707ee15047db8d06812b025404e871b116603040a68093048a1d0455e8c7c812b027438d88b301822d2404a814d012609143a08abd192d1d0681d845584f20a3a04ac09d0e2a1ecc7f5874107ee2a3421d845519fe02546834a8d9fd625cc0c48f03142e33fa3a0c09d0e361bfc0608feb0e8225cc786818904f21c0c78184111f0232d23a0c43b036501160b68045126a3eec6288047015b3edc55e8c58808b05b40228935027e3f3424682a5053e04040c2816b0d8a0fdc0568fb7195d02b636283f7008e026c38b87190e2a1e4c77e87b3079a3edc66191531a0d01160b68045151a1104020809d0e261c7c3a083f704fe02ac0568057031231cc5bb814d012209147844b7799223fc48c8474180820274389871f014609fc3a08fb722792a3614f8746808b05b4022893585460a7c2be8ffe8e83011c843404581460b8416f826f0512011404c8f790e820fdc5bd474185c2028c16f828904de0a7c6578cc30e8231f2022c2e101460b7c144826f008a2dec1fb827f05420a7c5bb8b79126a2a347bc8cc296f709fc5bd4045995231d4648827f008a05c23a0c27f05562dda0b6c07519e2010422e80e918d6110413f809d0e261c7c8ce407580ea11043a0827f02da310c207c0591f8a02aa0b6c74102da3084644416d80ea1d0413f80a302da103c6218f490e261c7c6f690751ef201bc04c8ca11d86347a207c07504fe110402c840f015531ce15082a5233d30860b6813f201d1d0621b816d0e812cae7a4809f18ea05ac77c4aab95662aac19b8ab880eb05b403a881918d501d60b6881900e92a961fd8037202d2a36155831d18e51c363868a8b8e2a40aa03ac16d077a0a8c1528097006601d46809171188600dc21e83fb013a1c543d984630a8234820b6c015009a014c0b68a8b18a2307c22e82e105aa097c064824d0f0a31641fd8a8c951701340b68a8b1886016417082e305be0b540288c8b00a632e42208035002a07bc04e87130e2a1c7c3cc87b3015206243c28d01076e0fec84f86f508c6146c067918a951709fc029804d006a005422e82e105be0b5414f857b0f0a027412f80c905121c4c5458aa1154a1c7c100913c87a306740b44177912e1c4a0b6c04d07a2310c0268053185200d40288c21086e07bc0b6826f185a40340bb416d8b9e01340298c2900a2308416a82e104be0a7c8d18c251f5e05b42bd861723360dcc59551a385420a940cc919f830205821e8c3d100a6014463a824d006a) (ReplayFast.packedGroup 6 0x2afc02686390c5e162c024803504e2266c67a80e916fa421c7678c5896fb0fdc5be8cae99eb33d463c85c91fa52df655f82e105be03a41fb85610512316413f8b7c93372afc6588ce701d2266c7b9c27f18c114ae295839f02420cac31a84c69ee31e1400a8f7d0836175c1ea83d7090615fa39bc0410e6e0f3277dc3c1077a12b25d5cb411df62d2a5d1c6a709452c9e36e8b26961f2c3436e8b0e973f0c0433e469f8d3e3bda58acb15173e2e8c5d54b9f8a1614245cf4ba38a0e2e8a544c5950b7917de20b84290bed2a0e5448a829edf0ff44034323870e0c8a0bdc8c102f600ca7a3c41f21d9335e7a78cd696a710dc7a34ac98dd21b7c5a947a3816e358c1fd8e7488031e8c2004a8982d62b245444f4f882a10642994f4382fa18ea743c11d0c7614fc05b4b559d0e0a225a3c6e316a92d0e5a18b450dba2d1a780cb4d0dba2d3a77dc6e9169937960bc8de49df319c433a85bc9ddf15f42e04edf8d5e154a76bc6b30e3a154a766c6dd16d93a36285850914013a2601b90c29593142c2848ac89ad31adc58e4ad3884e35a2542c38d06592a0e5448a850a0a2a0a544ca891596141c5694b15962e2c742828b149d07098c37c4e8189d614ec5a44e7b8bae10c273ccf7b020d38de35789bc9ad310646b44e358e3e1dc405484e920d138ce3c785749c4b234c81848bf888222fc233401180224002702c21318ad380e12d90e09be7129c8564dc18a7a419a6dfc09708b63bea105c039010108161058005040935ae727831d1c4918ce31486330b1535a678a832d01b613f43a147fb89d6111c7b74095812a1fea3bcc4bd08a2050c2a380dd0f521de47b684e50952165c342863d1b7a13dc8904d21806e3e5c73e4d1f8b9e115c4c34d15833225ca340c7b30e2a1a0267fc2ab023933c62a384f91d99335e225847099ab0ebc3fc4cd389d6111c826470180c61c02668c41919730ef48058ef29883106c6204c95850e3682268c4d102e642ca62bc3072231304e14f830705dd25fe1098e7e92db25fc609896d17c930b60268bdd80de02424bfc6cb12fd24f6372893c8d07094c89c45818c360f6a0a4c68302910b0e2c082c2941b013c845420f84a6315a02ac055041d19460298a0c8ba319442e844c389ea130a40bd171102d04de035813691bf030446f4abf808a34520ffc04303fd236e22b8df28ec3157c744474381323f9234ec04711b50c7e14c831e8c431a7421845538aa602dc310861b0e86031423c47438aa6152c05b46219b821d847418621088e161c31d46218ec23a0c2a980b70a962f742198e7b008210646e087430f5229dc02b8189033a02a43108e368e871d847418bdd1b82154c05b861b083618ec55f8d6b09d6105408e853d1efa166478384af0c1609e43658742957f154c05b854b018e053486f80930b5611e23b0c553016e152c5ee84331cf6106420a8dc1185a18ec65c8ff71c0a1d846b580c7157d1d862a980b70a9601043b09007212606244d68e36957f325455f4cb98aa632e405b4c2d8aa602dc2a58c2d19730fe43d38d6a985b3fdc7f08c2d196b1c4c4114ca995161c8264ac53d02392f762a980b70a96154c85880b68f73151485841f1809a160c12d83d9044207c449845538f7235ac2a9863b17ba38dc63a868097bb1ee46b585530c762f7473d8c951e1e31d638a8f9c8f73154c31d853b087e31d466a87b91c6e083c8668e048f732f7473d85530c7626ac6e08ca914823d3a2a9cc7517ba39ec2a98e050286129c3bc45538f7231d45ee8e7b19ae33547a487130e3e151c3d487dd1eda015c6e084410152062453b841909ee0f542a983d68f731ee463accb51d062f7473d8c751ad626ac7c58dc098eb10f41fd8f0f0e2a1ecc63a427580d203040cc82751f9d32d65ee8e7b195345a464ad16118e701440a184a71ca12f7622e8bdd192a35aa5eecbdd19523a0a5eecbdd1f4e18ea5eeccb50f661c246398bdd0aea381265acc7308c132a622e80e9191637025eecbdd18e70fdc7db8e8297bb2f7471b904f0e2a1ecc6394bdd99aa2b3c2e9820f091a18ec7418edf17b931ce22e80e918e63702650c51b0c75325e0318441212d325605b80e91b8211041fe8c7500b2110487c87b0992302ec7298f70985b38142e99168919f0b3c38d848d10fe41b23cac5d31c5d18ee4678dbf185a324473c8fb11d1a1e5405b84410c76380c01e87408c7730b46488e791f623a343ca80b72302129c2ac8acf023a38d42a086af02e618ea467ccd119a630b46488e79009a01a47f480c1119d32466168795016e3edc7678e8099170fdc8a74c8980de096c2c18931139a21a420a8f7298fb00e4126808498eb2fe42314c7397f24272621c24d210131062eb8ef2985b35a43ca80b7006e027438987150e3e1ecc4058e810f0a285c02b90f31b7d20663c28015103130a646982888f2b1e54610c54b21611e5621a8e8d023a1abc3ca4c1b87f21cfa3cac61b086a3a343648bf5086639e4020841b0e5203140638dbf1ad202744c083f90e263a0438f87951e0d1e2e028878a97f710cc7774bf98a8204725eec3f721812f5e35786b702392e1e00c8f8296f72fe45eb86e117f52dde7ab832a9693125c8334aa382f23c047a44aa182fa2702057c419082a02bc85d909e84473eb41114a618046006c0474a4d82f23d243578a4c9407))) (q (q (ReplayFast.packedGroup 6 0x1c4c32682490f32253a08fc1fb1c22010447f87050852109c20b8031003a107c1df8eab1a3a346c6ed80c101d2027489b8d850bb2422438887cd0e26017c2ac864d048a09243cc822520763aec30b83e70bde110c32f86c30d2a047c75a4e1191fe1c141de8e9f1c2237340608d77077a0efc5528e989c231c141de8e9f1f260efc74c843d11fe009405180630192209439087151e920fd47084f93877a397c1df8e990e0a3a7c47f8a73205635dc38980c10e3e08c46e64317827a0c5a47fc705077a0efc47f8f93109e44dc74c83fb1aed3e4e47f8705077a0efc74f9137109d23fe00e802511fd1c162a58417083e1c127b3c8b513460d044ed4e7b88b2025c27b8e7a9ddb084410d80329d2306040ce90469be3173c226900a9767065c62f442f82f210ba0fec1fd0a252ebe5d78bb30dc62e9a6aac555086e0f5a6a8c10720d239fa6a4c44709d63d6a69bc7eb0f96150435790e31eed25ee1b283051fd90b464bd86eb12ed04a617a864f04020ac4776876b05a23d0409448a782220e047b0464b85ea03ac3258349114d327e08a8132978f41e404f499b9be215046f546038c0a071c4cd8bc707620e4c33986390c06186c0d680c8984f14f429d8e4c978f266c0ec8bc697a33d040954bc787260ec4339863914ca296c30b827097731fe483941ad835a02fa5cac4ad026e1fe47004b5385ea44724eac87513aa22c446688b905ea3a440778f6722392a3e7c9867c9337185c13949178c8e03ac48b8e5491230c141b083b2847f19d411f82ee8e83182c11f86108d472f445fa833b178d00462e4871b0e261bfc00887708c3f1abc2a090868adb173c30b860a800b139c26f867f0d45000613f87410b9200140008a8e8ad315a430f856c8bcf2e545dc44c38cee40b21e4c54113363e2211ec3c91a96355411e8d5307971abc0209076847b08f44308d4e879305e469b823d0f16353a11ec1791a6e05f46a4907f212a130c1368d47007e40ac38b87150f261ecc11e8d4b07921aa42f58d5516a6123484e43c98796224211ecc27079211842838d51047a1f746a643cb8b9e15642f3919b1a96309c1e544c3a0fe05ac0bc8d3702fa352484a84c31cee352c2ac86fb184f0fdc84044c38986185c2f844c38d7a1aec6aa8c9f215a351c2a08c27184a40ac38a87b32192119c6a8843d1a9a42f4261863ca15b0af4888895a993f3554354848d213a351c15e8c9f12b542762a0902b0e321c5477e87b30a1a10242335095a0fe05f46a481791a6e05ac6928d550a8242546a39097807e422a84ac2bd028615f483e802d12b5422e2208990a0ff05e469b8d531aaa1504357907f1a8e00fc843c94b132141fe83f91831a95420650b8d4ca0ff354c22e804101d227dc69250778b92241a83acc03180a1bac5ec459f8b3e2492836c1db0121415682a902a9e1310fc29f8990981b0fbc0d1c19f0345302e13f8f0897bf19dc33a83ec976b302c60686eb17bd2e5e078886c86270c4c18a84e4972b2ed45cb86dd17292ed637286e117692ee65dc8b990dd62eda834d167020515562aa8d1ea09b041c1538204a0771df413685f692b709b429147bd92b61f9a3bec6bb0d7a128a3a4c2330fcd064e1c387bd03261d243be50258b9244aa811c4eb20c9407e29d90cc94e70fec5395017a1b6082a40bc0c1102d403e347832288db112c2368430a01b41dc84945db8c92176a39fc0410e7d168603c85a107e1402e30c8610929f3aec4a74217842e16da39fc73f20dd40062758f890d5e14f480f87f69fff172449b4477808205cc27884769fcf1adc8324fad8d7618f2772c29707023b947d64fe585fa19147488f6704313f7e1c98a3c9f5b192c1a282ac9f2f0c2c32c810b1cfd17462e88f6702653e0e27b852c9ef70dc47ba4f79822a04c2094c07f02513dce32c910682bb05744164f698cb20c2c165412382464252797c36507653c6e08a847f01de12cc7b4812e9ddb193c100902304a13b9e773806d00d6439a773c08d011e095409d4cf58d524192667c3f92171231e01f88c6995f1234434476788961d9a637c4eb0a76419208bced5022d31a60e98be293171aa44c54c4785420a9489a4c37818e43425fdc1cb01711f3601b87cd01390f5626683d48f9b1f346674b7d87520a421e8c29f054a0f42595c87313d71b94435481f818a2fea380c3b7088a1c0231cc6170c3618e43c8cabf103e1e4468d8c3b18c200dc4a9871b10fe1d04405c40b1eed1e464f58791006e254c38a87b3101627dc62c4791983e30dc031879093d71e1402b8791165610fc22089ea9657254c389871f0e3621fc4128f1f0d5e31ba3c8cc1f088209fc41287410e4200143c849f788821d024f5c58718d1207e55f8a17103e346c85f8c3a903f207c61b89f7188d207e4a987150f66202c68390bf186d18e630b861b157e18e480e804b04b63cbc2ac86511f6e207c7b9827f18b227ac62a481f903e33e46308ce7008211143a0481f903e316478d8cde903f3b3c62a8ded103e3b9a55bcaaf066e2ada4fbc43d0b9215047bb899b93ee119a31ccfb70c2e186c55f8639165633e4658899b22e22ac46304b2b84e22afc595809700d2030441e88e496572cac38d87130e2a1bfc38f87b316fa31bc62c843d14a12df61188caf04fe3bb2558c27f156208c2595c29f054a40ac59546399f6e) (ReplayFast.packedGroup 6 0x54e1de83bf13ca26a419b87a28187176408983bd083e054c1138a090be619c432980c309aa40bc83f84a30d2a21e44c7891e90f3107c2d6856c818721e406189190b6a282a43cc67100620a7c3be8e7f0afa21e47cb85e9125121e64bf9094818719c448786850ca60ef443c85b50b5a4254061896509461a5453789f114b21b9c1ef8a37099e28824b2c3a9197d030e11a85d9077a1df413682df20fe097c0618288921f0ef41df8cdf0efa259243cc671003a00bc487898f123e136c43c810701de0ea44be498f8dce24a4302893292fb0ef46fe8c790ef917ce0a9897d0be6181430385b68be725f450481130c2e10a420b85f30bee299a4beca09044e044c2f2898f044e054c2ec83bd078219cc1ce8695206225f416c4a0996aa28244a04c0b86063a3a504cb55044e17a44e9497d910241fa113cb55022641e41138617157925de53a86e114e125961de83bf075239d20a9c15320f120b634d91588bef1bac3728a790bd229ba0a9cb550226054c2fb8965105a089c168482d822620b44be86730efa18e44ba482d8dca25d42da89768bef054c5aa81130852107c85685f7105a16d430845f7877a009420f86730bee1df405f827f18a920b61cb86298c2e274a2fbc5d9077a19cc3be8617210241fa1cbc15d0dca299c2f4895882bb29bc2f4896082a72d54089815d02a5089e21484170b6a16cc2f74153884e0ef4012841f005e09bc84a85f71282256462b86ef0dca25344b083991d8a24ec0b480bf02a635ac6058db882bb2d5431483991be215f412c825304b6044c2148427082e009420f802f044e17bc2da8fa9017e057440e882c844f00c400e8025083e1f7c34d8397017e3dd411385e9210d18a65aa81131ff60964129825b0afa176421484170c2e17cc31484290afa105c2f98e05084e007420f802f210205a48178a0903aa076c859c1011bca2312840c41f20223b148174629877a009420f907f210e02fc44a81f519820ea43144ffb84b615f42148417077a0efc2f7861d0b6a3cb43d18fa9004a107c0fa83a91ecd3ea60648ffa96ab044c2148427082e0ef41e083bf20f20c3484085f716aa0ecc7f682e905be0e4c1c6904d0d4e0b642f7861d0b6a3ea4137825b042603243d1886f108e0cfc42250ad8852105c20f86170c1e169c2f74b55a0f242040898429082e009420f83af0c2e17bc2d985a7141a183c0ef81cb046a2d5284ec6750ce615b22fbc429082e17d42d885f6a10341e4186908107660da430b8954a12b10a420b85b50b6617ca840c025083e0e3c1c880bf0c2e420412d885d210f0324433508185be0ba43be861704de255283fc04519cd41e630b8928a0d31bac3768a3aa09b009420f8f0d038e02fa823c92f0dc224ca816c6730d2a128a805c0ef1be93fee437886b0dd6212a7d4c9f513f21b744fe42d185a22592495c92b125d3e4e7c98a5e9257244c375892a9f27297437589ce9e5b26ec4fa86eb13f138465378a670dca274a55eca6b14ce1bac4e94a0d941a28da536c86f03aa28fa506ca6b0dd2299a4c7ca6f0dca299a4a7c98f0dce268248eca6f0dc229aa47fc07f11411c1621383bd005e05ac0be8a6d0def05cc71746d78cca12b233dc4450001198621e8bc68c53268c45a8f67067a38144c144618a1626fa176cffb137d054e4a083371271047e33a82e905da19cc48e4113823e044c7d4811f02263e2c382846102a605e470f41538e0a11840be80b71a3634740a9801d005e3fbc251817303063932230cf930225054e08f80a311fe1c147964113823e028c47f870501920534089811f014623fc38280c9004a296a089c11f077e1c1405188ff019201f4708801d004a399c815871b0e2e1d3c3c98153029a0244122825d08c2386408981d50376074c31482cb1df6139c2d98661078e081407788928cc3222c4c488e9137e0aac36846298852105c1df867f09ce1234330865d20123ac430b85ee82270efc2308e19023e028c47f870501923aac708814d0882342c683807d008218a4251863f0cfe05e443a88c9060619ec40a8f410262044408984868c530efc2308e19023e028c47f870501920074012814d012209741de83c10c520b2c0bc8875116203bc25688b888c3047c05188ff0e0a03241df8e111cce00740a98025029a0244122902b0e361d3c3898d0b1a0e010423086f70952128c4a788ff084e107c1df816b037605fc7238a411d5e075436b852e929f00740178101054e43aa36bc3bf1a16341c47f8427083e05ac0dd817f1c8e290475784bf0a661b5c3fc46f7803a00bc4a481031aa207542734461803a00bc24683c72099054e1df87051d5638448a7811f9c22010447f8705003a00bc1df811f02a6399c6ea902b01821c6c38b91371afe1d3c3879089049a021c63e848d024e002c10182a701de041c70c4153823e384447f8705077e054c06080e9226e17642308e6d129e3582230c7051c2223fc0a980c11f963b3c6c241539c2201043828abd1bb5047e70888ff0e0a00941df811f02a6375406483f71fee0fd46ce41539c22010447f8705077e030407491371f26027437d87190e2a3bf43d983bf0e0a384447f80c1226e17640228d0b0ab240ec08e8429084e105c1e0802f0c2e3fdc2f78e190d5211840be86f71d5e14e40a9814314193e4e7678e10929f1ae437d90890f9a)) (q (ReplayFast.packedGroup 6 0x23461de8113010623ec07c48a98d5e397243ec3bd077e1abc74b469187be133c50e42ad82261aa4085822781060ef40e8c8fb157906e603f8f3081f3144407c81b901061b241b98371066a044c4ac89390dde1b944a689611d8a3ce446c865d12923f940e8887c837303e42888113044e29b207cc511055a1a4407c81b906da39fa0dcc0f91152267404185f514a6193c497820111a2044c21383bd083e136c51f84d30a7a396c0dc852e91a30ef41e088a111a2132c32b84ad1452039408a83971db9234645083bd003a00bc5088d51201517d61e183bd0be903e607c88b18b5e29aa07cc031003a03e411288a98b6a29aa07cc1fb06da084c7b980f9125e039445082f914d616a41cb8a5f02563d548244691855a25722fac6550b150ab628880830d92194c35f869b06e20dcc2fa88a9116225441b8837312720dc41b9865311520cd4179864f11a2255449d85b512123b2415685c90eca177c0c887f70d223bf483148d1877a10344aa48b18a22020c36483730ca61afc34a896091530f0c1de858b0b66087a2fac65301061afc36483730d2a044c37389608a23042c0418113116a17d446485110dda1b9c46688d110eb194c79c45118106044c1de851111fe2332288c511116217d446488bd09b600bc00e84d502063dcc1b788ac8a2322f42fa88c9010610a420b83bd003a0f0420f802f054e22a443a8101121e23343648653095a1afc45c899501de383c6f384f10a22428c3e7490f8106044c1de88ff918a23ee357840c915317d426d88c88beb042c45a808302261bac37786e5119a22f446886c91e723b1419a865d0cbe22a445c88b11fca21d445e81db105d042e2fa810b0106044c1de86c91dae29aa416c6e314cd0cf651b88c5132e29bc4d788fb11320cf40a881110a3a064a3f4ca3f0f77141c50847078cae3bea314c4d5020517d608589550216109c017836106ce0d541b481670bd60bc446245eb8226007401781010212077426c8a0c8af30e3c8a0410b8af2020c0858273006216bc00e85b51e6515e608585b5084e0074012802f1212251441e81d3038e0764456816310fa024403f852982e608f2085c1130af2042c29485eb03be20f22f5c3af0762020c08983bd003a00bc4ac894d115a1b8c374896112ba40c434a8f2f11e61afc217865d0211042e2bc81130bd641340858959129a1b8c30289608bd715e4041811312b2186c41e81c703b2077c06488d910fa253403e830302221b8c3748a8f12c2257431f8f8c8ba304442e845798af2020c139457981060ef4206811306d215e40ef86af10dd15e60178367084e0d540b3836906c20ebc31c83bd003a00940ae85790ce6181421782710202083c7714579919a232437488bc8a530d9c1b581d712b22574374894c861f14a436d42b1803a00bc08084d7021105760ae82b114861b7451f42b18dc61ba453c415d94e229d436f8a3a8217009420f81df17f5030e28488c88107185c2ec83bd083e020c42e907e810710a420b80c30bde15e40ae86290ce217d4213841f0946020c19a836106ce0d544ca86a70562042c0ec84d91505042e085801d005e0efc0808efb09be14ac0f189d505e30ef421742b186c2136c1584083862210a4213882901060eca158c36703be072c4378845105620bc178883282bb10a420b80c30bde15e42be86290562044c506830f1e5207740ae430f8852105c2fa836706c2044c50681dd039629ac4cb8899118a23ec178c1110c950ac6314830f060a0ec40aec113141a109c00e802f03ae072c0b190b2818725543148429083e0da4061831110523fb430840c38c520da406185eb0bb2107c0ae9011071e3fb444882f1061e265c52583bd0782080432785690fd21eec383880f056203944168a0b10f31974256482d81de19f444e415d818609142f5862906d20ef400e802f07261a5444883b302ba0c3c7ca81071496265c44c8a0b0402402a314c10b0c511df68ba80b68bef054471743a793e216bc796439791fe27e2085c0c3021617640898397123a17dc4bb85a90b5e0e9c382c5f314f21b9c51f45f38dda1b8452143a78be607241d345f390de1b8443943a7874e0be412283bd003a00942f9886f14f227e452f890103b619ac11788a1012201fc0888c2f221517ce1d382f9048a0ef400e80250dc221cc4fe8a6314ae24140ed866d045e19242a688a50122159403f81110f7630bc37e43978186042c12281130852109c20b83c3077a00741e08025005e185c2f78a6b10ce15e43768f3513e228dc4d781d50392076c462816311f62264048815100fe352a113c6ed0dde29c20a9d06914e21bbc51f410b82260ef40858153053e197c11385f309461a541cb45f78dca17dc4b045f387523302113c29f083e42743be4153818609140ae8153044e09142f44227877a17cc3be8c33049a32b20a9c0c3048a05741de8153044e17a600e80251e55054e1d481128217044c338890f0ca6030c12283bd006200943428153053e1df473f8f730afa0fd408585e90752358c3828f8b10ce20446dc80c5016d054e061824502ba044c33883bd003a00940a984db01220ea4113877d0be730c41268caa844f358c1268e4e82bb00c400e857d0449054e3298671018609142ec8113077a0074012841f205e41fc3be84a3105a1a544a7815d1e56054a0aec6e702b9) (ReplayFast.packedGroup 6 0x44c1d183c3078216cc32a85a509b616bc48e8a0b1252226452c84cf1e6a0be4336822f144226bc23f811505320dfc16987c509660f7c1d343478b4a16bc30743398a4e27b2178c9fd14ae0f1c50a417b81f203ec08986ed02f621f44b785b50516247a0bdc0f902f603ec4ba84d514160bc452585b3051624a2178c083078e27c20bdc0f901f6020c018801d004a00bc17888b70b5e05ec1e384d511710c964a883c712910c3e47a83c711d10bc60ea884101f203ec0ea85b5051620da0e2c9ed0b56245207dc1130dd603ec464410b8bfa18147c9823305a103ee08986eb02a6075443540f982261bb437583a3003a00bc0b580f901ca0bc455e8153101e0c3c07d8101113a040c43c82fb13620a641bf84c90bfa18145128f930ffa0ce207dc1130dda0bc40a9880f07462af407283470dd6071447e8325070203ec26689990216289414b82f3223a26c433781190eca1b6c7b087450c0a145c0ca828105a10bc61ad84d909b60bc44f2435b81ca05ac08983c3003a0f040178fef02061354265870510fa223c3df8a191e6a16a417d891f0cde04544d48a33045e04b414c837f0f110ce6168811504663d72085c0e5068e05ac00e802f13320404179911d0eca064480781c511f903e608583390226054c37580f90992266426b8a25113a0454325433982261bac192c50b141d042e0bc810b0e0e0d1c089890f0b5216d42d786af0d5a142c4c48a0712322814179911d0a9a08047ea876885e3020c089887d140216bc0e8c3c7146106e652583c71415042e0b587070ce2044c2148417083e0a7c32c8f691ee6128c4ca86710d5e142c0b98a0b1bde16bc81d40f9877a0f0436b408382260ef404181b906b617cc48e840d01f21abc53c40f98106044c0dc835b0be624741de840d01f205ac19c8325084e00bc1df86e1133a042c45080eb1c120bc40b181990cf6364a085c1d1022606e41ad810b09b614422f9c35b0216020c08983bd13b623ec4e945118e0a277c4ed86df138d118628889d286b70744329833901f205ac0418429082e0ef420f86c90d7e26542174339864a074407c816b003a00bc084432583a203e40b5810b0106044c21383bd005e0ce41ad81670d920dbc217832508c22504373894c88c3007401784db0c510ce619c8113037211840e8891d0b6a411c2d483bd003a00941df8a7913f2297c3738a3f09b6133c04883971e6228a219cc083077a044c0dc8461123a1034214842703a219c414f865909461a9c07c83470be61c74193833888c30744338829f0cb2128c0dc80f902d6042c04181130852105c1de841f13be276c36f89c713a60ce420689950d621c720dcc1d101f205ac085842707860f0401786790372276c23086591e6a059c19c8509138d042688f810888c3042c33c81b913b6074407c816b0106044c1e183bd07823b5c1bb8f350cae118233cc1d1010621d20dcc1d101f2020c1de867909b206e43f4840d121f142c50541b981f205ac00e81b9005e074433c84d9021228442838a3f061e0bc233cc67901f205ac0dc801d005e040404183bd0fd21034707899701d622623f4c6af022519e607c816b03720074017810102160ef4450899d01d60d0c6fe83770db623cc17841b983a203e40b580830226109c1e183bd003a0f04012802f077e196479a8167067221f42da85a90fd202442178103099619e44508a2913f224bc0dc8a5e8fd303e40e880830226136426986790fd122a62838a3e90fb29ac3768a368cf31bb443e8a1913ca0f7c519433983a203e40b5801d005e136c26a810305e1089e454867883a3042c19c811303a2089c4ed490989ae220a19cc0f902d6044c0e88153101e0c3c760890903a203e40b5810b06ee0ce2484c0f902d6044c0e88153101e0c3c085808305e221e419c8379057a09c2468c50b10a50ce607c816b022607440a9880f061e042c55e801d004a107c19c861b0c0a432c0e281c9011a3ea219cc3bd11a21bac4d8833911f923461de89b50672240243cc3c307820cbc1608f34861f109c0178167061e058a407c9770dd61b9453c41d191a20744041810b02261b241b783250dca2502360c5c9204d0c9614f865f205a0dbc4b041d183a20c922fbc6730d2a18e425141d181f205ac00e802f02121974085808302261afc1588695115207444e3432581f2042c04183bd07820c944c182f70c8e1b2419a8e55101e3d945cb8879137d0c9608986e501f20ef421780830d9203e40b58427005e059c192835f11e640c44b04339867217da1adc65f0d360d6c36048d1822603e408589d711a205ac04183bd07821b24484865d095a24e4158490981061b2407c890f0d36242449cc36f12b124260b5801d005e0424484490f81061b2407c816b003a00bc35f865f021224241af895892130ef40b58427005e059c21748d1915228ec339869511a218e4251865d0a0e283a47fca3711a31bbc53348a99152290c3728a3a91531bbc3738a748a2329bc3738a36855b28c43778a4e83a31b8c4ef40f98a2203e408581d113b6020c3648373128107461de8113010607444548ed702160ab42fa89cb11fe244c10088d091ff16d44e948d192820db44c141d18226020c1de86a9021607440898083077a234476b88d9806200742d785b50445234608589d281f3144408980f90dda234451b81d510cd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4242d1830506a621cc165825110a60c0441784270782107c1df82e7072245fc41984c7071a215a2d1c10904a2214c32e83010b450b2e16581088bd70d942d1c3bd003a0f0401786410959168608084ac8b3f20b451b45938ca640b2180c30110cd142e32e902c8a130fe46c0430182120dac7c2883c84a3142c128886702121a5433983c3078218e42fe863d10c6196c329865f10be21ac42288030fde3952165c369107909464398867091a164c42d850b02120f0c1de851110d60c04284865b0bca162c2d181fb109e218c165822f10261d4c128807f0b3d142624685088b3f077441545118a22020a2c9c08302261b8c43588670a2316bc07d450b891a20dc43385b10a1303ec04144b38966147446a44b38a2e1464090891a889314043b843a787860f0414f8662872f03a474e438d8a3e3d0a090c3c1077e0484263438186060bec4eb40f981f200c44ed42018062080453c43638a3628b21adc03b21550d4e1c98f2e84330bd410c43498ce61a7a199c3a3133d0c8e229859e83ef15cc0fb430b86e63e12174c5830e750b4e22483f0859719145cf4297889a40ba0ebc2850d05074622985a080631aa401841cf84ba3cfa073c74d01cd072e89d91288387050482d41579da6055a0bdc03d1fa50426018886e81f7217c42783c710a5030e0e88a00806303e40188109138e030c28488b4818703e401880c313a616bc4e58083038603ec0bd41c381f2030c01889d3038616bc4e5808309b205ea0e1c98313a616bc4e580831106070c0bdc17b137d070e2d789cb077a0f0432b84ad0b6a26ec0728913025301fc094410981f200c40e1803101f2030c26a89bf0a1622d2018c0c30062075c26a81df11a220ba018c0c30402109c1e0841f077e00c417382df07260e441c682cb075e290c4db89050a66196426389a1145a0cfc650403181860c441d9801d005e072c0e78367112204241b380c30e0e00c42848505117100c60178201006200740128a430c061f620e7c0c3039e06144a687070a0a25220e7c94d0a1222b20e5c95501860c441d98367112217ac3838e8d118905760d0835c82171acc76f40c38226030c374820101f205744ef89c70216151c36d410b8226030c37480f902ba271c08581c91095042e07c815d0226030c37489c70216070e0ea884a821703e447189a30d1e044c37489c7116a3d9c191877b0a1626fc48483870532080407c89df02262af4085866882bb044c06186e9040200c400e8025005e070c0ae8a0d0fb2180c4a641c382261ba40e7816b084e00bc0e581df03ba058c419887310560a5c0e18846852f219c14c868f06820e1c191877b0cd217f43028863046621020e7c1cf03ae077c41741cf80620074012802f117a074c3ec4191871a0c141a983b28187080407c89d714ea0e4c0618305076621ac1b188c903be142451d40c3933203e44eb80c30692073a061c0f913ae26641698191018622745a980eb039f23240e9886a818728ec07c89d7039e030a0e1c3930665064607c89d7040229d41c98427005e1d940c88297113a070c0e788fd02c62324807833313610a5e1008a75077e0a5c088811511fa14ac512429781f2275c4cc886b03a6192c464420181f2044c365820102ba0a5c36e89d705a7077c43542cb8852109c174838d17450a5e10080f913b6044c365815d03be21ba100c6cb02260b2c10082970616135414f82d28617044c100829709aa282c0418997099e136c51089f1113206e417a85b30b4a24a452c807f07be3c6a14bca6b0dbe28da100c5af052e294c3658083084e0074012841f077e27e41e38a11040216a42da84d9099628fc52f892f01220e5c514852d0a320f7c6bd42978b5e18e416586cb02261b7c14b8a3109aa0b4c26d85af132627a426a8a05003a009401783bf1126041c07785a90b6a291c048892300fe1a4469e429782261b7c365866b084e0074012841f077e0a5c168820114021364265888f0b6a286429685a9123e024408a8a3300fe0bfc1ef822f0b2630d46bd87f10d9a1dda100c63905961b2c26a82d309b613544c4830b04020d6a185c4d5099e27fc2d7830b06b716d448c430b911600c400e8025077e091403f8225012235641ef85a9140d0b464f284d513c10a5e08986df0c720b2c18886cb010612341e389e50b5227b41698985052e133c4f1429782261b7c04183c713ca1924344847f052e0b440ee888685a719c42148427003a00bc26d865909461a9c1a981d702063dca14bc54d0cd61fc43128749052e0a644b48985134a0d4c7f642d18e72327a165c6cb01f2020c089851109aa274c4df85af139605ee1e389ba81f3020c08983a301f21b2c3708511101e247426a85af13f228441e38a5281f303e453c817b074629c417e82cb14a629c40898e8f101a3d7c55e86050bfa0b443a48f9285970b2c08983a302f603e453c860515790b2e08983a302f60b2c495828b05a10b2e08985b1157905ee07c88b101f2020c0898a5302f621f44fc83c709aa28420bdc0f914f216a452f8a5301060f0c1e085b5125e27e41e38a110cae3cd44da822f0cda0dfc14c84d911420bec03f84cb145204543c48f7881f7195c07d40f9822605ec07c87050c0a21f207dc30b01fe0b2446c82ca81f305ec07c80fb01061354169835b0c0a0bc21adc2d301060be60dc89f085a7) (ReplayFast.packedGroup 6 0x290c03f82ff0cde04547bc8299071208bc3c442cb877e14fc16583010dce22945168a6300fe18a217ec109038a03ec213841f1f0614cc26581c708c216bc08c42ed82120074012814d012216d42d982ed0212135417c42ed82120074012814d012216d407d86530ce20944251869b0d0e054412d811308c2071c716833c84a304240e283bf055a053431c8429003a009420f80910b5a182a0dcc109005e194c0e280fb0852107c1df902d05be0b8431c82ad018217a42d6887082a304240178653038a03ec00e8025077e074c0e681d5022605442d985af01221184156902c82a3044c07d81d5037607340e98109005e194c0e28427003a009420f83bf02a20244156902d0a66089c18584cb0233030c08c82ec82a3044c0848653038a109c20f85b508c240b416f90310a5e132c0dc402f81f2109c01780fb03a6071c0b181df03b2042433881c507860ef41e08025083e0efc0188201119a28fc480839304a20a7c32c8f35136a054417e84cb172a28a4297851b044d0bf601888a1119a00740178103142203b44cd4251947e2334084801d005e040438387ba844f089c1fb83fd1af5089e2848ea6843f0ef400e83c1005e13642d041198dce0bc2084c11901f6044c0848e1103be0ce2084c1090232080432d81130bca0e442d88251043e089c07d801d004a41b4399425182120464100865b0bca16c41c8811301f611bc113821f8d9243141b2821e82a701047ec410982a6042408c80fb082e107c128834308e1094607d846f02260804113865d071a0dac2f5415384a2054c08c80fb0226384430b873282a703ec0ec82510212054c32e83bd078212b407d82fd209a032217ec0fb003a00bc4bd82fc8673167c53742518232094419c822702250ce607d81d90212054c32e83c1077a12b40a9801d004a024412d8e2d01f600bc17ec1d30201094603e82510212054c32e81c5023203ec1de83c1004a12b426484d701ca38041b185ab0226077c1c182fd113a289452e8381022a0f7c2a6812f0e5e3d7c2c742fd8c860bf4372867d145a0ce4452438393ae270c44181150606227c6054363823203ec1a1c1df1c22044a128c119149e09440894339902a04547a0812e84a3295c37286e313960944518430b8616290c1b1890486170c2c478851911d90c2e28e851f14310bde52b8a1d0a3e23d2158c3c713fd054e08c82008213071408c82f1021203ec0a982ed02261b8c0ef80c282a71b94089411982a6046416842ad9e8a44ba0a9c15302320ab2121c24307f20fdc6c142439afa0ff475442338ff2170208cc23302a619cc2148417077a0f0434a824302320bdc32e8b8d0d860ac425642f78466054c17c411982320e8c0a985f70225046633986950486054c1858119132d090e1e183c10c4904661198153038a046428581b882330bdc323862f05be0b540a981c5022604641d9836912a908ce0a9867301f608cc34a8339074e0b5416f830b132e0bdc12189d3076607641b583351132245c46242438466054c1d1833905be1a54089832b0a8e17da08cc2df0d2a0ef41e085f706563b14292851711c6270c08c867d0486203440a89bf1e3a3d0425a84ad09ae0fe4072812f11050c2e0a98a6685a3094407c42ad941a044a119c0f902a603ec08981df1419054e0a982330c720ce4156423382a600c407d860304662572156c0fb0c0600c44ae423381f6054c3018639038a142c19241538c7207140a980f90c0a40b428583391d8a18fc187810905da0bf41568a0512d617f450382330f790ab60e282ad01f60f1c3228fe503b61922156c65f05a20f1c4c48343055a2522168c64506862544156c30b11720f1c46041538c72054c19c80f882a7054c0e2863913960f1c16889be82a718e40e2811302a640b4285865b055a0f1c50086ef141d0ce632d902c85a3142c07c41c593e218e416881c506720e0c2c980f88707071416889bb13ca0e0c4fa4339937627944fe86e702250b460e280fb05a20ce40ec89f10c7240b432e865309cd0ce616881c513ca27f44f881130dc627d418885a906720da44a243399fda3d1a168c03113f107164f881c505a227d407d8113006227e427185bd0bfa12ca168c9150a7216bc26782d113d2278c326847f006227e4338863907860f04329863d0d36269414c86870b5e27a42d4833884a3077c07d41c5838a16d44fa41c581f600c44fc84e313d209443218113048a071417e86e50cfa27f440686051ebe1d244b444e381f618e432d8113205a12ce4fe86e504a3077c4dd41098966283a07dc86704a2138c07d885310ce18e4084865d205a17cc595811289c7135428844b393ea0f1c52740fb891a020c12884e309b612cc07d44e384a2138c267864b096612342f980830226217c17883c70dca27d2325c25102120f041df8695115512ce2f9811313d6219c084865b0965138e24688670a22138a324c887078e224a322c65b0cbe264a320c36f1f090ac646b82b08c530f7c6bc4625853e187632f863c8b4719c48b7458b8d2a45621c1c6ef02250946128811286ff0e0c1bf89b687230f0c1de85e50b15094612885a310960e4442d45f791fe274a2d1c1090ca6168c42d45f384a2212a2d1c251109604243738867096717dc43943918dde21aa1c6c61d0d910c064e1851913bd0b2e259893284a30b2c2d183050766)) (q (ReplayFast.packedGroup 6 0x18522cfcab303aa2cba2c9cab503aa2f2a2c7c9f3052515a62a386d31f451556253903c8a9b0e0c8254525830a041228fc4fd1f9d0c9e0c0832702c9146600c90a081a30344240451183323c621a1c39f1929005e2bd843707ae006c00b87db094a173c19e83432335142e09e80048a1314ec275846488bf117c30744e3912a0364038812488c72df413c86f30d96404220fc3af083d073e21e81cf07ee201a1fdd0611f390ce635b919511ed073e0e7833907f610f423184e31fd633b467784b289c7116c7dd8c2b1a2a00d42178c750135118e6d6902b0e2a1ecc5288dcc87f710f41fd8a7320560f7e38a83de883f3fe40d643fb887a355c1fd841f0a82397a20fc03710690ce60e78339087a107c231902b09af1c543d98fb1135629446f044639f6226ac6da4339839e107c21e84e3067229cc81587150f66011423385411b1610dc2bd8463002e0f5a19cc04509ae15046db8e711ce632f404b8d1f0aaa35542e786170fb610dc27b801b094a0cf419c44d789ae10f44c844e3839e107c271850198ea40aa271cfab09af00dc01e8d5f1cee34e220fc41f09ae138a279c3b70891138e21e89ab079236da20fc41f09af40ac38d8713087a00fc4c883b710fe11262e484491e3d107e552843d083e34e401e861f1ac112ce0608fe904ba0fba230cfa100360cf21f1c7131e910d1e0be9150839f11841f184b3039e105c72d8e5d0c2e173c656804500fa10f40a685471cbe150423390cd15ee1ec46fa812b0602037439a86d30fca0b642b48c00839f105c022804d1f6210f41a382791bda1c8438a8f49205632ec7378dfb18823e6c8c0841d0ae2073a1a3c43d08c20d1a25ac03f224d0d1e022804d1f6232ec7378e731882151c2a08347219a37ea1a3cf9b230237cc20a83468967226c87b44a3894e2b3a0e7c457009a018c0a685471972109c20c86d31e9e14b40c481a1034e073c2578bb9200e1a1439184e70f3a0f3c66683ea88df1fe41b1430180c61c7c3cc80ab0602401a1e4c54108ce1ecc1e483831a6d11b620c84f50afe2732232c4370af6466c3ad83d288c320e481543e3882e118464b9105087a119c2a0804508ba028c0648d8b0c2e21942318d5715160f8a231c6170b9e10dc2bd919b07a60f5c32e801b067a0d0c509446188c205ac408446188ba028c218c0c9006e0fec21e916508c614e47e18772885314ec41a44279f42001220fd1811ac215641e4441780c6172421e8f5b117e08c4280882688271b6430843e387ee0fec21e83df8f66119c2a08d76878713ac29d89fb21910f062ca85d50aad0efe5608c4c877b0e4436143a79fd2097446f43938d6e438c49b439188ae0e420f8cfb104e607c21c8c4f70bae0a6a1c6c49520290e262d688d30ff10e0e2ac8cae826f12fc09b43818cda19bc1f1437f88ae421445143638032404a1a1c45705960ce219ec59508c90ce622b90831dee0a6a192c5cf08ae0374808860f0da61b642ca82d90c7a19fc119430f919e027a185c5411f310c060c4827911b50bf60268e39094e46040a38cc521c2105420d8b8700d601b42d885a7020e420c4698c12803b007477642fb803a39ea17cc01d08d9046e00e811a8473007411c4123803a048a17bc01d1b7d0bc600e8cc882db00740b642ed803a313a168c01d11c90b2e00e8696858f00743a1429d803a0b1a14dc01d086100ce00e803285333e8436a86a684a300fc30f42418fd63c7c2818f58847709b485b422f82fa3e2a0adc27902e1003613f831d09e6063c7f887210e7a1d5c0ad800d04c908b67c88576801f003c209421f9c4a15b2100c675222d07161c99030825f3fcc0d6412982fa28e208cc17f0849044e14d829d0de904260c7844702e6121a07dd1370a7a089a07cc5c10bfe16f2061c01d047609040194083803a28f4310832a80630bec4538f6a805f02cc09240258e26254a00ec083003a03e40188025003a105c20f8471005d00c601884d5021100c600e8031142203ec16881d30185009601280fb0c0600c400e895c818722a4466402584020076084801d004a16bc06181c50ca60b2c1c690c506d60d9410f8324804b030c20b841f1e4d007632982cb1e7209441658113003a118426d84d5099e071417c85a50b6617d40fd811913a619ac1bf89af1132288452c89290532009208cc9df136e28b4452893314c60dfc14c866f004b01fc17d8115045e1d44824401d8226094406180fb003a009423785b50b5e071408c84d909961c1c04880e5025e277c52b88a5126604a44a7864112c104be213841f0a5a19ac17689a9138e2864447891f05320e2403f82fb022a04bc3978f61045a08bc4b7860114650bb61df86e71226220c4e1830100fe35ec2d483df139d046608c81c48597030c2a580c3083e40ba128c2a10d360942158c4eb1d6509463388653094506e632986be82a33f2c61d4121808a32c2061c1b90212071407d83bf05da030c2a384d50392133c11381210b5e0c3c17882f70a3e0ac2090c10909aa10a420f815105f1030e08486530ce20944251869b077e0714176913701f610a420f82fd044e048423081c70616132c29e80c302a316943054121838a0efc113913702a2042407d85b50b5e16a409081c70616132c18782f10a3a030a090c12103ca134c185412181f6070409082cb111e28644d48a33123e) (ReplayFast.packedGroup 6 0x40442c681f90616369c0b982a708861e64769804900fa050412582611f3e15dc0658009006604041f5876d03aa146c4d3424b81ca0a3454a82f3016e21b40c2876b17a22b7a123cc6518c2185c2e785d30a8e369c0b982471c0201b4035832504f211f4144838f152a417c46e424781ba151c22b814704aa073c2ca85ad09ce139425484bf0c7a1fe427b80d5834e2012069c0670092025c03482d10c2e173c22d9083074d01960f7803f076e091c12580650dea0354069831e80cb1e4c0048065063e123c24083e12181082681587191dfa1c6c3a7803f0e6e3b2c1048495091e092c84790fe84cf093441284ab0bd61c8a090c49309361f5a07dc06904b6012c0eb89c880cf019c07d812104c705e47c541218282382c7d88d3f1072254a07dc7d300cf099c7a487191dfa05e430b85cf0282019c07d812104c6371c6d3919b09e20a56354829484c73d2438c8efd0e2600f40bc86170b9e050404b845b04c60aa40bc83b71ae238f402f917884c7116c04b86170b9e0aa409886170b9e116c8418ed3076e35c46738e591c7a017c70380cf13ce415c37a877d0312098c136823b0d7a1aec49090210c7a3a6c25b898c824303ec03382671e921c6477e81790c2e173c0a081211b8e10dc8cd82f10d52375c2758294824302647a487191dfa05e430b85cf08b604841548f490e2e1c3c01e8141076e35c402f85f482430264090845b1e921c6477e81790c2e173c15481410c2e3d2438c8efd02f23a6c72c82ad137a3a7a156c6a9047602dc3598e9e824305040cc86170b9e116c84182a305e210dc72c81d702410aa68cd89870d5213a414ac8550a2504c62be857b1cb103ee03382671e921c6477e87170e561c4c769803d02f205047fb849707f234bc07d8d4f09e2033c0b789e720ae03d4079838705ea43f4098872f0e8a361429e819481f703f42ac83dd1fee30fc15683f9092e3d2438d878302f2185c0a082951b0213ac07d9066852b066422d84f90a8e3e8c6c2835d04fa02fc52a8021063223cc86b80b684fb181c7fc86850b6d048630b84f90a8e20141ae822905de1a14777406784ce3d243898ed302823ec40338dc708b6144471e9057031225ca033c07d04ce3d2438b872b0e26185c2e78141069603f42ac827d02420a54033845b1fd611844b9872d214e326a033c4971da600f40bc83b718c6369c27880cf0e06279c0ff80f501e604441c380670552257a230c45b210612ca14ac497028214446308c650296375c27590670a7a376a0a5c2f10a8e06740a5416998be11bc0b441218bb236c40908cb3096509f630b829504b60afc7778f73029a06f2133c6170b9e05046438c831b2e025c22d85f71a7e099c70584370af6466c16583d708c20f4a133c03700be05046428c810bb20fe47e5809d0f9a4224388871b0e261c5c1278249092a123c37f87990e1e3aec1ad90b907d20454205844309621f0c3e387e50eee159c13e855104cd17de0a08c83190e12ca2fac24d0bd7039c040414b88ae185c20c8f4f100a14bc1ae86d3096e1fe416c85bb0b82166c0a545e982d2059c5d981bb03361fe41f745d5806e0422116c31d031e08b2117c22f016d155618281e48a9b256c05b44a386e632320b6c16d01050c2e04c80db0065073e614860e82832a940e7814123060c2a224ceff06710c2e1db843d094609043d9830b076e10f425182410f661c6c43f87130892119a185c30b087a3d245288d4484831c54120809e89470c2c0e781410ade160c8c08d431e921c4c76c848d08e6361c01e817900a60f5c20d8419082a3114022843d1c0e3e8436985691a66018c2438301031245f2218c1430aa90f7e1368fa4828305041ef881102d6028c185845d08610f7e0a081cf0616322c7c5817d02e605e46b18d4b094634ea0a0cecf02820f7c185843d08ba0f740be8d630f46175401b842882830c2c0e78ecf07be05e40b581730a9a013c5bc8aa5028115365528d3a87bf3b3c552830b087a0f7c04f4141809e34ac6198d4b012e06647e780db0cce10844968135028213ce11c81ac8947050c33343f78cfe1702185c3f7094617640e7825b00960c2c09f84f30122160c4f78ef1037913ce0e7825b11be04fc2518ecf039e17241b188f71b72135e15e818520f9105e12d814d0bca0d8c496430b882e05e41fb81cf0616105c2c189cd0832096c0b5901d029a296c1b181bd02e605f44f78d8d20d63642269c09f0e323bf438d887f0a9a0ce220bc43d0946027c38a87b308ce1c6c43f84f30e250c2e18583f7882e128a185cecf0616073c80e81791b250c2e7c581cf087a19841fb901d1b2600f41858dcc894717ac26985e9039e135c2f984a322d1135e2f584d709a617a421e817904fe388c5288e208be7051c2aa41f18b06096c4ec81f08bd73e2c26bc4d30bd2073c2c19181039e10f42f5803d02f2135c04d45eba03a366a2f4c56f039d179612d804b029a296c839806d07620acc18b44d3839e3b3c26985e51b963e2c0be817902e6154c70785a91c7d179667980450115134e767804509a6073c15f843d1f1605f408e827f1c4629422eac17d02f205cc31d87951bf9134e0e7843d203a0afc6dc8dcd02fa43a452842bf84b6185c7778e070afa3be4025826d0e8e08ec4f78c4920420afc35d80910c7a134c26c848a8b5304fc33345a18daa))) (q (q (ReplayFast.packedGroup 6 0x62413c861704023a6430b85cf1cee466c00b87db1c2a1aa40988e43091a05e481f41719a5a12d46bf414b8b9e35bc284814a82df1764022801682b73a5414a919a829717640228d7b002e35ba0a2c617002d04ee2a3850a808f3edc09d80331cc2011c01f8cfd19f201a422d80c10a223fac4b98fe91e1a3904396818904f205cc38181710142384c05b8713030a3b4c24e81448277011c22d8973018202ec72985d9008a173c30b90830276068c04941378012121a05ac0b51b8903ce2208d8e816b39d471d800d1d29011e7db8046814b13ac29e8b4880c303f46cb404780663ec403e85cf0c2e02947308cfb1b9e33e467e8e930d721c6c38987170e3222cc769872b1dfa05340ad8eab016a3a9c22b814b0a8e39042788173008e384c0c28137064a09e4030848d0a26143c376829080c30124273810307120d8a023c173076a00fc7fb849720ae033c4f380f30806062c02380f505ea1e9403090c6816b00cc67e8cf909d614f45a48e13016a457c720415b80661ae438d878319fa33e405b8eab1e2207e4753814b22b502960198fb1049201040528daf0882027438a87b314a2399a052c0331f6209240ad86170bb201140528c5d1baa40ac2a087190e2a3bf43d984670466052c2a38da502e605bc5a081851b2902962208617066a1764022807d0d721c4c38f84b51a16093c723817314823abc2a380a51c32061409b832504f24234055818900ae237466a8e00814b05cc25a86b90e2e1cac3898ed30e3622cc02083b5092e415c06780f30da2011c0528290849f342c2ec8045016a052c70c8e811d5d08e6081869d048a0d8a0adc2490d721c543d9871b0f5a22cc30b815b1b7637542a08a510876118a0adc6b90e2e1cac02085d9008a185c25a8d0b023a05f41278eaf0296391c11c813702b60c9211cce190472125c884424f9a161c6477e87130bb2011429d84eb1482143c7238497016a3862124cdc51cae12d474c423999fe3862119c43f0882374209ac04f057a061409a907a845f01040b84137834204da104c1750edd070e13c861482af09b47c741518dca2d3a0a4cffd0449011e24b804701fa028438987170e5607fa0a3ca5b1c023ff209cc4971b2d04c62bd84370fb60f5c00c801b067a19747d0869b1e4904b601f803d1bf1043e3068a410006331a083c13908ae050c0c281a50a8e04140f282b5083d034e22d860f050a138c7fc40b5828e036c0248617029639440bf84a9094202d40c18145125a18f419590730b2a1fe42b6842121a902d606d8147009205fc0808e5109423f8c73f82db05ae08cc2638ee705b2139427e81c9135902c601c826680cb10847ef8610806700cc03240678d8a3cdc3d0838d1a41019605a806700ca39dc0a0814301a602c40338065016a17640728e770286043c069c141026239646e380d3045d02d603380651cee185c0a085cf0bb2116c0a181071ae241fc0988e59006e034c70380b702fa027438c8efd016a09e414381711c7a06640bf8f1715a6109205ac45b2106184405a8e9b22a23a7a083c0e502821764083810f1875041e02081430c2e05042e7812d1ab615f4069814904f20a1c0834149816e381c22d90830c2202d46c08f111b0904b607285d9021d02d60a180b52135043e1fc805f0082027484487cd0e221c4c38b848f092a09241278ebb0f321c3c1f383e906b6110c08a91870259041e6ad857d013a1c4c06980b702fa2a546a7851f065a092a069c26d09ae00b4291406580ca034a06bc1490c79034e81587130e3e39dc0a080d30462371a069c1411f9602c63e98d2e80cb050473b902b0e2e1c3c389871b0dfe1d3c01f80e50bb20edc0328d7100be093410581ef040e1bd4101864f021e0bd4096872f0e6a1cc43f28f650aca0bac311854f21ca035a032c15100ae05047e58c3d0696050c30b85cf08b6420c73b80d320561c4c3cc80e503de02c430790110b1a165405a8d810886248403283e707d6172c2e682611b0a1b6c78881070496353a083d02b0e263b4c0b984f10aee146c16783c7041102d603980150042116c06e86d90da604bc31e84a90576041a058c071002a008422d8097050e02c405a8239038606140bf80b702ae353a0a8cfcb0c2e173c22d9083028239dc069902b0e263b4c0a88d811242019413c8261017e3f5c0c486a51a9d01968158713124217342e584eb03de05047e58c3d06961c6c37f88b30e2e039413283190496353c0b9831d0412158c032828e8497066408c41518286174c0d285470272426c6a782791ff205cc134831d206a02da069c15119cd00ce01980d300ce092c0118fb102820aa441c86b9013e04c472c817d0a990aa60a38fb10282371c6d886b90afa096c4ad81bd0e36376c05b82a70f060ea4359825582fa0d42125c0670066034c7d8814107ea36c43e98e588067019c0698032848f036c0bf8fe283f305f486b4033a0561c6477e87130e3e01240a0823118c231940a382471bae13ac01980211bb614f41a380b7030a336c0818a65091a24b48a282ce806740ac389871f046205047d88dc70e361d3c38c8efd048e375c01f81fb0c2e173c6628e01048a095410385590ac64684019841508423ecc2f7826f06be376c354853d16c245cc6d34033807e40ac38d874f03de080c38989210e3e08c40a08147116607ec02485cf039e) (ReplayFast.packedGroup 6 0x73a244c617001609b40648a9a890b05cc0bc8de8820f37140838d6e89033aac6ea8e991afe04cc757421f8c2e173c10f446f82fa1092232c227226e0ff47888d64845b371471d8e751ade3a5402c822c88c71c7c84c8a951b4903de28c80f71ee511860be906487bb426c30383dc8853011467c442582e638c220fc1a51319100e02589ef1e550f9e07081248677061c1d68de5165e2cfc19d8b3087c33f6c6b243dd8a8e3e8a1d6ce751fee37fa1d3c4bb02490e9628c907c873f3a6407e8e18873712241c641a38d46068a1c7c63b1cea04cc6b2438d8246131a1c5c6170b9e002c2be84530b32285c0e7825307b50e262bc824886f7173c84185f10d7a3eb21a8c1f90db214da1a6c30d02ad0d2e51586df0dd22dca1a2c53d1d350d060cc8162867f301c60286e117b10cf63768ad8866f36f480282ee865b2a7c548833f15250bd617a859e86530e64124432595762b5c3728ada863f2b6456b86eb15750c6e04386a106520c2e3a08f5685eb2b1c19d8ab885e3164c5ec833717850a960cc8a1b02c213ec34c82a50c3a1462175cb39166e1b7459a42a985522f245dd834117810b665998b0905162c82167c399221e3c5215dc2bb059e0d145fa42cf95de2d742e88bcc85772f045df850517790ab67438b4085532cfc597833f16510a565158ecd16d10a265a1827b95922d1c5a8426f89ee3fd2134c4a902090266027809901b60eb45d64267976a24f460486e117b5099633b878084c3036c6388166849f07e48418f250652021a125c5ef0be2107400e42498e820a2430841a3834602da10ccaa9156e0cec1a28aa68347068c31d420382fa02da0fcc39f073618420d1c11d0a7e41d20b7cc0718061b945ec415986f60de41828f4a820f01643ae40878732443c1964047834e1b642984017820e2d8a005c00b0066005c73081590016005c0238d5b006e00cc73080871b620164782827902de05e40b98df91c52174c734809d088e12120b7c8230e261c7c2c3901a82b70e7c818415990323962043c00b002e00cc3f040178016011c019815b1af2254c00b8dcf00b707bc13f8fb4802f002c023815b02b2116c04b80331af2254c38c8efd049a185c2e788510ab2021c02d8e93130e13a400b408782f205cc7098e411f9e092c20c8d6c80b700cc6bc824d10a233dc67d833500b60f1c4a981ef0e361bfc7558087082213c4275826b1c823a9c18c8e90810f254c38c8efd0e3622cc289850f0dda43c202dc24d10a2157401c89530e361d3c0f782030c9e1c5c3c9870f0dfe31f404390c100b6086417a848f0eca3d94400827b0b9a3e020acc15b001600cc05b817d008e35e44a987191dfa1c6c3a7824d0c2e00e413781ef10a23ebc10185591d260aac2f88e130d5205641e385130bf213c475385d31c81056601c89530e361d3c12681ef04060aac70982a70e2e1e4c38787131da631f404390c10012049c2468159020a05fc720415b942e3d8a0a2cb0d0dda2c1a083cb6b0dc22db202ec18514d1005e21b85ef13160f4a005c0470016005c0198d5908a6161c6ae843f0a7613ac50b8d271e0a16643c28f7d04f215b402b84af0d961c9c84c4017801600cc2e78017020e36bc30b805d1cc604cc72b89530e323bf42844133888200dc1fe842880bb185c0b7805d1cad041e00b8037001600cc2e7809708b6041c72b81331cc614ec30b81a31cee05e46fb4133802e002c0198107028a395a083c033006e0ff409981071cc504ce019805d9cce0ff47fb8df70ba6389c2a0868108d1005e0058017142e04cc275853b087e114c78288190b3209e46d6856d00ba2a32099c8190b0e396a00bc03700160ff400b8107887e10a200bca170b0e0ff47fb834b196e25c46d9400b802e041c005804702661104782827920561c4c38f8131015504ce2298599205615b438986cb0f56161c7be8d31095e10fc81440178016114c099853b09d616642b686cb087e254c38987ab002d04ce083800b1e0a206413c813302b632a4546413387fa1c34099415b8b0e3722099cc7d0263015c3c2412f9fee25c2083ca170015017636587250faa005e29084af1ef9002e01f8131008e00cc083801706960ff47fb812f0a82093481586fb010e3f6c38d90890ac61574005805b0e9e1e0c24785070a0a080c17a81330e5e1cc47b2886d1a12017440083a506360d32097c0470262041c00b83fd0491005e098845b012e176402280330b9e07e4097854120561c6477e86171d32261c274801702b639dc0bc8e14825f011c083845b012e176402280330b9e185c841824d20561c6c38c88b30f5a3bf4124824f1d2a3a64231845505261e8c30786110746166c36c813d025e151c0d28685174e128c83a424f930e13a42324249a0561c543d9846883f300cc2e7843f0c2e40ac38c87151dfa1ecc2848a511d31041e0198107029715046bf4107806607e46bd902b0e323bf438a87b30296185c38d87ad116630e422d85d9008a35fc5288463081235945a48d3d0de235340b982cf091a041a0fcc03320561c543d9843f14a235fa0a5c6170295068e4c3919b09d233d20b8c17d1bfd051630b816e826340ac38a87b30e2e1c3c023803302e204c41fe8c4307163752098c033008e05c42ec80450a0204c46e281451ba104c681587191dfa1c4c38f85d9008a110425a8ee91d7e)) (q (ReplayFast.packedGroup 6 0x38247498e95007a31ba05fc2270082408a049c00b0afa381c1c585d9006610a430b826d003a116c1bd802f043e173c84181d720220a1c2be813d01260964114889500e212ec1f34093827a09b40ab8c4913de08fc44a83a680cb00bc00e845b00160e2c01980970c2e15bc32980650d8600a416585ed17390196017801d08b6087c2d6838b0bb200cc21486170b9e420c00581d71c0e15f4108826d06f6055c20c8c4913de019417781f91929019625d848b09b2067c092402f8016007430b802f08b6173c1c585d9006610a4841806500d20d0c07d40658016007430b823b005e0e642e7857d0bde106485b838b0bb200cc214856f0052021c0328093063d02e62a0853d1d4d024e2e78617001615f42f78419047642dc1c580331dde068c10981c903aa2cf40b282a90849019622d90830d0a019411940879d563a646e18eae80cb1a14014839908b6420c0eb809700ca083410a85ad0c1e234c13e813d1766048c069833a80cb1a1433f845b2106075c44a83991c0e16ec30380bf035a008400a90a50daa0b2431e81430942040c0ea8bef0d463a1a014c0910052043423280b6805f002c30b801d08b6173c1c585d9006610a4841856f20220a1c017896d1d563a64757843f0a76210c07d9136805f007422d856d0b5a185c80882870b9e002c2be85ef083242dc11d838b0bb200cc21490830ade03ec143845b2106075c70386850cfe0bbc03880650c6a038425d80870916128426c802f0235019622d908305de01c404b81fb0c7a1a9c14e82490a3206a405c816302fe07540e684ad00ca0aec1d6406580ca024689b8e9880cb2dec0148465092e384a014ce750d6600a200ec0910c2e173c0328457003a15e40058033071617642148389012620a41d9830d1ddd024e30b85cf08ae420c2bc8e070afa0844136823b06f610640b38221208608a426280e1034214bc0ee812480cb002c30b809304b601947774093803a024c354803300160e2c2be861701ee041c014424986620b3a119c45b192108b627b846c8437116420f421980320e6a108c57d07bd07b627b856881170bb404541cf8bae09ba0b6c43d0465059e1828352829319dc5dc40058b460012073c66f0f81010e02180e6828f0bcc772412f8cda1d82061c17d1ad1019600e800b0c2e15f404980f700660e2c354802903da0e8c2e783111fda0194083814d07de06f41b181d303be0a9c0b380c30d721c6c3c18254820f0324194812f021a2b1207bc5cf04da1aec7d98de30711024e00e800b0afa185c2e7823b0bde10541c48579105226cc2e0401d803a02462b7800a805708cc75384471b9d00a67498e751d2a05f41e1401d801615f430b801d04b61704005857d0b9e185c2ec8033071610a400e82bf0052162c2f7841904b63cec0258685029a00ac36c907280571a1433f839904b6012c703814d037a0d8c52d9073054e3dcc2f480570daa02d431e84a1020605ac01586b90e361c4c3c180911baa041c75740918d663c441a7831d1c8500ae6dd863b1c620104084402980161764019838b0852007415f825b0afa00ac3298403005202442f683bc812300ac00585d900660e2c214801d057e194c361869b0d3215f430b825b1e76012c20186850b7617b401482cb087618240488a610126380c0a44091829a02441b1907300ae17a41d080b5031206ec0e480c30d7203dc3898dd51d5e05f4083ca411c8d03de35c87130e3e02a47888dd081871094156402984b6012c00f8029028e0892015c00b0afa185c2e785ef082a10643a09011049209e423e839501861a9c005857d0b9e185c2f78415003a00cc1c5800b0bb210a415f857d0c2e096c79d804b1c0e173c33f814d0c7a02440de836300ae3dcc12784a1020605ac01580b501ee08bc72340f780561ae4389846301ed00ae6dd863b148a38c200ec489003a00cc1c5800b0192115c083812f04221b4c30b81cf063e3e542ec84290b9e420c36c8229153617b401584bf02da1372108c6170ada16b4192412f9d56375474c8d7f1a12341489b812e820f0074244800b019215f430b81070b82073e36986170b9e115c841800b1c0e1764019838b0852162c1cc811b0cfe450a08dcf73043202dc73a8d6507fa0eb2083c00b0afa185c2e0801d08ae185c80885cf0e82122400580c90afa092423e80c30bde194c43283bc8187115c20c8f4f099e0d4200ec0c300660e2c2448329003a032430b8481064a1b6c34a8f75155903de7888ea6818700cc1c5801d0192185c18f8480803b002c2be85cf0c2e00cc1c580c90912126c00e82530b5a073c20a85ef0876084c122858b0652108c2168aab065212040868106803b002c019838b0192122424d8e070c2e176421485cf0cfe00742f686c309021a6434d802b053610ec19486710192030c07b832909020324562846f045a0436788822681873dcc556401d801600cc1c580c90912126c2ec842909020ca42e786170d0a15f42f78415063608647b9841d0cfe19c470385d90286030c00e80f782fe0982061c5cf0bde105417382e503f201ec0f080f704950076342831b04323dcc0a18211043607ec124832b0c6a0e3408d81e903c213540b580f70b760bd400e80c300f604343598ad5159a3af4565411b823606da194c0b7071e36ea18dc329059e0b9c18d449b8c2e2a6a249c2530b5a) (ReplayFast.packedGroup 6 0x104489140a58d721c5c3c9871b0e9e01244049009091a08e2030c0a500c20e5c6ec4061814a03ec014814d087201840248185048204cc11f8fc101820592030c02900c203ac0748feb068a382c71e86af017103ae6e38d971b4e445409c86af09e207f2030c14d0052060403080e90182382c075913280c331846328dc700c2158420b8db0847f00a40a68185048204cc0b280e91fd638f47498e9b0d5e05cc651912c82cb371c6d386af02e630745a688c30a7a1afc1c88dd68267174c13a8acf0b52371c6eb848d04da36c207dc029016e0ea401480b70d621b245d8827704061ac40a6826107e5029601482a91f4e03ec74e80a500823e9c7598055026503ee154802901f63e9c0a686af02ca00f44838411050e10447a487191dfa08fa0b2c16504f903ee154814d00aa44fc14e818504820f4407d42658d5e1b0207dc265013e1ae407d4265848a3e9c037871b11660a4c14784531dc20c8c0e883a304f2099425c84c10c7a277430886db0daa1a54609837685530aa401481078d5e041a075c6af01d50a7601480b70d6200a405b83a90d92080c130829c81d70ab41b4887715d62c640758b82855b2bf45d88b4d01d60d845e242a99d3a0a963e98ea8853b2a1c56c829b830a1b220c1c6c903061afa143c345154509f67058df90ac2178a052ce9d1d66029470e426f84e22ec2081c14d14b60084081426d8ac24002134c1c703220462130cc69169900a60058028849f0ec41d782ee826f05cc7688003026d00a612781410052458c127802902823fac7d382531ba909566d28e4504a71104000424f8016093a0f3c19d0302079a127c0291f4e3fac124424b888a0c02124ceb71d5619ec6ed4241858209a211dc4f109d6390a07bca49018203da10cc17d0ded05c67cc90cd02e100a6014806483d7050c0c281ea842f00046e241dd86b214620b2c04b023504ce2688e4a8237096c5ee407b85c60b8403d82d080cb05940328ea503ba019410b80e9023637840998d8a842f07740328217055e08ea10bc06501d2046c10c81dd80ca3ada0d0c4e709ca120c1c6406582ca046c03281a10482085c21f814103ba35ba120c1a100ca059408d8217087e050429d84eb2192433482a8991033e1ecc7048e57006a39d438a813f057a452404f81731c7506860d082178d72258c38980e9076a0194120811a8343085c032816502363a4c22181a10002371a0d0c24903423962124cceb011509062e484eb124200ac3d74065823608347db8064847f05e407e84971f0d01960b2811b1d3e03a474f8065013a1c4c6c284eb0e3e0ed46ed84471d7e44ac13c85c31e0d085e0b2811b042e08fc032809d0e2613ac1da90251bb508fe0b18dc6842f059410ac0e91d3d059610b821502ca08ee0a08eb0843f045c239421b86d6058210bc21702ca085408d8c89102e08666f08e730a76425a10bc1650236085410b843f1b164594233421782ca14ec08d400793221ecc0038f58842b046c0b2820d887e14ec23389910f66001c12041dd806e14ec4c841b3830a240a0b2c1651d6d06a64dc8dd8834726ac6ec8f8b02fa05e40b985531c3a16a4725419f82fa433c0944165833e059408d8d8512a61c4c38f8d1d1a36285c22985991ee21e5c6ed419f82ca046c6c28eab033e254a0d0d02b033f328c389416f8086082a0b3c60f03f23d320b2c9ab0236376c0b1c4470001055e1388b9c827700b410c412182fa134a08dceb50242046c09d80c9158a3a8c1fe8d8882a3166410b81b28277046c0748ea28237046c0908a1701922a6c2cc8f7d04e2160c76c8123899616da090cfb702373ad40a08eae822f123476c410d84e22a6a083c5c91e3e09fc3aa8906820704fc26b40fb82e638f207bcc0d138903d609080f481c3045c4a940d38d66118205fcaa11dfe0d1a05cc4f1154502ce12d84028127099419b409189720fb2043c18102c9019601b80411ae100ce5a58151166500760e681d509c1002e04985cf0716176401984290052007430b800b1c0e02442f6845b2106019417d8f95010e075c09d4093803a00a42e78617010e002c22d838b0bb200cc21490830afa17bc20c81a503ae116c703854703da00bc1ae863d0b720bbc11482b9214a0f72048c01d0052002c1c585d9006610a403285cf0c2e021c22d90830afa42dc81081a508b6151c0f6835d1eea08a4110408788b60a1c20940658016084420c857d1c0e0e2c2ec80330852185c136801d08b60dec014802f896e086a014c02f0c2e173c00e845b005215e400583b3061a0c44777402f871617640198429001615f4014801d0c2e173c22d85791c0e420c0eb826d04760d341bd836505de225482180e1027a0e9a014c01d0c2e173c22d90830016022c017801d00160e2c01986170ade15f40328091117600a404380b901261a54818839902b63dd47298343214a008402b9043048a0f842f682f709fe05840ea82f081270e2c019801d0bb210a430b85cf08b6420c05c802f0016025c703857d20220c940b78287016607543ef80930bda0bdc16584ff054a058406f82288127002c00e802f0c2e116c80882870fbe0c941c58033017205bc0ea80b30afa408458c816508dd0246017801d00160e2c019856f0afa09b435d80930d5240c436d834322d60084821892d1ef602442428b128123121404880b9017e)))) (q (q (q (ReplayFast.packedGroup 6 0x3f22024c6b5009101b629d8d86803f11443d484bd0a8e2f7c03c801f034e40cc19b401f88a2151c3d484bd14ee005400f887b19a101860a790a880ab002c6e9404b8b0e3a5a024c6ab22260eec1dc877e805301b402480550052012c12d85830c723be4116854701aa1792025c061009605040248fb100da3fac08d80b302823fac1298d9502ae3752025c06f00923ec40308ea900523aac0ab804b1c2501be036804900aa01340148639029a151c261806f04b6296c2c185e500460ebc0d3822311b901be05980491f6201b47f580a5016601b4031844500de1c4c38f87991bda401c13c8189005218e4024814d0a8e130c116804d08ae035462088db0a5e0d7436984b702921fe4213857f0d0a2a22059c049009600a2036c04900aa00a431c814d00da096c52d85831db23be44f790a5139a17941b783590832106c703829880db00a40248061135602cc025816d00da05042a0853b1d5d02ce0248fb10052012c4d58061014a01bc389871f0462329c7548ea71d5614f409940a59b2e37640ab8dda80db050482a90cd1bed01ae7858cc680ab01544d5804880c30124026806100510156024804d00520154030ca2f0b5616c449284151399015602a80491f621d8c030811d0792154a030c0491f6207c40248fb100aa0504090811a80ab01247d881f100923ec413b80b700521b24101805500c2013431c814d0a8e130c11680d51dce115c0258187037614cc1cc816880ab0124014804b04063ec409680a10e323bf438d887f016e0534026805507de242c89285b50b6206844348539091a0e4c158850e80ab0124014804b04063ec409680a10e323bf438d88b30d9209dc05b814d009a18e403081d503a6130c02a8c41048a16ac2d890d3051e27345bf8279082a4372030c0c3163a1acc07d40558092053449880231ea200a4025812d1f6201340d085af10d2123419c8dd913723aa2025c14d05fa46042d885af06c637cc0ea88f880930124014863901ee012c0248feb016630ac0a08e951c1210fc80f404b821a012605980490282012c6e280551b263d2438a8fa70f6643246e44055828237147d380551b92368c86488311e25012e014804900161034059814108823edc10b404980163edc02480b30282374c0758dd480930184025825b145e018405980490052096c02584410082050431c814d14b6008c02b806d00d6029407990cd02f203f429c84870ab2130c0c48223049e2372079ce1901d6385a052c041028205c42a08eb101e60472030c0b300923edc0a08061073e3ac42b08e668093002c02481030166012407c8141030a04fc7db8dd3014a36ba07cc103008205040c2813f1f6e422c2a08eb1014a399a024c00b009204fc072802900fa0fbc70185b50b6209dc54c8a7b153a04ac3218303115d01267db804881e705f4079404984e602cc0a083b50ec6012412a84f101f2096c2018559020e3c842a9410789e205046368dd304fe08ba07cc14108de04e42a98dbb17f222fa024c273027e0124014863901b62b3c8a4817f095203e412d83f5056e100c036881d0ae61084215811f18e103e60bf813f0092452406d84390166091c0838e7f05ae097431984fd01f20b1a09cc14101e6046e09c8eb081e71adc88080f30891041e56786c70942012409f817f01b63fbc8a485d3028209dc1238e7f04d20b6c16b84c7065624342f385391baa425c73340f38082178c4a583c7178d02ce05980f3005233ac31c84b281e7002c0598dc701e6041c74e40b38166043600580e88167002c0798fb7079602ca07dc00b1d6d03ce00582151f6e0922059c2a51bb101be096902b013605e46fc4061888205042a090cd096a37da014c00b1f6e03cc01480b300de01844d581411ba611042a08a51219a1ecc70b87150be644042a940f3805202cc0378061135604e2059c06f1d5201bc03081a300de0184735803f135606a2037c0290d5e03cc030814d00de287c2f980b30282053402680fb0ce2296c12d85830236008c3288223082e12145a640fb97ea053457e833502820f1403e8c1101f6303c5d881fb043a0df45e240fb8802302a079c10d01e603ec030814d00de02ce12d858301660dbc0de410d8d5e00a2079c06f00c205341e2807d15fa2fd412d8ed9080a45ec5b784cb0f4a0bfc5ff87391ef101be03089ab029a0434014825102ca01bc61680f31f36129c20a88690b4e0fc2079c15701e60f220b2c1411b5e11041e4415781723d24246871b10d221fc2ac8f8882671abc01f902b120e1c6c38c841110fe3bf428683831f1104360ab810d00c205341e2807d080a1e9439c816500521abc099814d00fa09bc11c827102f22c6211cc37306d606ec5758b5917260eac82241658f4a1ce403e812b04e22baa045cc8f0e350186045806100520594025823902823a5c7d38a2f1d424074122843f0a7e372c23387b7116643ba11cc08b01d20594025814d00c200a408d80410282449c6e941658116018401481651cba050474b8fa704723a820b2c08b01d201840148fb7027305046e984b51cc9022e0308141027200a40a68165047e012c08d808a847f3edc0a08dc51cae3fac01f8f091d2905967db81648117338c0458dc4847300fc78441658882028c0a08216827300a40758060826709dc3648bb081d7010430f40b982f21abc7a4817b0e32) (ReplayFast.packedGroup 6 0xade2a2844d0ece106420d8063088a1c7c3cc90071bda062413c845e853b0adc7db82bb1aea161c14e42bb8576350c15f85871b0d0afe2758b490a7a362a15dc5870576058c6a042bb814600042048b490a720a0a15bcfb70416000422382b68573152c14142b78b0e0642158ced11a990abe7de8d60855b199c0e08f16855310cc858405d802a008402e8dbc841318b488d412980520642001c4eb016e001c09487c90fa23b4c4b180a11382000c104811e80eb111c09580752125092e1258712854b19ec6b740af8e261e6438a841b015e359c73e429d82c635ca14ccfe10856306a14bc1d10b32186c2c08eeb0b6d0a0e30d90b108360a0a143c61b186d0a0e2268599199509f63e7887f1eed09d68578cc680eb01d4390426f9f163a520fcc6d90836106420e844d05f211ac0fc8f4e84bb0d545424211805205c2100c78f2181059e100816684070b7412e4031822200c2017c4f5005d04ee1018210804f009c09d426d84060bda134c2970015098630c800a84bb0b5418b425b89fa0c9a12ac41908e102be390879b015d080e21a800a800f001c101412d800e04b2129c0070e5909460038c9c8493001c64c4247800e30ea11fc0071a2d08f60038d18816f001c05b4239800e343a117c0071a1908b60038cfa8447001c67c421f800e320a10ec0071a25085e0038cf6842b001c688420d800e150a105c0071b0507de0038e6a83e3001c75441c3800e3aca0dec0071d6d06a60038e1c8347001c1ff4193800e3ad20c8c0071b0105c60038d7082df001c672416d800e33a20b4c0071d3905960038e9282af001c74d414d800e3a7a0a5c0071c1505260038e1a8283001c69f413f800e387a09cc007190d04ce0038e3c8257001c6f54121800e392a08fc0071c51046e0038c9a8233001c724410d800e3932083c0071a9d040e0038e4081f7001c70940f9800e35e2066c0071cc1030e0038eaa8167001c6c240ad800e39a2052c0071cd902460038d5a810b001c6fc406f800e32c2036c0071a5d01560038dd88093001c6ed4043819a064a003c00708ba00a201cd02b0e361bfc43f87130b9207bc46390511e1617841418048800f01b401c8007018601b401c8007008614ec2c38d728087001c03680390086285c45f8d2a800f00e40a08085029600e40a080070882021469688210816015404f806f0e36005402986ff2136452c6ac4085800e00e40428a1701f102163ee808480df001c2058409061e010a003c141007201bc0a5800680df285c03780858072007c3d48cf1183e09fc612805721323b54789406f8072010c000820d1a6101560b9817901f608f2003c04308ce001c3d984110e2a1fac2ef8503013d001e021800708cd011676c8e071f4100e60228039008600dc0a0861f13ee3752022c045007200dc04e87150f66015430f804280ab05048648eae808b015470380450b0614d402180370072187c0218141006e0244685808480ab0114021803903da06942a39053006e050402a82792136005403980911de601bc20c80d50279024630f8d0680df008c00a8c41084e15c47634055806e0504056861f1ccd00e602189530e3622cc022845d142e03242c380390b060ba476c841508362f7c0fb87850b323df403b84cb0b6e16f431c824504523e8414786d5038500e64a987150f661c5c38787130e3e1c6c459803700aa00e489390c91ce101564a987150f6600dc30f90c91bbd00e612690f1074600e2022c04300da0154021806d006e285c2c389f70089015601b81410c3e3a62022cdc91e12373201cc0390882016477490172115010e0378043020e02ca021c06d028201bc0838e970086340c022845d1c0e254c389871f1db2129c7d08e17043e3ab40f690f500a902160f68fa08087041c036814100de254c38a87b30e2e39941268e9708ba214402d855900aa460470b870f049a050405690c904f23ab484d8eb100ae29441058407008501be229806d142e041c0428d33188a35d402287851efa16647b88057095e161c0378d86810b117450b80c90122021402282e9082a2f7c0754085820e117450b80c9012209c441d80851b6a254c12688510e2e156438791811b361e1402b816e812301b450b81071b96021613f80591f8a4262037c4eb00dd01b60368091020602440a0806d010a161c0a588be80db041c042810d00da0244083810d010a361c86487b1076a0fec2e184eb028235f422080a4821b021408381410b0e35f2081c8bf010a284a052c4530b321e140528f7c8123041c22e80e9010a024469880f91a660ed427582651a690246083808508ba03a40a085871a5902160818119020e1174074814100aa021422e80e902190216229845d01d200ec1fe83b50b321e145fe8f7d17be024402b811b08d23f1c42487b10f6a123c24a85590e1e021412283db0b7a18e4267867f17da277408985270aae45da08dc53b0a82377a08cc03b07fa42d44a9410d8282161c02a410788ba002a081c4411edd03ee2e98d3c81f3110421f8d30814b015c05240f788a22f7c3bc40f3863a4552075c4530f0a3df47b885990b06381c76c80770992132c2668fa10b7a08a450185a0818705046b740b3828235f2055c17f028626b408c81e303c210840c89149020a0054493406f888214ec864806f0f610296257806f8e3e1eac055852104f2)) (q (ReplayFast.packedGroup 6 0x12bc27284df0b5a16942468b19201203fc11082ae806b152c858841b0832050c226817719b203948ab402d8056113400980a30286152c0c290b10832106c01682e305be18dc5bc847b036e00d40f2832b0746184413c8a26805b00ac2a580130286130c3d3802d01b6032c07987130e3e08c471d915f1d2903ce81589531aad032e00984d7019603cc7508e3f1aea05cc80640f38026135c0108135030a0a9402c89530e261c7c0798d491d2900b6015854b2162106c009814309861e9c22680db005a01040a581630e261c7c07a81658e3e306c8038d53031e361a0b1d02b209e38aa0a5c185026a135c010809d0e261c7c07980f59afa39148498eac805b004c01580db0a9642c420d81850f4e050c22680a3005a03d435c871b0e2621fc3a7814b22be3abc3ff8e628297389c6a681018d262024126869c81eb004c0a181850986111403186b90e361c4c38b86ff0e3e1e6460d8793200e37b40c4827903ca183c2c6859b07d6093c25780d920e2137c080848d06c2402458c88591a8d00b6020854b2162106c4888143030a113402782bd2082135c246802d03421ae438b8793079a156424983a481e7401c6f6818904f20794107824e81b7152c858841b0832050c22680db125a05dc8b980e582c61b6c3a040cd888a01aa015c1a3005200ac2a3837f0062001c411871301ca028c06640e583e203d410540cd8d9202dc06486b711dd00c600980a3005203242a38143030a07ac0f183a3031200c435c871b0e2622cc38f900701f243c40664031830a013c7038b7901e500ae05180290192004c0a180e500ca00ac0a5816f02d205b4108816512a629f435787131536103c56c871f218a0a0480380311575052e0518029019201940a580b70d92060c78881c2830702dc35b8ad88297028c014801300ca050c0c28241039e052c0f8824303ee082c0318fdc8297019401480c90d5e2a1c56c81730306052c08341cf802600a40a186672082123400081c30486048429e8476800300ac00041a3816205a2015c0a3088a00aa0c6ce0701ba174c78a86c90586073c31e418b809e1e9c2c3861b0a96244403d86130f7207e420d837f1c0e03742268143030a090409a90410c7a08a43698f830712335c30586110996164477a417782fe43520b1c4c305de1a1463b84e48297047c5b88102828f03342228f5a81e703740058143030a090415e863d087220fc1c840ed9a9202b2068c0f3001d004e009804b90c2002a012c49720ce14e4134401382c6004c0128e0f01a2012c068840d02d20adc1f140d19d4202be22381771e9100960b180d10026052c05785870c36382415b802481a3058c057801301a201642c38f490e361c4c43f82c919c2337474c80b91eee3e2424884990b8a171c400879f0fc6068c7ee856a81a3161c058c67b02c902be00980af028e3832057c163002602bc05187fb057205e413740af8ff6055a009c0d10162113400981630c3603b42a285870f72385c1fc80ae81db02c4068801302c6186c2a4844d0c261ee420c81f903160fe4163818d01ea03b4100418b8b0e0ed402c84971e9203f438987170e321cac77e81dd031639120eeced30ab205e42c38d0106fe033c278888913ce07fc289818906323994354835d0a5e073c0aac4b702a9062e7a480fd0ab2161c680837f033a06ac82c8533096e1b4c0aa805b1cc90556703822907ee18f2068c0b10026058c01d80a301a20ae44dc8e1681a3058c00980b10c36028c2a590b108363fdc1fc80d105723ab2068cf490e261c7c7fb83f909d627445a482790a7a3c1c75840b18026058c05881a90b0e07c4222807d04860a72058c163002606a40e18447043a08fc0de815503e23df425784eb0a7a125c1da8059111a02c439087230f961c243ba850d1d0a03442ed41558026058c0d481c3088e0b0207ac45707f20a62009c0f50026062c0b1803b00b2161c0aa81dd18f631fc04e871b0e261c5c744887f0e3e1c3c4a18e19101645320eec61b0f72152422b80af815e254a0aac03b07f2027438d887f1f7a386207ac18b0b0e004c33d80fa8027085c30d81630316115c28b83b500b215142c382bf0f720dfc20c81f904fe125c7a480fd02f2004c34987190ab2157c2ad8efd017234246838e6703e62f5c0aa80f51c8d05560d5818111e63a4411481dd163103d601d809d0e2e01641da80cf0df21c4c38f8ed302aa016c07a41ab83560d7210bc1630316115c28b803b00fa161c2a382cb042e08b404e87191dfa125c07e8ff702f208ac05c855f0ab607ca165c3f90aea1e3c3cc8787095e111402c83b50b9238d2160c3f9053b15d444b878e84ff0fe41648e328457161c3579136831b115c1fc835b05321c2a0c5c18d028e062c22681630146186c2a582b92162385420d83f90e7d07ce28a8513041a13bc2768584831b058c0a3818b01463fdc1fc849701720ae4757418b82c601640c58d490291062e66984970172064a0a3c7fb02c503d604e871b116608ac0c5818d019e1c5c39587131da61bfc13f800122aa41dc0f9910305220c840a380f50df9058e14e82bb02c60a946ba416385760a740b187d31af9058e15d829d02c60b041658d3d092e02e46bf42cb8082027438982c98c360ada163c61b056e32d20b1c2bb053a1f4c0b18d7a85831f4c07c42bf8c36434215dc7a70051) (ReplayFast.packedGroup 6 0x288c62084df097e0032004c029001202dc04287131da61c6c37f800701a2028c00280030012000400381870026161c01480b7010a1c4c38f8547001604ac08f81030d6e0aac80381890d92018a009c587016e00a42a384570016014c76c858307ae107420c894700f6057406a804504521b4c29686c90d6e13342658b3f15ce2d14586827b00fe02ca004c0050006151c0048051094e03740a181850366168c7e681050482036415a89dd001b129c02881431f9a151c2d180dd08ae38e48c084e7083215fc2d780d50da60c2a004c00d0006161c004812d0052151c05180850e361c4c38b88b31da61c3c01380c909e2016400990570312051c126858f0101009e04881410e0203e2006c0030b0e002409683350052145c000812b023e041c08181791e9201641c2871b0dfe0edc2e481ef006a3b6c13584ef008500260518005000600a4029854708ae161c76c858307ae107420c894700f6057406a804504521b4c29684cd099616f42cd824f0b220bba001c001000a016c00480070072000c12980b7033e14e40a184a700a246040138a231cf1000e01c8009016e00040068c27000500e6002918300b5002602d8001000a06cc01c800904a605cc013c0210052064401b8143094e1e140c980270d5e137c29c9064801300e40c780088073001402d8431066a000408c82510492047c2238253230a00e202dc0750052021438987190e3e3bf404c805b0292424c0a0405b9d86016c0c840998002046409581791c6e043203ac001000a00a403a8ed9091a021438c80991dfa027a03ac14900ea050204fc00102f23b0c12985130d5e064a04cced9091a046409584eb184e419a042cf4912a6050202eca8706e62b62000c00b000a31cc0008cf100ba06a413181f080bb000422b819d0a8e13e429986d320b212dc829805d19e20a8c002800b008a15fc0518029019231cc8b6801304e200640bc8a811de60f640c0815f094a40e405b82cd06590006014800518e6002c00081c3035202bc1054001800a028c01480c918e6019c4a98001010a016e02c805b01d902163c280151efa114c5ef8ed90b0603ac2658c230c720542033c191028229340594063965a0b14184855480bb13e40d84035876e0332009c0fb15620212002c0050b0e028c00982b90009004e01a8013000a028c0ab821100fa016401b8109026603240314035800a161c002803501460ae2025c54b02863364229817f00962f7c0e8805d0f09012e31c825508f500d602080050026002c01a807d00b21ccc02581c302120484031c0ab03120382025c013006a01f4005873300820014025825300c608bc08c86b90b3205cc38d8719032621fc77e86af1eee3e244a58513081e123c1e38281025e2b0a031c7fb0069012e03e8733015606240cd819712a6038438d8713042a08e443f871f01323ba4056840b0bb900d60058005002604a40148733088e1ae4389871f22be041c0558189026202a2016c00b02d10016002861b000a098401680b1081900b6002861b005a0104002826103e2030c018c6af20ed00b6002861b000a09840098029005a174c0188035041604847e5817300cd00c6009800504c200a401685470ba6050c02083f9048644dc2618529013a1abc01885e3016e0f1c224402d800a00a41308041005a00d410581bd03863f2c29e84eb03ee034c0e780b6806b018c2228041076a027484486fb02a61c4c326855b05021e640898381213e39f423f87e7025e1fb448387710d1a1f5a016c041044e090c89b809d0d5e14f427587190bc63bf41e3850c80571abc6528f88801f003c6a5400580960012004c447026d001600980a30056113401685450f720afc488841903f2050c3d385d3000a0a7c15082d505c218bc31b807b0d7e013c12f8c5300120ecc13b8b7f0aa632fc0658cc28013050c0c28377020a071c79e4005805600b42a287b90f4e0afc0fc837f002600d4364818d04ee00140798713059239d474c86b31761001601a802b005a15140518013089a0dfc3dc841908360afc0fc815d031a174c3d3814301ba027c35c871b0e2622cc38f800919ae1b4c002863d0b2a183c13c80a70aa635f47588e650752093414640a78d721c6c43f8277014d001631584a90009029e19788cb0d92314c2dd88291cfe15645bf8f89023900261bf80dd0312002413c860f0c22059c2ca86d301ad027e2a282c7019645a201ac02b089a00b42a287b90832057400985d30f4e050c15f841b0146062c0c2803501e61c6c38988b30e3e0b246b78e57013e3dfc87840358a8a174c051818b006a050c0c28241089a1ee420c815d0f4e0afc20d837f01ba1ae4389871f013e335c0f286d3049e18f435f87590b36155c2ac873704e2123458a409f828606240e3800904f218440b3852b0d0a0c4c81b4009814e424400482b0806b010415b906e805b00ac2a590b10832004c016817f08f600d2016c02b0a9642c420d87a7005a113404f9169016a3a8474b810f1c7d02d62a9804110461c4c0b28e4504ea3ab204fc02b005a004c05180db0432027c389871f046202d206dc6c90a961e9c0a186b90e361c4c38c887f1dfa032c5eb846f0476144c06d8eaf1f120f1c5fa40dba2be26f472340cb8d721c5c3c987130f321c7c38d887f2162106c226844500c6306c6f6852904f2183c139858d07d6))) (q (q (ReplayFast.packedGroup 6 0x9e00284f1001e0044024817300ae009c02080a100aa1c6477e871b10fe186c03b86af00562fd414d8b3c804f1e9c0574011800a012402b85490a2e040c008801b02260fe40134011800a015c0818049001e05cc030848d0036208c38987170f321c3c3c9806703f6050c00280570206044c024854901ee041426f805f095e0042033c00500ae040c08980891f9603dc08240618d8a040a007c049000a003c28b854900ae040c07c801b02260474013c01f0209003e2788517001e0184067895317161c0c38b83870e56009c017c00500921524858812d0c25009e24b8b49004e02e4017874b04190186002800f00ae02d4278804902e6254c38d871910fe3bf407d86af0056186c5fa8b3d0d162e72007c049000a003c3d38090801f015c02487a7001e125c02487a7000a02e403b40578092152415440558f4e012600280478052019c01b809d0e36002c02a887f0b923ddc024402f8222041a00dc7a70211004601d83f91fa20fa2002c0470a8e015c00880610da606948298057003600bc0024061834a414c02b801b1f463d3c27b84f500de0016002809480af015c005806080af015c20c806f8a924172031c5c91f7d0186074812880af151c1368feb00ae00fc074811e80af0694062881b21a100b60bc813e80374064062800b01d23fac00d802d00c6018200dc1a50a8e414c0f6802f008e15fc0d2802f03da011c2a39053036a426c142813d00361164779842707b210647a785950a5e1814091401b8a8e414c00d857f0782109a023cfeb009e002c3c8400580e2015c00a80210fba06942a3905308b2049c0a1814f008e01bc00240478a8e1b640238f4f07a901be014824704460a8c10f811b12a60edc01b8179019e1c5c76d870f00de02041228650812b008c00a857f18823b1c213407b8326027c036c0c50c25014606686ed0dce2dd2008c44f103d003e0088d4b001e01846b98171015e30cc61880c5046601ec69d8f030312152c0284011801e05c40578c3318620314119818103320ec40a781e0801f05c405780c51ac601846b9817100da106421a8d75012a35bc221800f00c235cc2758171015e113c0cc8fcf017a34ec13c80111e91025650b80ae80db02bc0b8806d08e901ee1d880c5109901b630d817080c305c405780c51aee02bc60c80bb00da358c03d8d7502e230cc61881a50a92394c12781e71e461abc217806080db01b46a5807b1aea05d404a406d80f635d42e480af1aee01b43c681af02d60c644b3406d80da05c203dc88102e101b606280ae80c323ac78f404f80c20ae406d8639000603fc2a587a7122201b403d8fcb023a034402780f480c3031431c87288073110c03540358452072a00fc0a301ee1ea467884bd003e03e402b80c900c2040c0bc8f4901fa125c0678039076a1c4c38b8559034e1cac01a81ff011104761fc8ff6812b0c7404a40e1873a020a066cb670dbe2d92063c53d17dd01d60b9817902fa05ac09680410832031c04e80750e3603ac0698091055a095c066407592a61c6c43f817d0b9201d47bb811c80eb172409689530e3621fc389817302f205ac20c807501c20ab47bb80fa81c3172443f8f77021901d637f874f02e605e4097807519260382097c257019501d62e4841922e6174c18c905103de01d4490804b00f104b621984350206031c05789530e3621fc7de80b082572b9459e807f161102562e48fff09e20252094c02902e2047e01680638b92254c38d887f00c5000600083be823300046264113800231aa087c00118cd04360008daa82130004699410780020652082c0011ba5040e0008dca81ff000462a40fb8002367207cc0011b3503d60008c4a81e700046cc40ed8002368a075c0011a4903960008da481c300046cf40dd8002365206dc00118b103660008d2c81af000462d40d3800234a2068c00118a103360008d26819700046c740c9800236a205ac0011b2502ce0008dba816300046e640af800234aa055c0011ba102a60008d30814f00046e440a38002377204fc0011bbd02660008dc4812700046ea40918002348a044c0011b6902160008db680f300046d74077800234d203ac0011b6501b60008c1e80cf0004036405580020152024c0010091018e7bb814c807f0004005806d007e03a40b84051829e07a40f183b1030d00fe01f800b041500fe028803f00cd0146253805107b2018c005820b0ab2172400588850415018e6398528807f0004005820b00da1f7407c83b700c6041c29484f10b9202cc357817b11c21b040a0803f011210c404840638002002c105806d09f202cc7e781410b9205ea02dc0011bc101663768bf280a70b6c17380770125010e03c859d05a500e62288bdf200500d67b685970f52008c00a84bd0a8e239c3fa84190692457433f85ab1d161994112400d8d6e0034289848f078e12542f08f890b8e17142c2820c804f00f40bc8fb8802705e40fe400d82fa3f9a004c17902e604aa002c09709e5000600280010007152c1544001800a002c0018009000200340d440018016000c00280090052082c00081790242033c55f801f03e20edc02c80131db607da009c0050016000c0048abf003e07c42a3823d00a601146208f490da6092a004c00b0006070c000800b00060484014820b00b21752001c00500060024006c4a70a8e050c2d180511f9a) (ReplayFast.packedGroup 6 0x1e403690d501be106404c84cb07a5003e02a85af0c72002c04580430ce2003c26784d509b61a141ec801520e201b402b400f801e079426c8ed904e22c52007c005039a075400b804f001d01660ef8004809f01fc027405580760012027c04f17a602945ea404f809e2fc43738bf6809f1b8402c403d86960a52002c09d000900a631386310d7d00160058029012605e401e80050002070c29e84eb1546042c7a487130e2e028454b8a811076060402d812103e2033c5c5805f1d062482018c53d09d62a8a002c0a100620014543800b0c7209cc138803700c6013c11e808307620acc12c809e8063002c050803702f200c40494005801609cc1b980050c720db41b9805d009e00040b580a112a62abc38c8efd004a26f40e1821501720154077813d14fd0176000808b0d5e024c0e1853d09d6419c2468032800b0d9c045816b000a0194354805c80cb0c7c026c4d500673b641384005803e00cc026808f000a16cc26c83d8806700cc174827080672b4419e8070805701c40008075086e01940288419006600ac0048b4d0dc21bb43758b4f16822d2c36d84db06f20ddc09582131ed100ae000806500ee000c033809501c61b6c053896d126a1354338802b04e100ce038800100ea10dc032841900662c640048067012a1b6c0dc9130806701c40008075086e10641af80870012019413880330ce61a5481882df008900ce5a780330dce2d0426a8ed880e301d421b8b9304e210544a9871b11660a4c148824504f201c41b680530b064292038c419082a2ccc0048071000501d620c80750871029e053833f0dda1b9c60a40a7867e2f9436f8be2814b1b7c5e740a383a600d2038c02100e101f61838213008301f412f400580820012047c08f0009028615d8004809b0134002403f807e0012012c0510049027e16b8202805b0144016409d8076184a043c039010d002602880088133011c09240978086183a046c0430c290106020808c811f010404740958072096a049c05103510226028814880d704e4028c06b0016014404980290111024e8c1814c811301448c18088805317243578029000a00dc483406b801601aa028c0510123002c045c06b02510226035816880a300a4002800100a239dc0e181f7049a40ac38d874f094e46040a18559037a081405f82a70a4a02da028d1810ab200a40028051014a022c4a9405180520014126902b0e361d3c0148005006e081a00bc051002d003600680e080070d0400140858686000a041c23300050206006808280f306b40014077988e000a03ac26d000501ce8d1800280e33f5c001406f83ae000a036cff9000501ae074800280d33ae400140679436000a030ca170005016e0df800280af432c00140559ca6000a029c1f50005013e05d800280973684001404980e6000a023c0710005010e22d8002808301a4001403f8182000a01dc0c5000500e60cc8002801f003c01c8aff0dda2bd201cc6df0dce2bca01ac267006a1ba437186ef17d500d601a86e70dda305a01acbe70dbe2fa2017cb03162601fc56e402b8b1214d2013cf01169500960d4813f1c6e052200fd075003e1bb43748be0803f2f8c3778c1080230d5c10d400f95f62be43708af0801b025c001c027008e2184001800f00221abc0028037008e00042a58613216201d415c88230e361c5c38c887f0e1e1e4c77e8e370156043c006400f808e186c226854b003d000e00180470f16040c00280110002152c0a180a3001e14f41418185020a0fe47e58b3b011205cc33380c88023011c0088025086a016a008c0470f4e009420d80470c3600142ec80030f1602c4015809307f2017c4a987110e261c5c3e690890ab21e643878245091a0d6c2dd81270b1a333c1f48443095e004426f402b808e113430d908300061e2c02780430b0e1664029860b11a600d41958633052d00966108046801f154c788800e800700040238003089a0094015885d020500ae0018025016a05e4053802b0132110c1db84eb007a01aa012c047004a1e9c0024025805e13ac0158039092e04740098025020a1abc049403981ba0fe4023854b0c36031c07d402f805603cc0558027023a0012015c2b9008d009e3d380468007000c023401f88f204b423840118a8a027a007c0010145001600780050212000405485c90022034c03b827d068d006e1db803880230014007810900ee172400080a9007e3ddc0bd87f30fee02444908efd01b238dc0258528801f01b401f400590c200fa000c00111020122000c0050002174c15180570092152428b800f020603e400f801b023a0412007c001005e01242a484f90896067429988a320b2174c1518005050e186c06a86d3001e03ec35785e30ab2158406581ab02a9003e00284971fee02e403b83f919e2024a000c049000a0004064800f0f4e03aa007c00500ae03b401d81190a2e254c38d871710fe1c3c3c98587021a0394357800d9f123ddc7a9835b0082156c2e3811501cd00060028173004e254c3898ed3000200bc0028049001e00444a987191dfa1c5c3c9871b10fe00dc0b984f10a92145c02780f7001a12343628f530056024a006c14312a61c6c3a784df095e00340c29041020201e404286af008100364a987191dfa1c6c43f803717ae1b2402080b301ae003430d8bf48083254c3898799006e017c1fc894b07c9)) (q (ReplayFast.packedGroup 5 0x8d404b4027800a00fc01b800100aa001c24684d5014e008e007800904a6026c38c8efd004a02e46e081c2803f008c199801f00aa0144003800d000a000401f81d50db60de41bb830700fa084c7a582370b6d008e0028021801a091400bc2930ebe1c544a9803e800f001401d8007016e001401f83a9001a091451a8f0e801f00e40008181012a005a006c0050076003401580210c72008c0038009012a003c0ef81d909ce130c24f8fa10afe2a22007c001004605ac002803b001200e40038095002e003c00685e6804700ac00280210002003402180610046074c0e681d5006a139c2728605093e131c02380528047003c002800d00460a240ef85e680470084002803b004600ac0078051007e000400686db0bfa16f42c18b1b163a00bc0ac86eb03b225e2010c00f000a008436780488043003c002803b000200340b58007001200e404a801712da077c5d740178db60cac0b080210109003e011802b000a00ec000800d008a00cc0138639007a010c00780170bfa1b542de83cf0101005e006800501460a22007c005001a07540268017001e0a2c02585bd0c022c8c5938b24809b17f42de804b8b0609c2013c005001a16fc02481d503be009c30382d8806700ac011803280930034002801f03a62eaa022c0050076001c004809500e600cc01ec48d007a08f405c806a807b0114138402b800a00ec0484023800a00ec0054017800a003401e81d5161e2c2a001c16b00060022007c00d000a0bac0ef8288801b001400681c7000a003402a803f038207240dd80390012003c00b807f028a2c1200bcae715c21bb4571400f967e2cc43768b3a801b01540058005007e003c00086db00aa022c00b839d0c0a181c51e800d03a6076403385bb0012160c138802e801b010c000800f002e00343028279000a00fc02a803712a61c6c4598b7d016e00ac0b5802300c6070a011c001001e1b6c02a8005007e010c00b800d12a61c6477e860504f21c6c4598b7d016e00ac0b58025073a28f40438253051e0934045853d1c6e419c08b81f6802f0154000808b001e005c0258049008e008c00a86710c7217f42fd85af0aae0f643428fa10daa2dda00bc0550096003c000808b0092011c00b868516ed005e00a867105be1b5462080970b4a16547d083d8801f0154005808b001e005c053804d1269005e02a8005008619c4188805903a6076400b800700120ebc039809500f201b406f809902c2132c12e8b14802f003c00280a103b2074c095400f80aa001400580a1011619c431c85af001e074c0ec8017005e09c4139836100de3b6428c824f0996026200bc311008619c40038009075e) (q (ReplayFast.packedGroup 4 0x254039800f00721afc0dc865d0cbe003400983b100220ebc03c80df00d9004e002801316b62e645db8ba517121bbc7f28b9103b62bb2009c00100061aa400a86e512ae2e840098b84802b000400186a9127e2e045c7801381e2024c04484eb13020992006c005163e005458d81df0dca2c42004c00b0002001413880030412002400680130d2a071436d8875221a40c435f806905ce197432f84c7003a0dd2009c005000e002400582710026077c0ed81d516222c7c3728b19163616d40174013800a001c0008009001609c4001801506d60dc40e6801317222ba45d48ba70b6a2d7c03f8b9a802709c4004800d04a6000c3548f0f0e361c644598efd004a005c5c48aed01de004a00bc6e721e22d5c28e80ac802b00340028b1f16022c5c28e86e7015a093400b400d800600140e381c90376056c5888b170dce2c7a003c03f0009000e002800307460082001c055001601540458007001a0914002801f0b5616d401f8003091a00544a985e70e3609c445982e90836009a00ac005007e00dc0008022800700140068055003e16c401f80370002010c2d5808b000e091429a83d907a6006400a84190836000c04d871b1166009c30286db00a609c41bc402788aa023200fc05501160034002801f062a16cc2d6803f004e14d41e980410836) (ReplayFast.packedGroup 2 0x9d0016000c0508037000200b40de807b00c213ac00d80c28007001401d80070006002c3644007800a00fc00186a9006e41dc002803b000e000400186a9012600c40e140078276001401d800700860cd40018001001600a413880090302)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30564 : (runProg 6 (evenMask 217) (s30564,get4 s30564 0) p30564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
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
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [24, 58] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h24 h38 h46 h52 h56 h70 h80 h85 h100 h108 h116 h119 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u22 := (R u24 (R u21 (R u6 Z1098 6) 21) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s30564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z898,Z4596,Z898,Z898⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5839 u56 56),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u119 Z2839 119),Z7240,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R Z162 u8 8),Z4078,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 Z1154 24),(R (R Z4753 u8 8) u22 22),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2086,Z6201,Z2086,Z2086⟩,⟨(R u116 Z3093 116),Z7700,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z506,Z4248,Z506,Z506⟩,⟨(R u27 Z1403 27),(R Z5058 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2332 46),Z6590,(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3327⟩,⟨⟨(R u80 Z700 80),Z4426,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u27 Z1559 27),(R Z5432 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2582 116),Z6858,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,(R Z4636 u56 56),Z931,Z931⟩,⟨(R u101 Z1895 101),Z5962,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2917 57),(R Z7291 u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),Z4116,(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4813 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2147 108),Z6282,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z3144 121),Z7760,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4290,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1467 21),(R Z5111 u56 56),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2403,(R Z6706 u128 128),Z2403,Z2403⟩,Z3384⟩,⟨⟨(R u80 Z757 80),Z4468,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1603,(R Z5478 u22 22),Z1603,Z1603⟩,⟨(R u119 Z2639 119),Z7057,(R u119 Z2639 119),(R u119 Z2639 119)⟩,Z3653⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3996 u8 8),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z982 91),Z4670,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1962 37),Z6010,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2947 57),Z7362,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z384 80),Z4168,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1352,(R (R Z4862 u8 8) u100 100),Z1352,Z1352⟩,⟨(R u108 Z2205 108),Z6496,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u80 Z603 80),(R Z4328 u22 22),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1510,(R Z5174 u56 56),Z1510,Z1510⟩,⟨(R u46 Z2449 46),Z6759,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3447⟩,⟨⟨(R u80 Z808 80),Z4522,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5615 u100 100),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z7125,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4030 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1057 21),Z4706,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6138,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2980 121),Z7531,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4210,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1384 91),Z4910,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2272 108),Z6535,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3268⟩,⟨⟨Z665,(R Z4368 u22 22),Z665,Z665⟩,⟨Z1537,(R Z5348 u56 56),Z1537,Z1537⟩,⟨Z2560,(R Z6805 u128 128),Z2560,Z2560⟩,Z3547⟩,⟨⟨(R u80 Z824 80),(R Z4556 u100 100),(R u80 Z824 80),(R u80 Z824 80)⟩,⟨Z1774,(R Z5747 u56 56),Z1774,Z1774⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7171 u128 128),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z908 u22 22),(R Z4606 u56 56),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 Z1879 37),Z5850,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u119 Z2851 119),Z7248,(R u119 Z2851 119),(R u119 Z2851 119)⟩⟩,⟨⟨(R Z167 u8 8),Z4086,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4766 u8 8),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),Z6222,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z3106 57),Z7709,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z510,(R Z4256 u22 22),Z510,Z510⟩,⟨(R u91 Z1423 91),(R Z5084 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2345 46),(R Z6599 u128 128),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3341⟩,⟨⟨Z724,Z4436,Z724,Z724⟩,⟨(R u27 Z1566 27),(R Z5442 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2587,(R Z6877 u128 128),Z2587,Z2587⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3974 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,Z4644,Z935,Z935⟩,⟨(R u101 Z1899 101),Z5974,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2931 121),Z7312,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4124,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1321,(R Z4827 u8 8),Z1321,Z1321⟩,⟨(R u108 Z2159 108),Z6358,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3158,Z7773,Z3158,Z3158⟩⟩,⟨⟨(R Z586 u16 16),(R Z4300 u56 56),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1489,(R Z5117 u100 100),Z1489,Z1489⟩,⟨Z2418,Z6737,Z2418,Z2418⟩,Z3401⟩,⟨⟨Z761,Z4488,Z761,Z761⟩,⟨(R u24 Z1621 24),(R Z5491 u22 22),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u116 Z2678 116),Z7065,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4006 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z995 24),(R Z4678 u56 56),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1985 101),Z6101,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2951 57),Z7372,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4180,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1356,(R Z4869 u8 8),Z1356,Z1356⟩,⟨(R u108 Z2250 108),Z6502,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R u108 Z607 108),(R Z4336 u22 22),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1519,(R Z5179 u56 56),Z1519,Z1519⟩,⟨(R u80 Z2470 80),Z6768,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3465⟩,⟨⟨(R u80 Z812 80),Z4530,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R Z1734 u38 38),(R Z5670 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7132,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4038 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z4714 u56 56),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6150,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7541,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z463,Z4220,Z463,Z463⟩,⟨(R u91 Z1389 91),(R Z4959 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,Z6539,Z2276,Z2276⟩,Z3276⟩,⟨⟨Z670,(R Z4384 u100 100),Z670,Z670⟩,⟨Z1541,Z5400,Z1541,Z1541⟩,⟨(R Z2564 u52 52),Z6834,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3568⟩,⟨⟨(R u80 Z828 80),(R Z4568 u100 100),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1789,Z5751,Z1789,Z1789⟩,⟨Z2794,Z7179,Z2794,Z2794⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z914,Z4616,Z914,Z914⟩,⟨(R u37 Z1885 37),(R Z5869 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u119 Z2856 119),(R Z7256 u128 128),(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R Z191 u100 100),Z4098,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R Z4800 u8 8) u22 22),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u46 Z2124 46),Z6238,(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u57 Z3118 57),(R Z7731 u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4270,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1427 91),(R Z5091 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6612,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3359⟩,⟨⟨Z742,Z4446,Z742,Z742⟩,⟨(R u91 Z1585 91),(R Z5457 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2616 u52 52) u55 55),Z7042,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3982 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z947 27),Z4652,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1904 101),Z5990,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2935 121),Z7344,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z332,Z4140,Z332,Z332⟩,⟨Z1331,(R Z4838 u8 8),Z1331,Z1331⟩,⟨(R Z2193 u44 44),Z6370,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3173,(R Z7795 u128 128),Z3173,Z3173⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4310,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1498 u85 85),(R Z5138 u100 100),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2431,Z6743,Z2431,Z2431⟩,Z3433⟩,⟨⟨Z766,Z4504,Z766,Z766⟩,⟨(R u80 Z1644 80),(R (R Z5504 u22 22) u56 56),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2686 116),Z7087,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4014 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1013 u52 52),Z4686,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1995 101),Z6114,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2956 57),Z7513,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z415 1),Z4188,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u27 Z1374 27),(R (R Z4885 u8 8) u56 56),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2256 108),Z6514,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3236 u55 55)⟩,⟨⟨Z621,(R Z4348 u22 22),Z621,Z621⟩,⟨(R Z1526 u22 22),Z5190,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u57 Z2497 57),Z6774,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3508⟩,⟨⟨(R u80 Z816 80),(R Z4538 u56 56),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1758,(R (R Z5713 u56 56) u100 100),Z1758,Z1758⟩,⟨(R u101 Z2732 101),Z7140,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4046 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z4724,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R Z2058 u100 100),Z6169,(R Z2058 u100 100),(R Z2058 u100 100)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7560 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z478,Z4228,Z478,Z478⟩,⟨Z1394,Z5005,Z1394,Z1394⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6558,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,(R Z3286 u56 56)⟩,⟨⟨(R u6 Z679 6),Z4398,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1545,Z5415,Z1545,Z1545⟩,⟨(R u116 Z2570 116),Z6840,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3574⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4576 u56 56) u100 100),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1814 u100 100),(R Z5772 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2801,(R Z7187 u128 128),Z2801,Z2801⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z4624,Z924,Z924⟩,⟨(R u101 Z1891 101),Z5882,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u119 Z2888 119),(R Z7264 u128 128),(R u119 Z2888 119),(R u119 Z2888 119)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4108 u56 56),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4807 u8 8) u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 Z2136 46),Z6261,(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u121 Z3137 121),(R Z7740 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4280,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1447,(R (R Z5098 u22 22) u56 56),Z1447,Z1447⟩,⟨Z2388,Z6620,Z2388,Z2388⟩,Z3376⟩,⟨⟨(R u80 Z752 80),Z4460,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1592 91),(R Z5463 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u119 (R u116 Z2626 116) 119),Z7048,(R u119 (R u116 Z2626 116) 119),(R u119 (R u116 Z2626 116) 119)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3990 u8 8) u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z973 91),Z4662,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1957 u70 70) u110 110),Z5996,(R (R Z1957 u70 70) u110 110),(R (R Z1957 u70 70) u110 110)⟩,⟨(R u121 Z2943 121),(R Z7352 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z348,Z4156,Z348,Z348⟩,⟨Z1348,(R (R Z4849 u8 8) u100 100),Z1348,Z1348⟩,⟨(R u108 Z2198 108),Z6390,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3180⟩,⟨⟨(R u108 Z595 108),(R Z4320 u22 22),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1503,Z5147,Z1503,Z1503⟩,⟨Z2435,Z6750,Z2435,Z2435⟩,Z3439⟩,⟨⟨(R u80 Z804 80),(R Z4514 u100 100),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5508 u22 22),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2695 116),Z7118,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4022 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1030 116),(R Z4696 u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1999 101),Z6134,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2976 121),Z7523,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4196 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1380 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2265 108),(R Z6530 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u119 Z3257 119)⟩,⟨⟨(R Z643 u5 5),(R Z4360 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1531,(R (R Z5218 u22 22) u56 56),Z1531,Z1531⟩,⟨Z2541,Z6797,Z2541,Z2541⟩,Z3524⟩,⟨⟨(R u80 Z820 80),Z4546,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R Z1762 u100 100),(R Z5734 u56 56),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2753,Z7149,Z2753,Z2753⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4060,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z4732,Z1148,Z1148⟩,⟨(R Z2062 u100 100),Z6194,(R Z2062 u100 100),(R Z2062 u100 100)⟩,⟨Z3052,Z7692,Z3052,Z3052⟩⟩,⟨⟨Z497,(R Z4238 u56 56),Z497,Z497⟩,⟨(R u27 Z1399 27),Z5040,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),Z6570,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3321⟩,⟨⟨(R u46 (R u6 Z689 6) 46),Z4414,(R u46 (R u6 Z689 6) 46),(R u46 (R u6 Z689 6) 46)⟩,⟨Z1550,(R Z5419 u22 22),Z1550,Z1550⟩,⟨(R u116 Z2578 116),Z6848,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3589⟩,⟨⟨(R Z878 u85 85),(R Z4584 u100 100),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1822,(R Z5812 u56 56),Z1822,Z1822⟩,⟨Z2805,Z7207,Z2805,Z2805⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z904 u22 22),Z4598,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5847 u56 56),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u119 Z2840 119),Z7243,(R u119 Z2840 119),(R u119 Z2840 119)⟩⟩,⟨⟨(R Z163 u8 8),Z4080,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1162 21),(R Z4759 u8 8),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u121 Z2093 121),Z6202,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u108 Z3094 108),Z7702,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z507,Z4250,Z507,Z507⟩,⟨(R u27 Z1404 27),(R Z5073 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 Z2339 46),Z6592,(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3331⟩,⟨⟨Z703,Z4428,Z703,Z703⟩,⟨(R u27 Z1560 27),(R (R Z5439 u22 22) u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2583 116),Z6860,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3888,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,Z4638,Z932,Z932⟩,⟨(R u101 Z1896 101),Z5965,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2926 57),Z7309,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z300,Z4118,Z300,Z300⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4814 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2152,(R Z6289 u128 128),Z2152,Z2152⟩,⟨(R u121 Z3149 121),(R Z7762 u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4292,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1470,Z5112,Z1470,Z1470⟩,⟨Z2411,Z6731,Z2411,Z2411⟩,Z3385⟩,⟨⟨(R u80 Z758 80),Z4472,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1606,(R Z5479 u22 22),Z1606,Z1606⟩,⟨(R u116 Z2674 116),Z7058,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3998 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,Z4672,Z985,Z985⟩,⟨(R u37 Z1969 37),Z6018,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2948 57),Z7365,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z386,(R Z4174 u56 56),Z386,Z386⟩,⟨Z1353,(R (R Z4863 u8 8) u100 100),Z1353,Z1353⟩,⟨Z2207,Z6498,Z2207,Z2207⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R (R Z4330 u22 22) u100 100),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1512,Z5175,Z1512,Z1512⟩,⟨(R (R Z2460 u16 16) u44 44),Z6761,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3449⟩,⟨⟨(R u80 Z809 80),Z4524,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5634 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2700,(R Z7127 u128 128),Z2700,Z2700⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4032 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1060 21),Z4708,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6139,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2981 121),Z7534,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4212,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1385 91),Z4914,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z6536,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,Z3270⟩,⟨⟨Z666,Z4370,Z666,Z666⟩,⟨Z1538,Z5366,Z1538,Z1538⟩,⟨Z2561,Z6829,Z2561,Z2561⟩,Z3550⟩,⟨⟨(R u80 Z825 80),(R Z4560 u100 100),(R u80 Z825 80),(R u80 Z825 80)⟩,⟨Z1786,(R Z5748 u56 56),Z1786,Z1786⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7174,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z909 u22 22),(R Z4608 u56 56),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 Z1880 37),Z5851,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u119 Z2853 119),Z7249,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨Z188,Z4088,Z188,Z188⟩,⟨(R u24 Z1206 24),(R Z4785 u8 8),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2112,Z6224,Z2112,Z2112⟩,⟨(R u57 Z3110 57),(R Z7711 u128 128),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z511,Z4258,Z511,Z511⟩,⟨(R u91 Z1424 91),Z5085,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2348 46),(R Z6600 u128 128),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3351⟩,⟨⟨Z735,Z4438,Z735,Z735⟩,⟨(R u27 Z1570 27),(R Z5443 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2592,(R Z6882 u128 128),Z2592,Z2592⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3976 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z938 27),Z4646,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 Z1901 101),Z5985,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),Z7317,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4130 u22 22),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1324,(R (R Z4828 u8 8) u100 100),Z1324,Z1324⟩,⟨Z2163,Z6362,Z2163,Z2163⟩,⟨(R u46 Z3166 46),(R Z7775 u128 128),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4304,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R Z1494 u85 85),(R Z5123 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2427,Z6738,Z2427,Z2427⟩,Z3415⟩,⟨⟨Z763,Z4490,Z763,Z763⟩,⟨(R u24 Z1624 24),(R Z5492 u22 22),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u116 Z2680 116),(R Z7067 u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4008 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1000 24),(R Z4680 u56 56),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1986 101),Z6102,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2953 57),Z7374,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z406,Z4182,Z406,Z406⟩,⟨Z1357,(R Z4874 u8 8),Z1357,Z1357⟩,⟨(R u108 Z2252 108),Z6503,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3211⟩,⟨⟨(R u80 Z608 80),(R Z4342 u22 22),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1521 u22 22),(R Z5187 u56 56),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6769,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3467⟩,⟨⟨(R u80 Z813 80),Z4532,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1735 u38 38),(R Z5689 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7134,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4040 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z4716 u56 56),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z2052,Z6158,Z2052,Z2052⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7543,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z471,Z4222,Z471,Z471⟩,⟨(R u91 Z1390 91),(R (R Z4962 u22 22) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6540,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3277⟩,⟨⟨Z671,Z4388,Z671,Z671⟩,⟨Z1542,Z5401,Z1542,Z1542⟩,⟨(R Z2565 u52 52),Z6836,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3569⟩,⟨⟨(R u80 Z829 80),(R Z4570 u100 100),(R u80 Z829 80),(R u80 Z829 80)⟩,⟨Z1791,Z5752,Z1791,Z1791⟩,⟨Z2797,Z7180,Z2797,Z2797⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3862,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z920,Z4618,Z920,Z920⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5870 u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u119 Z2857 119),Z7257,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R Z192 u100 100),Z4100,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R Z4801 u8 8) u22 22),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2126,Z6249,Z2126,Z2126⟩,⟨(R u57 Z3123 57),Z7733,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u27 Z520 27),Z4272,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u91 Z1428 91),(R (R Z5092 u22 22) u100 100),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6617,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3372⟩,⟨⟨(R Z747 u16 16),Z4448,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1586 91),(R (R Z5460 u22 22) u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2618 u52 52),Z7043,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3984 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z954 27),Z4656,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1932 101),Z5992,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2939 121),Z7345,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z334,Z4146,Z334,Z334⟩,⟨Z1344,(R (R Z4839 u8 8) u100 100),Z1344,Z1344⟩,⟨(R Z2194 u44 44),Z6372,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u46 Z3174 46),Z7809,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4312,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1499 u85 85),(R Z5144 u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2432,Z6745,Z2432,Z2432⟩,Z3434⟩,⟨⟨Z768,Z4506,Z768,Z768⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5505 u22 22) u56 56),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u116 Z2688 116),Z7090,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4016 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1019 116),Z4688,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u119 (R u101 Z1996 101) 119),Z6125,(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨(R u121 Z2973 121),Z7514,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4190,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1377 27),(R Z4887 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2259 108),Z6516,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u119 Z3251 119)⟩,⟨⟨Z628,(R (R Z4354 u22 22) u56 56),Z628,Z628⟩,⟨Z1527,Z5191,Z1527,Z1527⟩,⟨(R u121 Z2516 121),Z6776,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3512⟩,⟨⟨(R u80 Z817 80),(R Z4540 u56 56),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R Z1759 u100 100),(R Z5715 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u101 Z2734 101),Z7142,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4048 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z4726,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R Z2059 u100 100),Z6170,(R Z2059 u100 100),(R Z2059 u100 100)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7565 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z481,Z4230,Z481,Z481⟩,⟨(R u27 Z1395 27),Z5010,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2291 37),Z6560,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3288 u56 56)⟩,⟨⟨(R u46 (R u6 Z680 6) 46),(R Z4406 u56 56),(R u46 (R u6 Z680 6) 46),(R u46 (R u6 Z680 6) 46)⟩,⟨Z1546,Z5416,Z1546,Z1546⟩,⟨(R u116 Z2571 116),Z6843,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3575⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4578 u100 100),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1815 u100 100),(R Z5773 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2802,Z7204,Z2802,Z2802⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z4626,Z926,Z926⟩,⟨(R u101 Z1892 101),Z5915,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u119 (R u116 Z2891 116) 119),Z7267,(R u119 (R u116 Z2891 116) 119),(R u119 (R u116 Z2891 116) 119)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z4110,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z4809 u8 8) u22 22) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2137,Z6262,Z2137,Z2137⟩,⟨(R u121 Z3138 121),Z7743,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4284,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1451,(R Z5099 u22 22),Z1451,Z1451⟩,⟨Z2389,(R Z6626 u128 128),Z2389,Z2389⟩,Z3378⟩,⟨⟨(R u80 Z753 80),Z4462,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1596 91),(R (R Z5466 u22 22) u100 100),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u119 (R u116 Z2627 116) 119),Z7050,(R u119 (R u116 Z2627 116) 119),(R u119 (R u116 Z2627 116) 119)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3991 u8 8) u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z977 91),Z4664,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1958,Z5998,Z1958,Z1958⟩,⟨(R u121 Z2944 121),Z7353,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z349,Z4162,Z349,Z349⟩,⟨Z1349,(R (R Z4855 u8 8) u56 56),Z1349,Z1349⟩,⟨(R u108 Z2200 108),Z6392,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3193⟩,⟨⟨(R u80 Z596 80),(R Z4324 u22 22),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1504,(R Z5150 u100 100),Z1504,Z1504⟩,⟨(R u46 Z2437 46),Z6754,(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3441⟩,⟨⟨(R u80 Z805 80),(R Z4516 u100 100),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5588 u100 100),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7119,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4024 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1031 116),Z4698,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u119 (R u101 Z2000 101) 119),Z6135,(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,⟨(R u121 Z2977 121),Z7526,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4198,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1381 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2268 108),(R Z6532 u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z644 u5 5),(R Z4362 u22 22),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1533,(R Z5221 u22 22),Z1533,Z1533⟩,⟨Z2547,Z6798,Z2547,Z2547⟩,Z3525⟩,⟨⟨(R u80 Z821 80),Z4548,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1763,Z5735,Z1763,Z1763⟩,⟨Z2758,(R Z7151 u128 128),Z2758,Z2758⟩,Z3758⟩⟩,⟨⟨⟨Z139,(R Z4062 u22 22),Z139,Z139⟩,⟨(R u24 (R u21 Z1149 21) 24),(R (R Z4736 u8 8) u22 22),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R Z2063 u100 100),Z6197,(R Z2063 u100 100),(R Z2063 u100 100)⟩,⟨(R Z3074 u52 52),Z7694,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z501,(R Z4240 u56 56),Z501,Z501⟩,⟨(R u27 Z1400 27),Z5041,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),Z6571,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3322⟩,⟨⟨(R u46 Z690 46),Z4416,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1551,(R (R Z5421 u22 22) u100 100),Z1551,Z1551⟩,⟨(R u116 Z2579 116),Z6851,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3593⟩,⟨⟨Z883,(R Z4586 u100 100),Z883,Z883⟩,⟨Z1825,(R Z5813 u56 56),Z1825,Z1825⟩,⟨(R u119 Z2834 119),Z7212,(R u119 Z2834 119),(R u119 Z2834 119)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3839,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z905 u22 22),Z4600,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5848 u56 56),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u119 Z2841 119),Z7245,(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨(R Z164 u8 8),(R Z4082 u100 100),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u119 Z1193 119),(R Z4761 u8 8),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u121 Z2096 121),Z6203,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7704 u128 128),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z508,Z4252,Z508,Z508⟩,⟨(R u91 Z1421 91),Z5077,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2341 46),(R Z6597 u128 128),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3337⟩,⟨⟨(R u80 Z709 80),(R Z4432 u100 100),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u27 Z1564 27),(R Z5440 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2584,(R Z6862 u128 128),Z2584,Z2584⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3891,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z4640,Z933,Z933⟩,⟨(R u101 Z1897 101),Z5966,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2929 57),Z7310,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z317,Z4120,Z317,Z317⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4820 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2157 108),(R Z6291 u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3150 121),(R Z7767 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z560,Z4294,Z560,Z560⟩,⟨Z1476,Z5113,Z1476,Z1476⟩,⟨Z2414,Z6732,Z2414,Z2414⟩,Z3386⟩,⟨⟨(R u80 Z759 80),(R Z4476 u100 100),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u24 Z1608 24),(R Z5480 u22 22),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R u116 Z2675 116),Z7059,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4000 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,Z4674,Z989,Z989⟩,⟨(R u37 Z1971 37),Z6020,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2949 57),Z7367,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z388 80),(R Z4176 u56 56),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1354,(R (R (R Z4864 u8 8) u56 56) u100 100),Z1354,Z1354⟩,⟨Z2209,Z6500,Z2209,Z2209⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z605,(R (R Z4332 u22 22) u100 100),Z605,Z605⟩,⟨Z1513,Z5176,Z1513,Z1513⟩,⟨(R u108 Z2466 108),(R Z6763 u128 128),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3460⟩,⟨⟨(R u80 Z810 80),Z4526,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1712,(R Z5648 u56 56),Z1712,Z1712⟩,⟨(R u37 Z2706 37),Z7128,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4034 u8 8) u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z4710 u56 56),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6140,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2982 121),Z7536,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z459,(R Z4214 u100 100),Z459,Z459⟩,⟨(R u91 Z1387 91),(R Z4917 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6537,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3271⟩,⟨⟨Z668,Z4380,Z668,Z668⟩,⟨Z1539,Z5371,Z1539,Z1539⟩,⟨(R Z2562 u52 52),Z6830,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3563⟩,⟨⟨(R u80 Z826 80),(R Z4564 u100 100),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1787,(R Z5749 u56 56),Z1787,Z1787⟩,⟨Z2790,Z7177,Z2790,Z2790⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,Z4610,Z910,Z910⟩,⟨(R u37 Z1882 37),Z5852,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u119 Z2854 119),Z7252,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R Z189 u100 100),Z4094,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R (R Z4789 u8 8) u100 100),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨Z2117,(R Z6229 u128 128),Z2117,Z2117⟩,⟨(R u57 Z3111 57),Z7724,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z512,Z4262,Z512,Z512⟩,⟨(R u91 Z1425 91),Z5086,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6609,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3352⟩,⟨⟨Z738,Z4442,Z738,Z738⟩,⟨(R u91 Z1580 91),(R Z5452 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,Z7037,Z2594,Z2594⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3978 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),Z4648,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1902 101),Z5986,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2933 121),(R Z7319 u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4132 u22 22),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1329,(R (R Z4834 u8 8) u56 56),Z1329,Z1329⟩,⟨(R Z2168 u110 110),Z6364,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u46 Z3170 46),Z7788,(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4306,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1495 u85 85),Z5125,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2429,Z6739,Z2429,Z2429⟩,Z3417⟩,⟨⟨Z764,(R Z4498 u56 56),Z764,Z764⟩,⟨(R Z1629 u16 16),(R Z5493 u22 22),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u116 Z2682 116),Z7085,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4010 u8 8) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1001 24),Z4682,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u119 (R u101 Z1987 101) 119),Z6105,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,⟨(R u57 Z2954 57),(R Z7376 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z408 1),Z4184,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,(R Z4881 u8 8),Z1358,Z1358⟩,⟨(R u108 Z2253 108),Z6504,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3221⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4344 u22 22),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R Z1524 u22 22),(R Z5188 u56 56),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u57 Z2490 57),Z6770,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3491⟩,⟨⟨(R u80 Z814 80),Z4534,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R Z1737 u38 38),(R Z5708 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7136 u128 128),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4042 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1139,(R Z4718 u56 56),Z1139,Z1139⟩,⟨Z2053,(R Z6165 u128 128),Z2053,Z2053⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7545 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z472,Z4224,Z472,Z472⟩,⟨(R u91 Z1391 91),(R Z4965 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6550,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3280⟩,⟨⟨(R u6 Z676 6),Z4394,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1543,Z5402,Z1543,Z1543⟩,⟨(R Z2567 u52 52),(R Z6838 u128 128),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3570⟩,⟨⟨Z830,(R Z4572 u100 100),Z830,Z830⟩,⟨(R Z1812 u100 100),(R Z5769 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2799,Z7183,Z2799,Z2799⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,Z4620,Z921,Z921⟩,⟨(R u101 Z1889 101),(R Z5871 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u119 Z2858 119),Z7260,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R Z193 u100 100),Z4102,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1254,(R (R (R Z4803 u8 8) u22 22) u100 100),Z1254,Z1254⟩,⟨(R u46 Z2134 46),Z6254,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z3132 121),Z7736,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4276 u100 100),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1429 91),(R Z5093 u22 22),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6618,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3373⟩,⟨⟨(R Z749 u16 16),(R Z4454 u56 56),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1590 91),(R Z5461 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u119 (R u116 Z2621 116) 119),Z7044,(R u119 (R u116 Z2621 116) 119),(R u119 (R u116 Z2621 116) 119)⟩,Z3637⟩⟩,⟨⟨⟨Z35,(R Z3986 u8 8),Z35,Z35⟩,⟨(R u91 Z967 91),(R Z4658 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1934 101),Z5993,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2940 121),Z7348,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z343,Z4148,Z343,Z343⟩,⟨Z1345,(R (R Z4845 u8 8) u56 56),Z1345,Z1345⟩,⟨(R Z2195 u44 44),Z6382,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u46 Z3175 46),(R Z7811 u128 128),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4314 u22 22),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1500,Z5145,Z1500,Z1500⟩,⟨Z2433,(R Z6747 u128 128),Z2433,Z2433⟩,Z3436⟩,⟨⟨Z770,Z4508,Z770,Z770⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5506 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2691 116),Z7092,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3691⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4018 u8 8),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u116 Z1025 116),Z4690,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1997 101),Z6130,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2974 121),(R Z7521 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4192,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1378 91),(R Z4892 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2261 108),Z6522,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u119 Z3252 119)⟩,⟨⟨(R Z640 u5 5),(R (R Z4356 u22 22) u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1528,Z5192,Z1528,Z1528⟩,⟨(R u121 Z2529 121),(R Z6778 u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3517⟩,⟨⟨(R u80 Z818 80),Z4542,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R Z1760 u100 100),(R Z5716 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u119 (R u101 Z2738 101) 119),(R Z7144 u128 128),(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4052,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4728,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R Z2060 u100 100),Z6178,(R Z2060 u100 100),(R Z2060 u100 100)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7688,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z484,Z4232,Z484,Z484⟩,⟨(R u27 Z1397 27),Z5011,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),(R Z6566 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3317⟩,⟨⟨(R u46 Z681 46),(R Z4408 u56 56),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1547,Z5417,Z1547,Z1547⟩,⟨Z2573,Z6845,Z2573,Z2573⟩,Z3578⟩,⟨⟨(R u65 Z859 65),(R Z4580 u100 100),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1817,(R (R Z5784 u56 56) u100 100),Z1817,Z1817⟩,⟨Z2803,Z7205,Z2803,Z2803⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,Z4628,Z927,Z927⟩,⟨(R u101 Z1893 101),Z5957,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u116 Z2897 116),Z7269,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),Z4112,(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4810 u8 8) u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2141 u44 44),Z6263,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z3142 121),Z7745,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4286,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u21 Z1455 21),(R Z5100 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2392,(R Z6628 u128 128),Z2392,Z2392⟩,Z3380⟩,⟨⟨(R u80 Z754 80),Z4464,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1597 91),(R (R (R Z5469 u22 22) u56 56) u100 100),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2630 116),(R Z7052 u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3992 u8 8) u22 22),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z979 91),Z4666,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1959 37),Z5999,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2945 121),Z7354,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z350,Z4164,Z350,Z350⟩,⟨Z1350,(R Z4857 u8 8),Z1350,Z1350⟩,⟨(R u108 Z2201 108),(R Z6400 u128 128),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3202⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4326 u22 22),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1506,(R (R Z5153 u56 56) u100 100),Z1506,Z1506⟩,⟨(R u46 Z2438 46),Z6755,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3443⟩,⟨⟨(R u80 Z806 80),Z4518,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5608 u100 100),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z7120,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4026 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1035 116),Z4700,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2011,Z6136,Z2011,Z2011⟩,⟨(R u121 Z2978 121),Z7528,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4202,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1382 91),(R Z4906 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z6533,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3265⟩,⟨⟨Z647,(R Z4364 u22 22),Z647,Z647⟩,⟨Z1534,(R Z5258 u100 100),Z1534,Z1534⟩,⟨Z2551,Z6801,Z2551,Z2551⟩,Z3545⟩,⟨⟨(R u80 Z822 80),Z4550,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1765,Z5736,Z1765,Z1765⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z7164,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3762⟩⟩,⟨⟨⟨Z141,(R Z4064 u22 22),Z141,Z141⟩,⟨(R u24 (R u21 Z1150 21) 24),(R (R Z4747 u8 8) u56 56),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨Z2064,Z6198,Z2064,Z2064⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7696 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z502,Z4244,Z502,Z502⟩,⟨(R u27 Z1401 27),(R Z5052 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),Z6572,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3323⟩,⟨⟨(R u46 (R u6 Z691 6) 46),Z4420,(R u46 (R u6 Z691 6) 46),(R u46 (R u6 Z691 6) 46)⟩,⟨Z1553,(R Z5425 u22 22),Z1553,Z1553⟩,⟨(R u116 Z2580 116),Z6853,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3595⟩,⟨⟨Z887,(R Z4588 u100 100),Z887,Z887⟩,⟨Z1831,Z5829,Z1831,Z1831⟩,⟨(R u119 Z2837 119),Z7238,(R u119 Z2837 119),(R u119 Z2837 119)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3840,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z906 u22 22),Z4604,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1878 37),(R Z5849 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u119 Z2850 119),(R Z7247 u128 128),(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R Z166 u8 8),(R Z4084 u100 100),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u119 Z1194 119),(R (R Z4764 u8 8) u56 56),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u121 Z2102 121),Z6204,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3105,Z7707,Z3105,Z3105⟩⟩,⟨⟨Z509,(R Z4254 u22 22),Z509,Z509⟩,⟨(R u91 Z1422 91),Z5081,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2342 46),(R Z6598 u128 128),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3339⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4434,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u27 Z1565 27),(R Z5441 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2586,Z6875,Z2586,Z2586⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3959 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,Z4642,Z934,Z934⟩,⟨(R u101 Z1898 101),Z5968,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2930 121),Z7311,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4122,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1307,(R Z4826 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2158 108),Z6357,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3155,Z7771,Z3155,Z3155⟩⟩,⟨⟨Z565,(R Z4298 u56 56),Z565,Z565⟩,⟨Z1483,Z5114,Z1483,Z1483⟩,⟨Z2416,Z6734,Z2416,Z2416⟩,Z3390⟩,⟨⟨(R u80 Z760 80),Z4486,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u24 Z1615 24),(R (R Z5490 u22 22) u56 56),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R u116 Z2677 116),Z7060,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4004 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z990 24),Z4676,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u37 Z1973 37),(R Z6026 u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2950 57),(R Z7369 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z397 80),Z4178,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1355,(R (R Z4866 u8 8) u100 100),Z1355,Z1355⟩,⟨Z2222,Z6501,Z2222,Z2222⟩,(R Z3209 u110 110)⟩,⟨⟨(R u108 Z606 108),(R Z4334 u22 22),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1516,Z5177,Z1516,Z1516⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6765,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3463⟩,⟨⟨(R u80 Z811 80),Z4528,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1726,(R (R Z5668 u56 56) u100 100),Z1726,Z1726⟩,⟨(R u37 Z2708 37),Z7129,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4036 u8 8) u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z4712 u56 56),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6149,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2998,(R Z7538 u128 128),Z2998,Z2998⟩⟩,⟨⟨Z462,Z4218,Z462,Z462⟩,⟨(R u91 Z1388 91),Z4919,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),Z6538,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3274⟩,⟨⟨Z669,(R Z4382 u100 100),Z669,Z669⟩,⟨Z1540,Z5372,Z1540,Z1540⟩,⟨(R Z2563 u52 52),Z6831,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3564⟩,⟨⟨(R u80 Z827 80),(R Z4566 u100 100),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1788,Z5750,Z1788,Z1788⟩,⟨Z2792,Z7178,Z2792,Z2792⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z911,Z4612,Z911,Z911⟩,⟨(R u37 Z1883 37),(R Z5858 u56 56),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u119 Z2855 119),Z7254,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R Z190 u100 100),Z4096,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R Z4799 u8 8) u22 22),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u46 Z2122 46),Z6237,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u57 Z3112 57),(R Z7726 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u27 Z515 27),Z4264,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1426 91),Z5087,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6610,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3353⟩,⟨⟨Z739,Z4444,Z739,Z739⟩,⟨(R u91 Z1584 91),(R Z5455 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2615 u52 52) u55 55),Z7039,(R (R Z2615 u52 52) u55 55),(R (R Z2615 u52 52) u55 55)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3980 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z945 27),Z4650,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1903 101),Z5989,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2934 121),Z7343,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4134,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1330,(R Z4836 u8 8),Z1330,Z1330⟩,⟨Z2170,Z6366,Z2170,Z2170⟩,⟨(R u46 Z3172 46),(R Z7790 u128 128),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R Z589 u44 44),Z4308,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1496,(R Z5128 u100 100),Z1496,Z1496⟩,⟨Z2430,Z6740,Z2430,Z2430⟩,Z3432⟩,⟨⟨Z765,(R Z4500 u56 56),Z765,Z765⟩,⟨(R u80 Z1635 80),(R (R Z5503 u22 22) u56 56),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2684 116),Z7086,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4012 u8 8) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1006 24),Z4684,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1988 101),Z6113,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2955 57),Z7512,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4186,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1365 27),(R Z4883 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2255 108),Z6513,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3234⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4346 u22 22),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R Z1525 u22 22),(R Z5189 u56 56),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u57 Z2493 57),Z6771,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3495⟩,⟨⟨(R u80 Z815 80),Z4536,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1755,(R Z5710 u100 100),Z1755,Z1755⟩,⟨(R u119 (R u101 Z2729 101) 119),Z7137,(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4044 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),(R Z4720 u56 56),(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨Z2057,(R Z6166 u128 128),Z2057,Z2057⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7558,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z475,Z4226,Z475,Z475⟩,⟨(R u91 Z1393 91),(R Z5002 u100 100),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6552,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3283⟩,⟨⟨(R u46 Z678 46),Z4396,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1544,(R Z5413 u56 56),Z1544,Z1544⟩,⟨(R u116 Z2568 116),Z6839,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3572⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4574 u56 56) u100 100),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1813 u100 100),(R (R Z5770 u56 56) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2800,Z7185,Z2800,Z2800⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,Z4622,Z922,Z922⟩,⟨(R u101 Z1890 101),Z5872,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u119 (R u116 Z2886 116) 119),Z7262,(R u119 (R u116 Z2886 116) 119),(R u119 (R u116 Z2886 116) 119)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4106 u56 56),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4806 u8 8) u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 Z2135 46),Z6258,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 Z3136 121),Z7738,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4278,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1446,(R Z5095 u22 22),Z1446,Z1446⟩,⟨Z2382,Z6619,Z2382,Z2382⟩,Z3375⟩,⟨⟨(R u80 Z751 80),(R Z4456 u56 56),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1591 91),(R Z5462 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2623 116),Z7045,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3988 u8 8),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z971 91),(R Z4660 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1937 101),Z5994,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2941 121),Z7350,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z347,(R Z4152 u100 100),Z347,Z347⟩,⟨Z1347,(R Z4847 u8 8),Z1347,Z1347⟩,⟨(R u108 Z2197 108),Z6383,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u46 Z3178 46),(R Z7816 u128 128),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z593,(R Z4318 u22 22),Z593,Z593⟩,⟨Z1501,Z5146,Z1501,Z1501⟩,⟨Z2434,Z6748,Z2434,Z2434⟩,Z3437⟩,⟨⟨Z776,Z4512,Z776,Z776⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5507 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z7094 u128 128),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3694⟩⟩,⟨⟨⟨Z88,(R Z4020 u8 8),Z88,Z88⟩,⟨Z1029,Z4692,Z1029,Z1029⟩,⟨(R u119 (R u101 Z1998 101) 119),Z6133,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,⟨(R u121 Z2975 121),Z7522,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z429,(R Z4194 u22 22),Z429,Z429⟩,⟨(R u91 Z1379 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2262 108),Z6524,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3253⟩,⟨⟨(R Z642 u5 5),(R Z4359 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1530,(R Z5211 u22 22),Z1530,Z1530⟩,⟨Z2537,Z6796,Z2537,Z2537⟩,Z3519⟩,⟨⟨(R u80 Z819 80),Z4544,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1761 u100 100),(R Z5721 u56 56),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u119 (R u101 Z2740 101) 119),Z7147,(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4058,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4730,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2061,Z6189,Z2061,Z2061⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7689,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z491,Z4234,Z491,Z491⟩,⟨(R u27 Z1398 27),(R Z5038 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),Z6569,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3318⟩,⟨⟨(R u6 Z688 6),Z4412,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1549,(R Z5418 u22 22),Z1549,Z1549⟩,⟨Z2577,(R Z6847 u128 128),Z2577,Z2577⟩,Z3579⟩,⟨⟨(R u65 Z866 65),(R Z4582 u100 100),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1819,(R Z5788 u100 100),Z1819,Z1819⟩,⟨Z2804,Z7206,Z2804,Z2804⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z930,(R Z4634 u56 56),Z930,Z930⟩,⟨(R u101 Z1894 101),Z5958,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2916 57),(R Z7271 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),Z4114,(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4811 u8 8) u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2145 108),Z6273,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3143 121),(R Z7747 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4288,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u21 Z1461 21),(R Z5101 u22 22),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2401,Z6678,Z2401,Z2401⟩,Z3382⟩,⟨⟨(R u80 Z755 80),Z4466,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1598 91),(R Z5474 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u119 Z2632 119),Z7054,(R u119 Z2632 119),(R u119 Z2632 119)⟩,Z3652⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3994 u8 8),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z980 91),Z4668,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1960 37),Z6000,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2946,Z7359,Z2946,Z2946⟩⟩,⟨⟨Z352,Z4166,Z352,Z352⟩,⟨Z1351,(R (R Z4861 u8 8) u100 100),Z1351,Z1351⟩,⟨(R u108 Z2203 108),Z6494,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u80 Z602 80),(R Z4327 u22 22),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1507,(R Z5155 u100 100),Z1507,Z1507⟩,⟨Z2443,Z6756,Z2443,Z2443⟩,Z3446⟩,⟨⟨(R u80 Z807 80),Z4520,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5610 u100 100),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z7123,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4028 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1036 u88 88),Z4704,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2016,Z6137,Z2016,Z2016⟩,⟨(R u121 Z2979 121),(R Z7530 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4206,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1383 91),Z4907,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6534,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3267⟩,⟨⟨Z650,(R Z4366 u22 22),Z650,Z650⟩,⟨Z1535,(R Z5320 u22 22),Z1535,Z1535⟩,⟨Z2558,Z6803,Z2558,Z2558⟩,Z3546⟩,⟨⟨(R u80 Z823 80),Z4552,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1773,Z5737,Z1773,Z1773⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z7166 u128 128),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3763⟩⟩,⟨⟨⟨Z161,Z4066,Z161,Z161⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z4749 u8 8),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u57 Z2067 57),Z6199,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7697,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z504,Z4246,Z504,Z504⟩,⟨(R u27 Z1402 27),Z5056,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2325 u110 110),Z6582,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3326⟩,⟨⟨(R u80 Z698 80),Z4422,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u27 Z1554 27),(R Z5431 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2581 116),(R Z6855 u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3596⟩,⟨⟨Z892,Z4592,Z892,Z892⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5833 u56 56),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u119 Z2838 119),Z7239,(R u119 Z2838 119),(R u119 Z2838 119)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30564 ok30564)
